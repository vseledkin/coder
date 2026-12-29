//! Voice dictation in the full-screen composer (`/voice`).
//!
//! Recognition runs in the separate `coder-voice` helper (Whisper through
//! whisper-rs), shared by terminals via a private Unix socket.
//! See `doc-for-agent/voice.md` for the protocol and
//! `doc-for-human/voice.md` for the user guide.
//!
//! Double Space starts/stops dictation. Triple Space toggles mute without
//! starting a capture or submitting a draft. Single spaces type normally.

// Rust guideline compliant 2026-08-12

mod client;
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "Only the command validator runs in the composer")
)]
#[path = "../../voice/src/commands.rs"]
mod commands;
#[path = "../../voice/src/link.rs"]
mod link;
mod live;
#[cfg(test)]
#[path = "../../voice/src/service.rs"]
mod service;
mod setup;
#[cfg(test)]
mod shared_tests;
#[path = "../../voice/src/spacing.rs"]
mod spacing;

pub(super) use live::Speech;

use super::Screen;
use crossterm::event::{KeyCode as K, KeyEvent, KeyModifiers as M};
use ratatui::{style::Color, text::Line};

type Row = Line<'static>;
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::VecDeque;
#[cfg(test)]
use std::io::Write;
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc;
use std::time::{Duration, Instant};

/// Shared by the inline argument hint and prefix completions.
pub(super) const OPTIONS: &[&str] = &["on", "off", "mute", "unmute"];

/// The default model: Whisper large-v3-turbo quantized to q5_0.
pub(crate) const MODEL_FILE: &str = "ggml-large-v3-turbo-q5_0.bin";
/// SHA-1 published by whisper.cpp in `models/README.md` for that file.
pub(crate) const MODEL_SHA1: &str = "e050f7970618a659205450ad97eb95a18d69c9ee";
/// Exact length of the file pinned by MODEL_SHA1, independent of the mirror.
const MODEL_BYTES: u64 = 574_041_195;
/// Download size shown before asking for consent.
pub(crate) const MODEL_SIZE: &str = "574 MB";
/// Download sources, tried in order. The first is a release asset of the
/// Coder repository with a version-independent tag; the second is the
/// upstream model repository on Hugging Face.
pub(crate) const MODEL_URLS: &[&str] = &[
    "https://github.com/vseledkin/coder/releases/download/models-v1/ggml-large-v3-turbo-q5_0.bin",
    "https://huggingface.co/ggerganov/whisper.cpp/resolve/main/ggml-large-v3-turbo-q5_0.bin",
];
const ISOLATOR_FILE: &str = "denoiser_realtime.safetensors";
const ISOLATOR_BYTES: u64 = 232_780_800;

fn isolator_path(home: &Path) -> PathBuf {
    home.join("models").join(ISOLATOR_FILE)
}

const LEVELS: usize = 24;
/// Clock for the spinner and the recording dot.
static EPOCH: std::sync::LazyLock<Instant> = std::sync::LazyLock::new(Instant::now);

/// Spinners advance every 80 ms, independently of the input meter.
fn animation_tick(now: Instant) -> usize {
    (now.saturating_duration_since(*EPOCH).as_millis() / 80) as usize
}

fn spinner(now: Instant) -> &'static str {
    const FRAMES: [&str; 10] = ["⠋", "⠙", "⠹", "⠸", "⠼", "⠴", "⠦", "⠧", "⠇", "⠏"];
    FRAMES[animation_tick(now) % FRAMES.len()]
}

/// User settings from the `voice` object in `config.json`.
#[derive(Debug, Clone, PartialEq)]
pub(crate) struct Settings {
    pub enabled: bool,
    /// Use a microphone rather than a monochrome recording symbol.
    pub emoji_cursor: bool,
    /// ISO language code, or `auto`.
    pub language: String,
    /// Send the message when dictation ends. Off inserts the text only.
    pub submit: bool,
    /// `double-space` (default) or `ctrl+space`.
    pub trigger: String,
    /// Longest gap between adjacent taps of a space gesture.
    pub double_tap_ms: u64,
    pub commands: Option<Value>,
    pub stop_words: Vec<String>,
    /// End the dictation after this much silence. Zero disables it.
    pub silence_stop_ms: u64,
    pub partial_ms: u64,
    pub pause_ms: u64,
    pub model_path: Option<PathBuf>,
    pub model_urls: Vec<String>,
    pub helper: Option<PathBuf>,
}

impl Default for Settings {
    fn default() -> Self {
        Self {
            enabled: false,
            emoji_cursor: !matches!(std::env::var("TERM").as_deref(), Ok("linux" | "dumb")),
            language: "auto".into(),
            submit: true,
            trigger: "double-space".into(),
            double_tap_ms: 300,
            commands: None,
            stop_words: Vec::new(),
            silence_stop_ms: 0,
            partial_ms: 2_000,
            pause_ms: 700,
            model_path: None,
            model_urls: MODEL_URLS.iter().map(|s| (*s).to_owned()).collect(),
            helper: None,
        }
    }
}

impl Settings {
    /// Read settings, keeping defaults for absent or invalid fields.
    pub(crate) fn from_config(config: &Value) -> Self {
        let v = &config["voice"];
        let d = Self::default();
        let ms = |key: &str, default: u64| v[key].as_u64().unwrap_or(default);
        let strings = |key: &str| {
            v[key].as_array().map(|a| {
                a.iter()
                    .filter_map(Value::as_str)
                    .map(str::to_owned)
                    .collect::<Vec<_>>()
            })
        };
        Self {
            enabled: v["enabled"].as_bool().unwrap_or(d.enabled),
            emoji_cursor: v["emoji_cursor"].as_bool().unwrap_or(d.emoji_cursor),
            language: v["language"].as_str().unwrap_or(&d.language).to_owned(),
            submit: v["submit"].as_bool().unwrap_or(d.submit),
            trigger: match v["trigger"].as_str() {
                Some(t @ ("double-space" | "ctrl+space")) => t.to_owned(),
                _ => d.trigger,
            },
            double_tap_ms: ms("double_tap_ms", d.double_tap_ms).clamp(100, 1_000),
            commands: v.get("commands").cloned(),
            stop_words: strings("stop_words").unwrap_or(d.stop_words),
            silence_stop_ms: ms("silence_stop_ms", d.silence_stop_ms),
            partial_ms: ms("partial_ms", d.partial_ms),
            pause_ms: ms("pause_ms", d.pause_ms).max(200),
            model_path: v["model_path"].as_str().map(PathBuf::from),
            model_urls: strings("model_url")
                .or_else(|| v["model_url"].as_str().map(|s| vec![s.to_owned()]))
                .unwrap_or(d.model_urls),
            helper: v["helper"].as_str().map(PathBuf::from),
        }
    }

    /// Send only explicitly configured phrases, never the entire settings file.
    fn command_config(&self) -> Value {
        match &self.commands {
            Some(commands) => json!({"commands": commands}),
            None => json!({"stop_words": self.stop_words}),
        }
    }

    /// Where the model lives: the configured path or `CODER_HOME/models`.
    pub(crate) fn model(&self, home: &Path) -> PathBuf {
        self.model_path
            .clone()
            .unwrap_or_else(|| home.join("models").join(MODEL_FILE))
    }
}

/// An event from the helper. Mirrors `voice/src/protocol.rs`.
#[derive(Debug, Deserialize, PartialEq)]
#[serde(tag = "type", rename_all = "snake_case")]
pub(crate) enum Event {
    Ready {},
    #[serde(skip)]
    Busy,
    Recording,
    Level {
        rms: f32,
        voice: bool,
    },
    Rewind {
        keep: usize,
    },
    Partial {
        text: String,
        stable: usize,
    },
    Final {
        text: String,
        reason: String,
    },
    Cancelled,
    Progress {
        done: u64,
        total: u64,
    },
    Downloaded {},
    ModelDamaged,
    IsolationDamaged,
    Error {
        message: String,
        fatal: bool,
    },
    /// Not sent by the helper: its stdout closed.
    #[serde(skip)]
    Exited,
}

fn diagnostics() -> Stdio {
    std::env::var_os("CODER_VOICE_LOG")
        .and_then(|path| {
            std::fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(path)
                .ok()
        })
        .map_or_else(Stdio::null, Stdio::from)
}

/// A short-lived download process.
struct Helper {
    child: Child,
    stdin: Option<ChildStdin>,
    events: mpsc::Receiver<Event>,
}

impl Helper {
    fn spawn(program: &Path, args: &[String]) -> std::io::Result<Self> {
        let mut child = Command::new(program)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            // whisper.cpp logs to stderr. It must not reach the screen, but
            // CODER_VOICE_LOG can keep it for diagnosis.
            .stderr(diagnostics())
            .spawn()?;
        let stdout = child.stdout.take().expect("piped stdout");
        let (tx, events) = mpsc::channel();
        std::thread::Builder::new()
            .name("voice-events".into())
            .spawn(move || {
                for line in BufReader::new(stdout).lines() {
                    let Ok(line) = line else { break };
                    if let Ok(event) = serde_json::from_str::<Event>(&line)
                        && tx.send(event).is_err()
                    {
                        return;
                    }
                }
                let _ = tx.send(Event::Exited);
            })?;
        Ok(Self {
            stdin: child.stdin.take(),
            child,
            events,
        })
    }

    #[cfg(test)]
    fn send(&mut self, command: &Value) {
        if let Some(stdin) = &mut self.stdin
            && writeln!(stdin, "{command}")
                .and_then(|()| stdin.flush())
                .is_err()
        {
            self.stdin = None;
        }
    }
}

impl Drop for Helper {
    fn drop(&mut self) {
        // Closing stdin ends `serve`. A download is stopped outright.
        self.stdin = None;
        if self.child.try_wait().ok().flatten().is_none() {
            std::thread::sleep(Duration::from_millis(20));
            if self.child.try_wait().ok().flatten().is_none() {
                let _ = self.child.kill();
            }
        }
        let _ = self.child.wait();
    }
}

/// Where voice mode stands.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub(crate) enum Phase {
    #[default]
    Off,
    /// Waiting for a yes or no to download the model.
    Consent {
        download: bool,
        repair: bool,
    },
    Downloading,
    Loading,
    Ready,
    /// Ignore recording shortcuts in this TUI.
    Muted,
    Recording,
    /// Stopped; waiting for the final text.
    Finishing,
}

/// Hiding the hardware cursor must not insert a blank into editable text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Cursor {
    Native,
    Hidden,
    Glyph(&'static str),
}

/// The second tap awaits a possible third; literal pairs still occupy two cells.
#[derive(Clone, Copy)]
struct SpacePair {
    at: Instant,
    literal: bool,
}

/// Voice mode state owned by the screen.
#[derive(Default)]
pub(crate) struct Voice {
    pub phase: Phase,
    pub settings: Settings,
    helper: Option<Helper>,
    recording: Option<client::Recording>,
    /// Recent input levels, newest last, from 0 to 1.
    pub levels: VecDeque<f32>,
    pub speaking: bool,

    /// Pending cancel acknowledgments from a legacy test stream.
    cancelling: usize,
    pub progress: (u64, u64),
    /// Which managed model the setup dialog is displaying.
    setting_up_isolator: bool,
    pub started: Option<Instant>,
    /// The editor owns the cursor after a key or paste in this phase.
    edited_at: Option<Instant>,
    /// A pending space follows the live cursor without editing the text.
    tap: Option<Instant>,
    pair: Option<SpacePair>,
    /// Hold a final arriving between taps until mute is ruled out.
    deferred_final: Option<Event>,
    home: Option<PathBuf>,
}

impl Voice {
    /// Redraw on blink boundaries even when recent meter events reset `drawn`.
    pub(super) fn animation_due(&self, drawn: Instant, now: Instant) -> bool {
        let interval = match self.phase {
            Phase::Recording => 125,
            Phase::Loading | Phase::Finishing | Phase::Downloading => 80,
            _ => return false,
        };
        now.saturating_duration_since(drawn) >= Duration::from_millis(interval)
            || self.cursor(drawn) != self.cursor(now)
    }

    pub(crate) fn active(&self) -> bool {
        self.phase != Phase::Off
    }

    pub(super) fn cursor(&self, now: Instant) -> Cursor {
        let visible = |start| now.saturating_duration_since(start).as_millis() % 1000 < 500;
        // Meter redraws reposition the native cursor and can repeatedly reset
        // the terminal's own blink timer. Only take over during dictation.
        match (self.phase, self.edited_at) {
            (Phase::Recording | Phase::Finishing, Some(last_edit)) => {
                if visible(last_edit) {
                    Cursor::Native
                } else {
                    Cursor::Hidden
                }
            }
            (Phase::Recording, None) if self.started.is_some_and(visible) => {
                Cursor::Glyph(if self.settings.emoji_cursor {
                    "🎤"
                } else {
                    "◉ "
                })
            }
            (Phase::Recording, None) => Cursor::Glyph("  "),
            (Phase::Finishing, None) => Cursor::Glyph(spinner(now)),
            _ => Cursor::Native,
        }
    }

    pub(super) fn manual_input(&mut self) {
        if matches!(self.phase, Phase::Recording | Phase::Finishing) {
            self.edited_at = Some(Instant::now());
        }
    }

    pub(super) fn space_preview(&self) -> &'static str {
        if self.tap.is_some() {
            " "
        } else if self.pair.is_some_and(|p| p.literal) {
            "  "
        } else {
            ""
        }
    }

    pub(super) fn clear_tap(&mut self) {
        self.tap = None;
        self.pair = None;
    }

    fn reset_recording(&mut self) {
        self.levels.clear();
        self.speaking = false;
        self.started = None;
        self.edited_at = None;
        self.clear_tap();
        self.deferred_final = None;
    }
}

/// Map an RMS level to 0..1 on a decibel scale from -60 dB to -10 dB.
pub(crate) fn loudness(rms: f32) -> f32 {
    let db = 20. * rms.max(1e-6).log10();
    ((db + 60.) / 50.).clamp(0., 1.)
}

/// A bar for a 0..1 level.
pub(crate) fn bar(level: f32) -> char {
    const BARS: [char; 8] = ['▁', '▂', '▃', '▄', '▅', '▆', '▇', '█'];
    BARS[((level * 7.).round() as usize).min(7)]
}

/// Find the helper binary: the setting, `CODER_VOICE_HELPER`, next to the
/// running `coder`, or on `PATH`.
fn helper_path(settings: &Settings) -> PathBuf {
    if let Some(path) = &settings.helper {
        return path.clone();
    }
    if let Some(path) = std::env::var_os("CODER_VOICE_HELPER") {
        return path.into();
    }
    if let Ok(exe) = std::env::current_exe()
        && let Some(dir) = exe.parent()
    {
        let sibling = dir.join("coder-voice");
        if sibling.is_file() {
            return sibling;
        }
    }
    PathBuf::from("coder-voice")
}

impl Screen {
    fn voice_home(&self) -> Option<PathBuf> {
        self.status.source.as_ref().map(|s| s.home.clone())
    }

    fn voice_config(&self) -> Value {
        self.voice_home()
            .and_then(|home| crate::config::settings(&crate::auth::Store(home)).ok())
            .unwrap_or_else(|| json!({}))
    }

    /// Persist `voice.enabled` so voice mode survives a restart.
    fn save_voice_enabled(&mut self, enabled: bool) {
        let Some(home) = self.voice_home() else {
            return;
        };
        let store = crate::auth::Store(home);
        let result = (|| -> anyhow::Result<()> {
            let _guard = store.lock("config.lock")?;
            let mut settings = crate::config::settings_for_update(&store)?;
            if !settings["voice"].is_object() {
                settings["voice"] = json!({});
            }
            settings["voice"]["enabled"] = json!(enabled);
            store.write("config.json", &serde_json::to_vec_pretty(&settings)?)?;
            Ok(())
        })();
        if let Err(error) = result {
            self.notice(format!("Could not save the voice setting, {error:#}"), true);
        }
    }

    /// Handle local `/voice` commands. Only on/off change saved preferences.
    pub(super) fn voice_command(&mut self, arg: &str) {
        let turn_on = match arg {
            "" => !self.voice.active(),
            "on" => true,
            "off" => false,
            "mute" | "unmute" => {
                if arg == "mute" {
                    self.voice_detach();
                }
                if !matches!(self.voice.phase, Phase::Ready | Phase::Muted) {
                    self.notice("Voice input must be ready first · /voice on".into(), true);
                    return;
                }
                self.voice.clear_tap();
                self.voice.phase = if arg == "mute" {
                    Phase::Muted
                } else {
                    Phase::Ready
                };
                return;
            }
            _ => {
                self.notice(format!("Use /voice [{}]", OPTIONS.join(", ")), true);
                return;
            }
        };
        if turn_on {
            self.voice_on(true);
        } else {
            self.voice_detach();
            self.voice_off();
            self.save_voice_enabled(false);
            self.notice("voice · off".into(), true);
        }
    }

    /// Turn voice mode on at startup when the setting says so, without
    /// asking to download anything.
    pub(super) fn voice_restore(&mut self) {
        if self.voice.phase != Phase::Off || self.voice.home.is_some() {
            return;
        }
        let Some(home) = self.voice_home() else {
            return;
        };
        self.voice.home = Some(home);
        if Settings::from_config(&self.voice_config()).enabled {
            self.voice_on(false);
        }
    }

    fn voice_on(&mut self, ask: bool) {
        let Some(home) = self.voice_home() else {
            self.notice("Voice input starts once the session is ready".into(), true);
            return;
        };
        self.voice.home = Some(home.clone());
        let store = crate::auth::Store(home.clone());
        if ask && let Err(error) = crate::config::initialize_settings(&store) {
            self.notice(format!("Cannot initialize config.json: {error}"), true);
            return;
        }
        let config = match crate::config::settings(&store) {
            Ok(config) => config,
            Err(error) => {
                self.notice(format!("Cannot read voice settings: {error}"), true);
                return;
            }
        };
        self.voice_detach();
        self.voice.settings = Settings::from_config(&config);
        self.voice_require_models(&home, ask);
    }

    fn voice_require_models(&mut self, home: &Path, ask: bool) {
        let model = self.voice.settings.model(home);
        let isolator = isolator_path(home);
        self.voice.setting_up_isolator = model.is_file();
        if self.voice.setting_up_isolator && isolator.is_file() {
            if let Some(value) = &self.voice.settings.commands
                && let Err(e) = commands::Bindings::parse(value)
            {
                self.voice_off();
                self.notice(format!("Check voice.commands in config.json: {e}"), true);
                return;
            }
            self.voice_ready();
        } else if ask {
            self.voice.phase = Phase::Consent {
                download: true,
                repair: false,
            };
        } else {
            self.notice(
                "Voice mode is on in settings but the model is missing · /voice to download it"
                    .into(),
                true,
            );
        }
    }

    fn voice_off(&mut self) {
        self.end_speech(true);
        self.voice.recording = None;
        self.voice.cancelling = 0;
        self.voice.helper = None;
        self.voice.phase = Phase::Off;
        self.voice.reset_recording();
    }

    fn voice_ready(&mut self) {
        self.voice.phase = Phase::Ready;
        if !self.voice.settings.enabled {
            self.save_voice_enabled(true);
        }
        let key = if self.voice.settings.trigger == "ctrl+space" {
            "Ctrl+Space"
        } else {
            "double Space"
        };
        let action = if self.voice.settings.submit {
            "send"
        } else {
            "review"
        };
        self.notice(
            format!("voice · on · {key} to talk, again to {action} · triple Space to mute"),
            true,
        );
    }

    fn voice_busy(&mut self) {
        self.voice.recording = None;
        self.voice.reset_recording();
        self.voice.phase = Phase::Ready;
        self.notice(
            "Voice in use by another Coder session · try again".into(),
            true,
        );
    }

    fn voice_spawn(&mut self, args: &[String], phase: Phase) {
        let program = helper_path(&self.voice.settings);
        match Helper::spawn(&program, args) {
            Ok(helper) => {
                self.voice.helper = Some(helper);
                self.voice.phase = phase;
            }
            Err(error) => {
                self.voice_off();
                self.notice(
                    format!(
                        "Could not start {} ({error}). Install coder-voice next to coder \
                         or set voice.helper in config.json",
                        program.display()
                    ),
                    true,
                );
            }
        }
    }

    fn voice_download(&mut self) {
        let Some(home) = self.voice.home.clone() else {
            return;
        };
        self.voice.progress = (0, 0);
        if self.voice.setting_up_isolator {
            self.voice_spawn(
                &[
                    "download-isolator".into(),
                    "--dest".into(),
                    isolator_path(&home).display().to_string(),
                ],
                Phase::Downloading,
            );
            return;
        }
        let model = self.voice.settings.model(&home);
        let mut args = vec![
            "download".into(),
            "--dest".into(),
            model.display().to_string(),
            "--sha1".into(),
            MODEL_SHA1.into(),
        ];
        args.extend(self.voice.settings.model_urls.iter().cloned());
        self.voice_spawn(&args, Phase::Downloading);
    }

    #[cfg(test)]
    fn voice_send(&mut self, command: Value) {
        if let Some(helper) = &mut self.voice.helper {
            helper.send(&command);
        }
    }

    fn voice_start(&mut self) {
        self.voice.reset_recording();
        // Isolated composer fixtures supply a synchronous capture without a store.
        #[cfg(test)]
        if self.voice.home.is_none() {
            self.voice_recording();
            self.voice_send(json!({"type": "start"}));
            return;
        }
        let Some(home) = self.voice.home.as_deref() else {
            return;
        };
        match client::Recording::start(home, &self.voice.settings) {
            Ok(Some(recording)) => {
                self.voice.recording = Some(recording);
                self.voice.phase = Phase::Loading;
            }
            Ok(None) => self.voice_busy(),
            Err(e) => self.notice(format!("voice · {e}"), true),
        }
    }

    fn voice_recording(&mut self) {
        self.voice.phase = Phase::Recording;
        self.voice.started = Some(Instant::now());
    }

    fn voice_stop(&mut self) {
        self.voice.phase = Phase::Finishing;
        self.voice.edited_at = None;
        self.voice.tap = None;
        if let Some(recording) = &self.voice.recording
            && let Err(e) = recording.stop()
        {
            self.voice_detach();
            self.notice(format!("voice · {e} · try again"), true);
        }
        #[cfg(test)]
        self.voice_send(json!({"type": "stop"}));
    }

    /// Changing drafts must never apply a pending final to a different input.
    pub(super) fn voice_detach(&mut self) {
        self.voice.clear_tap();
        if matches!(
            self.voice.phase,
            Phase::Loading | Phase::Recording | Phase::Finishing
        ) {
            self.voice_close(false);
        }
    }

    fn voice_close(&mut self, discard: bool) {
        self.voice.recording = None;
        #[cfg(test)]
        self.voice_send(json!({"type": "cancel"}));
        if self.voice.helper.is_some() {
            self.voice.cancelling += 1;
        }
        self.end_speech(discard);
        self.voice.reset_recording();
        self.voice.phase = Phase::Ready;
        if discard {
            self.flash = Some((Instant::now(), "  Dictation cancelled".into()));
        }
    }

    /// Apply helper events. Returns whether anything visible changed.
    pub(super) fn poll_voice(
        &mut self,
        tx: &mpsc::Sender<super::Input>,
        cancel: &std::sync::atomic::AtomicBool,
    ) -> bool {
        let mut changed = self.expire_spaces(Instant::now());
        // Keep the draft stable during the third-tap window. In particular,
        // never deliver a pending final ahead of a mute or cancellation.
        if self.voice.pair.is_some() {
            return changed;
        }
        if self.voice.deferred_final.is_some() && self.voice.tap.is_some() {
            return changed;
        }
        if let Some(event) = self.voice.deferred_final.take() {
            self.voice_event(event, tx, cancel);
            changed = true;
        }
        // Downloaded replaces the helper. Read from its new receiver rather
        // than applying the old downloader's queued exit to the recognizer.
        while let Some(event) = self
            .voice
            .helper
            .as_ref()
            .and_then(|helper| helper.events.try_recv().ok())
            .or_else(|| self.voice.recording.as_ref()?.events.try_recv().ok())
        {
            if self.voice.tap.is_some() && matches!(event, Event::Final { .. }) {
                self.voice.deferred_final = Some(event);
                break;
            }
            changed = true;
            self.voice_event(event, tx, cancel);
        }
        changed
    }

    fn voice_event(
        &mut self,
        event: Event,
        tx: &mpsc::Sender<super::Input>,
        cancel: &std::sync::atomic::AtomicBool,
    ) {
        match event {
            Event::Ready {} => self.voice_ready(),
            Event::Busy => self.voice_busy(),
            Event::Recording => {
                if self.voice.phase == Phase::Loading {
                    self.voice_recording();
                }
            }
            Event::Level { rms, voice } => {
                if self.voice.phase == Phase::Recording {
                    if self.voice.levels.len() == LEVELS {
                        self.voice.levels.pop_front();
                    }
                    self.voice.levels.push_back(loudness(rms));
                    self.voice.speaking = voice;
                }
            }
            Event::Rewind { .. } | Event::Partial { .. } | Event::Final { .. }
                if self.voice.cancelling > 0 => {}
            Event::Rewind { keep } => {
                if matches!(self.voice.phase, Phase::Recording | Phase::Finishing) {
                    self.voice_rewind(keep);
                }
            }
            Event::Partial { text, stable } => {
                if matches!(self.voice.phase, Phase::Recording | Phase::Finishing) {
                    self.voice_revision(super::clean(&text).trim(), stable);
                }
            }
            // A final that crosses a cancel belongs to a dictation that is
            // already closed; the draft must not change.
            Event::Final { text, reason }
                if matches!(self.voice.phase, Phase::Recording | Phase::Finishing) =>
            {
                self.voice_final(&text, &reason, tx, cancel);
            }
            Event::Final { .. } => {}
            Event::Cancelled if self.voice.recording.is_some() => self.voice_close(true),
            Event::Cancelled => self.voice.cancelling = self.voice.cancelling.saturating_sub(1),
            Event::Progress { done, total } => self.voice.progress = (done, total),
            Event::Downloaded {} => {
                self.voice.helper = None;
                if let Some(home) = self.voice.home.clone() {
                    self.voice_require_models(&home, true);
                }
            }
            Event::ModelDamaged | Event::IsolationDamaged => {
                // Dropping this helper also discards its queued exit event.
                self.voice_off();
                self.voice.setting_up_isolator = matches!(event, Event::IsolationDamaged);
                if self.voice.setting_up_isolator || self.voice.settings.model_path.is_none() {
                    self.voice.phase = Phase::Consent {
                        download: true,
                        repair: true,
                    };
                } else {
                    self.notice("voice · check the configured model file".into(), true);
                }
            }
            Event::Error {
                message,
                fatal: true,
            } if self.voice.recording.is_some() => {
                self.voice_detach();
                self.notice(
                    format!("voice · {} · try again", super::clean(&message)),
                    true,
                );
            }
            Event::Error { message, fatal } => {
                if fatal {
                    self.voice_off();
                }
                self.notice(format!("voice · {}", super::clean(&message)), true);
                if self.voice.phase == Phase::Recording && message.contains("microphone") {
                    self.end_speech(true);
                    self.voice.reset_recording();
                    self.voice.phase = Phase::Ready;
                }
            }
            Event::Exited => {
                if self.voice.phase != Phase::Off {
                    self.voice_off();
                    self.notice(
                        "voice · the speech helper stopped · /voice to restart".into(),
                        true,
                    );
                }
            }
        }
    }

    fn voice_final(
        &mut self,
        text: &str,
        reason: &str,
        tx: &mpsc::Sender<super::Input>,
        cancel: &std::sync::atomic::AtomicBool,
    ) {
        self.voice.recording = None;
        if reason == "cancel" {
            self.end_speech(true);
            self.voice.reset_recording();
            self.voice.phase = Phase::Ready;
            self.flash = Some((Instant::now(), "  Dictation cancelled".into()));
            return;
        }
        let text = super::clean(text).trim().to_owned();
        if !text.is_empty() {
            self.voice_revision(&text, text.len());
        }
        self.end_speech(text.is_empty());
        if reason == "voice_off" {
            // Detach the accepted draft before closing the helper. Never press Enter.
            self.voice_command("off");
            return;
        }
        self.voice.reset_recording();
        if self.voice.phase != Phase::Off {
            self.voice.phase = Phase::Ready;
        }
        if text.is_empty() {
            let note = if reason == "submit" {
                "  Nothing dictated before submit · not sent"
            } else if reason == "no_speech" {
                "  Dictation stopped · no speech heard"
            } else {
                "  No speech recognized"
            };
            self.flash = Some((Instant::now(), note.into()));
            return;
        }
        if (reason == "submit" || (reason != "review" && self.voice.settings.submit))
            && !self.input.trim().is_empty()
        {
            self.menu_closed = true;
            self.key(KeyEvent::new(K::Enter, M::NONE), tx, cancel);
        }
    }

    /// Only commit ordinary typing. A gesture preview never reaches the draft,
    /// the speech ownership ranges, or an undo/redo snapshot.
    pub(super) fn commit_space_preview(&mut self) {
        let text = self.voice.space_preview();
        self.voice.clear_tap();
        if !text.is_empty() {
            self.checkpoint(true);
            self.insert(text);
        }
    }

    /// A pair is a prefix of a mute gesture. Never send Start or Stop until
    /// another key rules out a triple, or the third-tap deadline passes.
    fn resolve_pair(&mut self) -> bool {
        if self.voice.pair.is_none() {
            return false;
        }
        if !self.voice.space_preview().is_empty() {
            self.commit_space_preview();
            return true;
        }
        self.voice.clear_tap();
        match self.voice.phase {
            Phase::Ready => self.voice_start(),
            Phase::Loading => self.voice_close(true),
            Phase::Recording => self.voice_stop(),
            _ => return false,
        }
        true
    }

    fn expire_spaces(&mut self, now: Instant) -> bool {
        let window = Duration::from_millis(self.voice.settings.double_tap_ms);
        if self
            .voice
            .tap
            .is_some_and(|at| now.duration_since(at) > window)
        {
            self.commit_space_preview();
            return true;
        }
        self.voice
            .pair
            .is_some_and(|p| now.duration_since(p.at) > window)
            && self.resolve_pair()
    }

    fn space_tap(&mut self, now: Instant) {
        if self.voice.pair.take().is_some() {
            let muted = self.voice.phase == Phase::Muted;
            self.voice_command(if muted { "unmute" } else { "mute" });
        } else if self.voice.tap.take().is_some() {
            let literal = self.voice.settings.trigger == "ctrl+space"
                || matches!(self.voice.phase, Phase::Muted | Phase::Finishing);
            self.voice.pair = Some(SpacePair { at: now, literal });
        } else {
            self.voice.tap = Some(now);
        }
    }

    /// Consume only recording controls; route editing to the ordinary composer.
    pub(super) fn voice_key(&mut self, k: KeyEvent) -> bool {
        let now = Instant::now();
        self.expire_spaces(now);
        let ctrl = k.modifiers.contains(M::CONTROL);
        let cancel = k.code == K::Esc || (ctrl && k.code == K::Char('c'));
        if self.voice.phase == Phase::Off {
            return false;
        }
        if self.voice.setup_open() {
            return true;
        }
        if self.prompt().is_some()
            || self.foreground.is_some()
            || self.session_picker.active
            || self.help
        {
            self.voice.clear_tap();
            return false;
        }
        if k.code == K::Char(' ') && !k.modifiers.intersects(M::CONTROL | M::ALT) && !self.normal {
            // Let a completed Finder drop consume its own separator first.
            if self.edits.drop_path.is_some() && self.capture_drop(k, true) {
                return true;
            }
            self.voice.manual_input();
            self.flash = None;
            self.space_tap(now);
            return true;
        }
        if !self.voice.space_preview().is_empty() {
            self.commit_space_preview();
        }
        if cancel {
            let pending = self.voice.pair.take().is_some();
            if matches!(
                self.voice.phase,
                Phase::Loading | Phase::Recording | Phase::Finishing
            ) {
                self.voice_close(true);
                return true;
            }
            return pending;
        }
        let starting = self.voice.phase == Phase::Loading && self.voice.pair.is_some();
        self.resolve_pair();
        if starting && k.code == K::Enter && k.modifiers.is_empty() {
            return true;
        }
        let ctrl_space = self.voice.settings.trigger == "ctrl+space"
            && (k.code == K::Null || (ctrl && k.code == K::Char(' ')));
        let enter = k.code == K::Enter && k.modifiers.is_empty();
        match self.voice.phase {
            Phase::Ready if ctrl_space => self.voice_start(),
            Phase::Loading if enter || ctrl_space => self.voice_close(true),
            Phase::Recording if enter || ctrl_space => self.voice_stop(),
            Phase::Finishing if enter || ctrl_space => (),
            _ => return false,
        }
        true
    }

    /// The footer while voice mode has something to say, or `None` to show
    /// the usual footer.
    pub(super) fn voice_footer(&self, w: usize, now: Instant) -> Option<Row> {
        use ratatui::style::Stylize;
        let p = self.theme;
        let key = if self.voice.settings.trigger == "ctrl+space" {
            "ctrl+space"
        } else {
            "double space"
        };
        let ms = now.saturating_duration_since(*EPOCH).as_millis();
        let fit = |s: &str| super::theme::fit(s, w);
        match self.voice.phase {
            Phase::Off
            | Phase::Ready
            | Phase::Muted
            | Phase::Consent { .. }
            | Phase::Downloading => None,
            Phase::Loading => Some(
                Row::from(fit(&format!(
                    "  {} Loading voice model…  esc cancels",
                    spinner(now)
                )))
                .fg(p.dim),
            ),
            Phase::Finishing => Some(
                Row::from(fit(&format!(
                    "  {} transcribing…  esc cancels",
                    spinner(now)
                )))
                .fg(p.accent),
            ),
            Phase::Recording => {
                let elapsed = self.voice.started.map_or(0, |t| t.elapsed().as_secs());
                // A dot that breathes while you speak and blinks slowly
                // otherwise.
                let pulse = (ms / if self.voice.speaking { 250 } else { 600 }).is_multiple_of(2);
                let mut row = Row::from("  ");
                row.push_span(if pulse { "●" } else { "○" }.fg(p.err).bold());
                row.push_span(" REC ".fg(p.err).bold());
                let padding = LEVELS.saturating_sub(self.voice.levels.len());
                row.push_span(" ".repeat(padding));
                for &level in &self.voice.levels {
                    row.push_span(bar(level).to_string().fg(meter_color(p, level)));
                }
                let action = if self.voice.settings.submit {
                    "sends"
                } else {
                    "stops"
                };
                let tail = format!(
                    " {}:{:02} · {key} {action} · esc cancels",
                    elapsed / 60,
                    elapsed % 60
                );
                let room = w.saturating_sub(row.width());
                row.push_span(super::theme::fit(&tail, room).fg(p.dim));
                Some(row)
            }
        }
    }

    /// Live session state, not the saved startup preference. Loading and
    /// capture have dedicated footers; setup is not ready to record yet.
    pub(super) fn voice_status(&self) -> Option<(&'static str, Color)> {
        match self.voice.phase {
            Phase::Off => Some(("voice off", self.theme.dim)),
            Phase::Ready => Some(("voice on", self.theme.ok)),
            Phase::Muted => Some(("voice muted", self.theme.warning)),
            _ => None,
        }
    }

    pub(super) fn voice_hint(&self) -> Option<&'static str> {
        match self.voice.phase {
            Phase::Muted => Some("triple space to unmute"),
            Phase::Ready if self.voice.settings.trigger == "ctrl+space" => {
                Some("ctrl+space to talk · triple space to mute")
            }
            Phase::Ready => Some("double space to talk · triple space to mute"),
            _ => None,
        }
    }
}

fn meter_color(p: super::Theme, level: f32) -> Color {
    if level > 0.85 {
        p.warning
    } else {
        super::theme::blend(p.dim, p.accent, f64::from(level) * 1.4)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::terminal::Screen;
    use std::sync::atomic::AtomicBool;

    const FAKE: &str = r#"while read -r line; do case "$line" in
        *start*) echo '{"type":"recording"}'; echo '{"type":"level","rms":0.05,"voice":true}';
                 echo '{"type":"partial","text":"привет мир","stable":0}';;
        *stop*) echo '{"type":"final","text":"привет мир","reason":"stop"}';;
        *cancel*) echo '{"type":"cancelled"}';;
        esac; done"#;

    fn ready_screen() -> Screen {
        let mut s = Screen::default();
        s.voice.phase = Phase::Ready;
        s.voice.helper =
            Some(Helper::spawn(Path::new("sh"), &["-c".into(), FAKE.into()]).expect("sh runs"));
        s
    }

    /// Route a key the way the event loop does: voice mode first.
    fn key(s: &mut Screen, code: K, tx: &mpsc::Sender<crate::terminal::Input>) {
        let cancel = AtomicBool::new(false);
        let k = KeyEvent::new(code, M::NONE);
        if !s.voice_key(k) {
            assert!(s.key(k, tx, &cancel));
        }
    }

    fn settle_pair(s: &mut Screen) {
        let at = s.voice.pair.expect("second space pending").at;
        let window = Duration::from_millis(s.voice.settings.double_tap_ms);
        assert!(
            !s.expire_spaces(at + window),
            "third tap is still allowed at the boundary"
        );
        assert!(s.expire_spaces(at + window + Duration::from_millis(1)));
    }

    fn wait_for(
        s: &mut Screen,
        tx: &mpsc::Sender<crate::terminal::Input>,
        done: impl Fn(&Screen) -> bool,
    ) {
        let cancel = AtomicBool::new(false);
        let deadline = Instant::now() + Duration::from_secs(5);
        while !done(s) {
            assert!(Instant::now() < deadline, "helper did not answer");
            s.poll_voice(tx, &cancel);
            std::thread::sleep(Duration::from_millis(5));
        }
    }

    fn setup_rows(s: &mut Screen, (w, h): (u16, u16)) -> Vec<String> {
        let mut term = ratatui::Terminal::new(ratatui::backend::TestBackend::new(w, h)).unwrap();
        term.draw(|f| s.render(f, Instant::now())).unwrap();
        term.backend()
            .buffer()
            .content
            .chunks(usize::from(w))
            .map(|row| row.iter().map(|cell| cell.symbol()).collect())
            .collect()
    }

    #[test]
    fn voice_option_hint_is_dim_and_display_only() {
        let mut s = Screen::default();
        let (tx, _rx) = mpsc::channel();
        let mut term = ratatui::Terminal::new(ratatui::backend::TestBackend::new(48, 14)).unwrap();
        let mut rows = Vec::new();
        for c in "/voice".chars() {
            key(&mut s, K::Char(c), &tx);
        }
        for next in [None, Some(' '), Some('m')] {
            if let Some(c) = next {
                key(&mut s, K::Char(c), &tx);
            }
            let before = (s.input.clone(), s.cursor);
            term.draw(|f| s.render(f, Instant::now())).unwrap();
            let pos = term.backend().cursor_position();
            let line = term
                .backend()
                .buffer()
                .content
                .chunks(48)
                .nth(pos.y as usize)
                .unwrap();
            let text: String = line[2..].iter().map(|c| c.symbol()).collect();
            let suffix = text[s.input.len()..].trim_end();
            assert_eq!(before, (s.input.clone(), s.cursor));
            assert!(
                line[2..2 + s.input.len()]
                    .iter()
                    .all(|c| c.fg == s.theme.text)
            );
            let dim = line[2 + s.input.len()..2 + s.input.len() + suffix.len()]
                .iter()
                .all(|c| c.fg == s.theme.dim);
            rows.push(vec![pos.x as u32, u32::from(dim)]);
            rows.push(suffix.chars().map(u32::from).collect());
            if next == Some(' ') {
                assert_eq!(suffix, "[on, off, mute, unmute]");
                assert!(dim && s.choices().is_empty());
            } else {
                assert!(suffix.is_empty());
            }
        }
        assert_eq!(s.choices(), ["/voice mute"]);
        key(&mut s, K::Backspace, &tx);
        let wrapped = setup_rows(&mut s, (14, 14));
        assert!(wrapped.iter().any(|line| line.contains("unmute]")));
        assert_eq!((s.input.as_str(), s.cursor), ("/voice ", 7));
        key(&mut s, K::Left, &tx);
        assert!(!setup_rows(&mut s, (48, 14)).join("").contains("[on,"));
        crate::receipts::observe("voiceOptions.json", &rows);
    }

    #[test]
    fn mute_suspends_both_triggers_without_restarting_the_helper() {
        let mut rows = Vec::new();
        for ctrl in [false, true] {
            let mut s = ready_screen();
            if ctrl {
                s.voice.settings.trigger = "ctrl+space".into();
            }
            let id = s.voice.helper.as_ref().unwrap().child.id();
            let (tx, rx) = mpsc::channel();
            for command in ["/voice mute", "/voice unmute"] {
                s.set_input(command.into());
                key(&mut s, K::Enter, &tx);
                assert_eq!(s.voice.helper.as_ref().unwrap().child.id(), id);
                assert!(rx.try_recv().is_err());
                if ctrl {
                    let consumed = s.voice_key(KeyEvent::new(K::Char(' '), M::CONTROL));
                    assert_eq!(consumed, command == "/voice unmute");
                } else {
                    key(&mut s, K::Char(' '), &tx);
                    key(&mut s, K::Char(' '), &tx);
                    settle_pair(&mut s);
                }
                rows.push([
                    u8::from(s.voice.phase == Phase::Muted),
                    u8::from(s.voice.phase == Phase::Recording),
                    s.input.len() as u8,
                ]);
            }
        }
        crate::receipts::observe("voiceMute.json", &rows);
    }

    #[test]
    fn local_controls_keep_live_text_and_reject_late_submission() {
        let mut rows = Vec::new();
        for phase in [Phase::Recording, Phase::Finishing] {
            for command in ["off", "mute"] {
                let mut s = ready_screen();
                let (tx, rx) = mpsc::channel();
                s.set_input("typed".into());
                s.voice_start();
                s.voice_revision("live", 0);
                s.voice.phase = phase;
                s.voice_command(command);
                s.voice_event(
                    Event::Final {
                        text: "late".into(),
                        reason: "submit".into(),
                    },
                    &tx,
                    &AtomicBool::new(false),
                );
                rows.push([
                    u8::from(s.voice.phase == Phase::Off),
                    u8::from(s.voice.phase == Phase::Muted),
                    u8::from(s.voice.helper.is_some()),
                    u8::from(s.input == "typed live"),
                    u8::from(rx.try_recv().is_ok()),
                ]);
                if command == "mute" {
                    s.voice_command("unmute");
                    assert_eq!(s.voice.phase, Phase::Ready);
                    assert_eq!(s.input, "typed live");
                }
            }
        }
        let mut s = Screen::default();
        s.voice_command("mute");
        s.voice_command("unmute");
        assert_eq!(s.voice.phase, Phase::Off);
        crate::receipts::observe("voiceControls.json", &rows);
    }

    #[test]
    fn voice_cursor_blinks_without_editing_the_draft() {
        let (tx, rx) = mpsc::channel();
        let mut s = Screen::default();
        s.voice.phase = Phase::Ready;
        s.voice.settings.emoji_cursor = true;
        let mut term = ratatui::Terminal::new(ratatui::backend::TestBackend::new(28, 10)).unwrap();
        let mut rows = Vec::new();
        let mut observe = |s: &mut Screen, now| {
            let before = (s.input.clone(), s.cursor);
            term.draw(|f| s.render(f, now)).unwrap();
            let backend = term.backend();
            let input = backend
                .buffer()
                .content
                .chunks(28)
                .find(|line| line[0].symbol() == "›")
                .unwrap();
            let code = if !s.input.is_empty() {
                // Both halves of the editing blink preserve the underlying text.
                assert_eq!(input[2].symbol(), &s.input[..1]);
                0
            } else if backend.cursor_visible() {
                0
            } else {
                match input[2].symbol() {
                    "🎤" => 1,
                    " " => 2,
                    "◉" => 3,
                    glyph if glyph == spinner(now) => 4,
                    other => panic!("unexpected cursor {other:?}"),
                }
            };
            if backend.cursor_visible() {
                assert!(input.iter().all(|c| !matches!(c.symbol(), "🎤" | "◉")));
            }
            assert_eq!((&s.input, s.cursor), (&before.0, before.1));
            rows.push([code, u8::from(backend.cursor_visible())]);
        };
        observe(&mut s, Instant::now());
        for _ in 0..2 {
            key(&mut s, K::Char(' '), &tx);
        }
        settle_pair(&mut s);
        let start = s.voice.started.unwrap();
        for time in [0, 499, 500, 999, 1000] {
            observe(&mut s, start + Duration::from_millis(time));
        }
        s.voice.settings.emoji_cursor = false;
        observe(&mut s, start);
        key(&mut s, K::Char('x'), &tx);
        let edited = s.voice.edited_at.unwrap();
        for ms in [0, 499, 500, 999, 1000] {
            s.voice_event(
                Event::Level {
                    rms: 0.1,
                    voice: true,
                },
                &tx,
                &AtomicBool::new(false),
            );
            observe(&mut s, edited + Duration::from_millis(ms));
        }
        assert!(s.activity_tick(
            edited + Duration::from_millis(499),
            edited + Duration::from_millis(500),
            28
        ));
        key(&mut s, K::Esc, &tx);
        observe(&mut s, start);
        assert_eq!(s.input, "x");
        s.set_input(String::new());
        s.voice_start();
        key(&mut s, K::Enter, &tx);
        observe(&mut s, start);
        s.paste("note");
        let pasted = s.voice.edited_at.unwrap();
        observe(&mut s, pasted);
        observe(&mut s, pasted + Duration::from_millis(500));
        s.voice.settings.submit = false;
        s.voice_event(
            Event::Final {
                text: "hello".into(),
                reason: "stop".into(),
            },
            &tx,
            &AtomicBool::new(false),
        );
        observe(&mut s, start);
        assert_eq!(s.input, "note hello");
        assert!(rx.try_recv().is_err());
        assert_eq!(
            &rows[0..7],
            &[[0, 1], [1, 0], [1, 0], [2, 0], [2, 0], [1, 0], [3, 0]]
        );
        assert_eq!(
            &rows[7..13],
            &[[0, 1], [0, 1], [0, 0], [0, 0], [0, 1], [0, 1]]
        );
        assert_eq!(&rows[13..], &[[4, 0], [0, 1], [0, 0], [0, 1]]);
        crate::receipts::observe("voiceCursor.json", &rows);
    }

    #[test]
    fn voice_cursor_wraps_as_one_unit_and_restores_editing() {
        let mut s = Screen::default();
        s.voice.settings.emoji_cursor = true;
        s.set_input("123456789界".into());
        s.cursor = 9;
        s.voice_start();
        let start = s.voice.started.unwrap();
        let mut term = ratatui::Terminal::new(ratatui::backend::TestBackend::new(12, 9)).unwrap();
        for (ms, symbol) in [(0, "🎤"), (500, " "), (1000, "🎤")] {
            term.draw(|f| s.render(f, start + Duration::from_millis(ms)))
                .unwrap();
            assert!(!term.backend().cursor_visible());
            let buffer = term.backend().buffer();
            let y = buffer
                .content
                .chunks(12)
                .position(|r| r[0].symbol() == "›")
                .unwrap() as u16;
            assert_eq!(buffer[(10, y)].symbol(), "9");
            assert_eq!(buffer[(2, y + 1)].symbol(), symbol);
            assert_eq!(buffer[(4, y + 1)].symbol(), "界");
            assert_eq!((s.input.as_str(), s.cursor), ("123456789界", 9));
        }
        let (tx, _) = mpsc::channel();
        key(&mut s, K::Left, &tx);
        term.draw(|f| s.render(f, start)).unwrap();
        assert!(term.backend().cursor_visible());
        assert_eq!(term.backend().cursor_position().x, 10);
        let edited = s.voice.edited_at.unwrap();
        let shown = term.backend().buffer().clone();
        // Repainting the level meter must not hold the hardware cursor on.
        term.draw(|f| s.render(f, edited + Duration::from_millis(500)))
            .unwrap();
        assert!(!term.backend().cursor_visible());
        let y = term.backend().cursor_position().y;
        for x in 0..12 {
            assert_eq!(term.backend().buffer()[(x, y)], shown[(x, y)]);
        }
        key(&mut s, K::Right, &tx);
        term.draw(|f| s.render(f, Instant::now())).unwrap();
        assert!(term.backend().cursor_visible());
        assert_eq!(s.voice.phase, Phase::Recording);
    }

    #[test]
    fn voice_off_stays_local_even_with_a_stray_space() {
        let mut rows = Vec::new();
        for busy in [false, true] {
            for text in [
                "/voice off",
                " /voice off",
                "\t/voice   off \n",
                " /quit",
                "explain /voice off",
            ] {
                let mut s = ready_screen();
                if busy {
                    s.update(crate::terminal::Update::Active(true));
                }
                let (tx, rx) = mpsc::channel();
                if text.starts_with('\t') {
                    s.paste(text);
                } else {
                    for c in text.chars() {
                        key(&mut s, K::Char(c), &tx);
                    }
                }
                key(&mut s, K::Enter, &tx);
                let stopped = s.voice.phase == Phase::Off && s.voice.helper.is_none();
                let sent = rx.try_recv().is_ok();
                let queued = !s.queued.lines().is_empty();
                let control = text.trim_start().starts_with("/voice");
                assert_eq!(
                    (stopped, sent, queued),
                    (control, !control && !busy, !control && busy),
                    "{text:?}, busy={busy}"
                );
                rows.push([busy, stopped, sent, queued].map(u8::from));
            }
        }
        crate::receipts::observe("voiceOff.json", &rows);
    }

    #[test]
    fn setup_clicks_follow_the_visible_buttons_after_resize() {
        use crossterm::event::{Event as InputEvent, MouseButton, MouseEvent, MouseEventKind};
        use std::os::unix::fs::PermissionsExt;
        let dir = tempfile::tempdir().unwrap();
        let helper = dir.path().join("helper");
        std::fs::write(&helper, "#!/bin/sh\nread -r line\n").unwrap();
        std::fs::set_permissions(&helper, std::fs::Permissions::from_mode(0o700)).unwrap();
        let mut s = Screen::default();
        s.voice.home = Some(dir.path().to_owned());
        s.voice.settings.helper = Some(helper);
        s.set_input("draft".into());
        let click = |s: &mut Screen, size, label: &str| {
            let rows = setup_rows(s, size);
            let (row, text) = rows
                .iter()
                .enumerate()
                .find(|(_, r)| r.contains(label))
                .unwrap();
            let column = text.split_once(label).unwrap().0.chars().count();
            let event = InputEvent::Mouse(MouseEvent {
                kind: MouseEventKind::Down(MouseButton::Left),
                column: column as u16,
                row: row as u16,
                modifiers: M::NONE,
            });
            assert!(s.voice_setup_event(&event, size));
        };
        let wide = (90, 24);
        let key = |code| InputEvent::Key(KeyEvent::new(code, M::NONE));
        s.voice.phase = Phase::Consent {
            download: true,
            repair: false,
        };
        let rows = setup_rows(&mut s, wide).join("\n");
        for label in [
            "Voice input",
            "Whisper large-v3-turbo",
            MODEL_SIZE,
            MODEL_FILE,
            "Audio stays on this computer",
        ] {
            assert!(rows.contains(label), "missing {label}");
        }
        assert!(s.voice_setup_event(&InputEvent::Paste("y".into()), wide));
        assert!(s.voice_setup_event(&key(K::Enter), (10, 4)));
        assert_eq!(
            s.voice.phase,
            Phase::Consent {
                download: true,
                repair: false
            }
        );
        assert!(s.voice_setup_event(&key(K::Tab), wide));
        assert!(s.voice_setup_event(&key(K::Enter), wide));
        assert_eq!(s.voice.phase, Phase::Off);
        for size in [(12, 6), (26, 8), (40, 10), wide] {
            s.voice.phase = Phase::Consent {
                download: true,
                repair: false,
            };
            click(&mut s, size, if size.0 < 32 { "No" } else { "Not now" });
            assert_eq!(s.voice.phase, Phase::Off);
            s.voice.phase = Phase::Consent {
                download: true,
                repair: false,
            };
            click(&mut s, size, "Yes");
            assert_eq!(s.voice.phase, Phase::Downloading);
            assert!(s.voice.helper.is_some());
            assert!(s.voice_setup_event(&key(K::Enter), size));
            assert_eq!(s.voice.phase, Phase::Downloading);
            click(&mut s, (32, 9), "Cancel");
            assert_eq!(s.voice.phase, Phase::Off);
            assert!(s.voice.helper.is_none());
            assert_eq!(s.input, "draft");
        }
    }

    #[test]
    fn repair_requires_a_managed_checksum_failure_and_consent() {
        use crossterm::event::Event as InputEvent;
        use std::os::unix::fs::PermissionsExt;
        let dir = tempfile::tempdir().unwrap();
        let helper = dir.path().join("helper");
        std::fs::write(&helper, "#!/bin/sh\nread -r line\n").unwrap();
        std::fs::set_permissions(&helper, std::fs::Permissions::from_mode(0o700)).unwrap();
        let path = dir.path().join("models").join(MODEL_FILE);
        std::fs::create_dir(path.parent().unwrap()).unwrap();
        std::fs::write(&path, b"damaged").unwrap();
        let (tx, _rx) = mpsc::channel();
        let mut observations = Vec::new();
        for managed in [false, true] {
            for mismatch in [false, true] {
                for accept in [false, true] {
                    let mut s = Screen::default();
                    s.voice.home = Some(dir.path().to_owned());
                    s.voice.settings.helper = Some(helper.clone());
                    if !managed {
                        s.voice.settings.model_path = Some(dir.path().join("custom.bin"));
                    }
                    s.voice.phase = Phase::Loading;
                    let event = if mismatch {
                        serde_json::from_str(r#"{"type":"model_damaged"}"#).unwrap()
                    } else {
                        Event::Error {
                            message: "read failed".into(),
                            fatal: true,
                        }
                    };
                    s.voice_event(event, &tx, &AtomicBool::new(false));
                    let rows = setup_rows(&mut s, (90, 24)).join("\n");
                    let offered = rows.contains("Repair model");
                    assert_eq!(offered, managed && mismatch);
                    assert!(s.voice.helper.is_none());
                    if offered {
                        assert!(rows.contains("Voice model damaged"));
                        let key = if accept { K::Enter } else { K::Esc };
                        assert!(s.voice_setup_event(
                            &InputEvent::Key(KeyEvent::new(key, M::NONE)),
                            (90, 24)
                        ));
                    }
                    let started = s.voice.phase == Phase::Downloading && s.voice.helper.is_some();
                    assert_eq!(started, offered && accept);
                    assert_eq!(std::fs::read(&path).unwrap(), b"damaged");
                    observations.push([managed, mismatch, accept, offered, started].map(u8::from));
                }
            }
        }
        crate::receipts::observe("voiceRepair.json", &observations);
    }

    #[test]
    fn setup_displays_measured_download_progress() {
        let mut s = Screen::default();
        s.voice.phase = Phase::Downloading;
        let (tx, _rx) = mpsc::channel();
        let mut observations = Vec::new();
        for (done, total) in [
            (0, 0),
            (8_000_000, 0),
            (287_020_598, 0),
            (MODEL_BYTES - 1, 0),
            (MODEL_BYTES, 0),
            (287_020_598, MODEL_BYTES),
            (2, 3),
            (101, 100),
            (u64::MAX, u64::MAX),
        ] {
            s.voice_event(
                Event::Progress { done, total },
                &tx,
                &AtomicBool::new(false),
            );
            let rows = setup_rows(&mut s, (80, 20)).join("\n");
            let percent = rows
                .split_whitespace()
                .find_map(|s| s.strip_suffix('%'))
                .expect("progress percentage")
                .parse::<u64>()
                .unwrap();
            assert!(rows.contains("Cancel"));
            if done == 0 {
                assert!(rows.contains("0 / 574 MB") && rows.contains("Connecting"));
            }
            if done == 287_020_598 {
                assert!(rows.contains("287 / 574 MB") && rows.contains("50%"));
                assert!(rows.contains("━━") && rows.contains("──"));
            }
            if done == MODEL_BYTES {
                assert!(rows.contains("Verifying"));
                assert_eq!(s.voice.phase, Phase::Downloading);
            }
            observations.push([done, total, percent]);
        }
        crate::receipts::observe("voiceProgress.json", &observations);
    }

    #[test]
    fn downloader_exit_does_not_stop_the_new_recognizer() {
        use std::os::unix::fs::PermissionsExt;

        let home = tempfile::tempdir().expect("temporary home");
        let program = home.path().join("helper");
        std::fs::write(
            &program,
            "#!/bin/sh\necho '{\"type\":\"ready\"}'\ncat >/dev/null\n",
        )
        .expect("write helper");
        std::fs::set_permissions(&program, std::fs::Permissions::from_mode(0o700))
            .expect("executable helper");
        let mut s = ready_screen();
        s.voice.home = Some(home.path().to_owned());
        s.voice.settings.helper = Some(program);
        s.voice.phase = Phase::Downloading;
        std::fs::create_dir(home.path().join("models")).unwrap();
        std::fs::write(isolator_path(home.path()), []).unwrap();
        std::fs::write(s.voice.settings.model(home.path()), []).unwrap();
        // Both events are queued before the terminal's next poll.
        let (events, queue) = mpsc::channel();
        s.voice.helper.as_mut().expect("downloader").events = queue;
        events.send(Event::Downloaded {}).expect("download");
        events.send(Event::Exited).expect("exit");
        let (tx, _rx) = mpsc::channel();
        assert!(s.poll_voice(&tx, &AtomicBool::new(false)));
        assert!(matches!(s.voice.phase, Phase::Loading | Phase::Ready));
        wait_for(&mut s, &tx, |s| s.voice.phase == Phase::Ready);
    }

    #[test]
    fn local_frontend_and_unprompted_start() {
        let mut rows = Vec::new();
        for installed in [false, true] {
            let home = tempfile::tempdir().unwrap();
            std::fs::create_dir(home.path().join("models")).unwrap();
            std::fs::write(home.path().join("models").join(MODEL_FILE), []).unwrap();
            if installed {
                std::fs::write(isolator_path(home.path()), []).unwrap();
            }
            for setting in [None, Some(false), Some(true)] {
                let mut s = Screen::default();
                s.voice.home = Some(home.path().to_owned());
                s.voice.settings = Settings::from_config(&json!({"voice": {
                    "enabled":true, "isolation":setting,
                    "commands":{"private phrase":"stop_voice_input"}, "stop_words":["unused"]
                }}));
                s.voice_require_models(home.path(), true);
                if !installed {
                    assert!(s.voice.helper.is_none());
                    assert!(matches!(
                        s.voice.phase,
                        Phase::Consent { repair: false, .. }
                    ));
                    let screen = setup_rows(&mut s, (90, 24)).join("\n");
                    assert!(screen.contains("Inworld") && screen.contains("233 MB"));
                    rows.push([0, 0, 0]);
                    continue;
                }
                assert_eq!(s.voice.phase, Phase::Ready);
                assert!(s.voice.helper.is_none() && s.voice.recording.is_none());
                let start =
                    serde_json::to_value(client::request(home.path(), &s.voice.settings).unwrap())
                        .unwrap();
                let isolated = start["isolate"] == json!(isolator_path(home.path()));
                assert_eq!(
                    start["bindings"],
                    json!({"commands":{"private phrase":"stop_voice_input"}})
                );
                assert_eq!(start["language"], "auto");
                assert_eq!(start["sha1"], MODEL_SHA1);
                assert!(isolated);
                rows.push([installed, isolated, start.get("prompt").is_some()].map(u8::from));
            }
        }
        crate::receipts::observe("voiceFrontend.json", &rows);
    }

    #[test]
    fn double_space_records_and_second_double_space_sends() {
        let mut s = ready_screen();
        let (tx, rx) = mpsc::channel();
        for c in "fix".chars() {
            key(&mut s, K::Char(c), &tx);
        }
        key(&mut s, K::Char(' '), &tx);
        assert_eq!(
            s.display_draft().0,
            "fix ",
            "a single space is visible immediately"
        );
        assert_eq!(s.input, "fix", "a pending space is not an edit");
        key(&mut s, K::Char(' '), &tx);
        settle_pair(&mut s);
        assert_eq!(s.voice.phase, Phase::Recording);
        assert_eq!(
            s.input, "fix",
            "the first space of the double tap is taken back"
        );
        wait_for(&mut s, &tx, |s| s.edits.speech.is_some());
        assert_eq!(s.voice.levels.len(), 1);
        // Ordinary keys edit the same text the user sees.
        key(&mut s, K::Char('x'), &tx);
        assert_eq!(s.input, "fix привет мирx");
        key(&mut s, K::Char(' '), &tx);
        key(&mut s, K::Char(' '), &tx);
        settle_pair(&mut s);
        assert_eq!(s.voice.phase, Phase::Finishing);
        wait_for(&mut s, &tx, |s| s.voice.phase == Phase::Ready);
        let sent = rx.try_recv().expect("the dictation is sent");
        assert_eq!(sent.text, "fix привет мирx");
        assert!(s.input.is_empty());
    }

    #[test]
    fn spoken_edits_and_shutdown_are_local() {
        use super::commands::{Action, scan};
        let mut rows = Vec::new();
        let bindings = commands::Bindings::parse(&json!({
            "delete last two words":"delete_2_words", "remove the last 8 words":"delete_8_words",
            "remove last word":"delete_1_words", "delete the last word":"delete_1_words",
            "go go go":"submit_voice_input", "turn voice mode off":"disable_voice_mode",
            "turn off voice mode":"disable_voice_mode", "switch voice mode off":"disable_voice_mode",
            "switch off voice mode":"disable_voice_mode", "disable voice mode":"disable_voice_mode",
            "voice mode off":"disable_voice_mode", "turn voice off":"disable_voice_mode",
            "turn off voice":"disable_voice_mode"
        })).unwrap();
        for spoken in [
            "red blue green delete last two words",
            "old remove the last 8 words",
            "red blue REMOVE last word green go go go turn voice mode off",
            "red blue delete the last word green turn voice mode off Go Go Go",
            "red turn off voice mode",
            "red switch voice mode off",
            "red switch off voice mode",
            "red disable voice mode",
            "red voice mode off",
            "red turn voice off",
            "red turn off voice",
            "red turn voice mode on",
            "red delete last 0 words",
        ] {
            let (tx, rx) = mpsc::channel();
            let cancel = AtomicBool::new(false);
            let mut s = Screen::default();
            s.set_input("typed".into());
            s.voice_start();
            let r = scan(&bindings, spoken, 0, false);
            if let Some(keep) = r.keep {
                s.voice_event(Event::Rewind { keep }, &tx, &cancel);
            }
            let event = match r.action {
                Action::Continue => Event::Partial {
                    text: r.text[..r.visible].to_owned(),
                    stable: r.visible,
                },
                Action::Send => Event::Final {
                    text: r.text,
                    reason: "submit".into(),
                },
                Action::Cancel | Action::Review => panic!("unexpected action"),
                Action::Off => Event::Final {
                    text: r.text,
                    reason: "voice_off".into(),
                },
            };
            s.voice_event(event, &tx, &cancel);
            let sent: Vec<_> = rx.try_iter().map(|m| m.text).collect();
            rows.push(vec![
                u32::from(s.voice.phase == Phase::Off),
                u32::from(s.voice.phase == Phase::Recording),
                sent.len() as u32,
            ]);
            rows.push(s.input.chars().map(u32::from).collect());
            rows.push(sent.concat().chars().map(u32::from).collect());
        }
        crate::receipts::observe("voiceCommands.json", &rows);
    }

    #[test]
    fn spoken_off_persists_without_sending_or_queueing() {
        let dir = tempfile::tempdir().unwrap();
        let store = crate::auth::Store(dir.path().into());
        let route = crate::config::Route {
            provider: crate::config::RESPONSES.into(),
            base: String::new(),
            mode: String::new(),
            model: String::new(),
            key: None,
            effort: String::new(),
            gateway: Value::Null,
        };
        for busy in [false, true] {
            store
                .write(
                    "config.json",
                    br#"{"voice":{"enabled":true,"language":"fr"}}"#,
                )
                .unwrap();
            let mut s = ready_screen();
            s.status.source = Some(Box::new(crate::terminal::picker::Source::new(
                &store,
                &route,
                &Value::Null,
            )));
            if busy {
                s.update(crate::terminal::Update::Active(true));
            }
            let (tx, rx) = mpsc::channel();
            let cancel = AtomicBool::new(false);
            s.set_input("base".into());
            s.voice_start();
            s.voice_revision("review turn voice", 0);
            let off = || {
                serde_json::from_str(r#"{"type":"final","text":"review","reason":"voice_off"}"#)
                    .unwrap()
            };
            s.voice_event(off(), &tx, &cancel);
            s.voice_event(
                Event::Final {
                    text: "late".into(),
                    reason: "submit".into(),
                },
                &tx,
                &cancel,
            );
            assert!(s.voice.helper.is_none());
            assert_eq!(s.voice.phase, Phase::Off);
            assert_eq!(s.input, "base review");
            assert!(s.queued.lines().is_empty() && rx.try_recv().is_err());
            assert_eq!(
                s.voice_config()["voice"],
                json!({"enabled":false,"language":"fr"})
            );
        }
    }

    #[test]
    fn spoken_rewind_preserves_corrections_and_new_words() {
        let (tx, rx) = mpsc::channel();
        let cancel = AtomicBool::new(false);
        for (pos, letter, expected) in [(0, 'R', "Red green"), (4, 'B', "red Blue green")] {
            let mut s = Screen::default();
            s.voice_start();
            s.voice_revision("red blue", 0);
            key(&mut s, K::Home, &tx);
            for _ in 0..pos {
                key(&mut s, K::Right, &tx);
            }
            key(&mut s, K::Delete, &tx);
            key(&mut s, K::Char(letter), &tx);
            s.voice_revision("red", 0);
            s.voice_event(Event::Rewind { keep: 1 }, &tx, &cancel);
            s.voice_revision("red green", 9);
            s.voice_revision("red green", 9);
            assert_eq!(s.input, expected);
            key(&mut s, K::Esc, &tx);
            s.voice_event(
                Event::Final {
                    text: "late".into(),
                    reason: "voice_off".into(),
                },
                &tx,
                &cancel,
            );
            assert_eq!(s.voice.phase, Phase::Ready);
            assert_eq!(s.input, letter.to_string());
            assert!(rx.try_recv().is_err());
        }
    }

    #[test]
    fn spoken_submit_sends_only_the_prefix_once() {
        use super::commands::{Action, scan};

        let mut rows = Vec::new();
        let config: Value = serde_json::from_str(include_str!("../default-config.json")).unwrap();
        let bindings = commands::Bindings::parse(&config["voice"]["commands"]).unwrap();
        assert!(bindings.starts_with("go"));
        for (spoken, draft, phase, submit) in [
            (
                "Fix GO, go! Go. ignore go go go",
                "",
                Phase::Recording,
                false,
            ),
            ("Проверь код. Go go GO!", "note", Phase::Finishing, true),
            ("go go go ignore", "private", Phase::Recording, true),
            ("Keep Go go go", "", Phase::Ready, true),
            ("go go", "", Phase::Recording, false),
            ("cargo go go", "", Phase::Recording, false),
            ("test go go going", "go go go", Phase::Recording, false),
        ] {
            let mut s = Screen::default();
            s.set_input(draft.into());
            s.voice.phase = phase;
            s.voice.settings.submit = submit;
            let (tx, rx) = mpsc::channel();
            let cancel = AtomicBool::new(false);
            // Use the helper's actual scanner. Ordinary Stop restores an incomplete command.
            let revision = scan(&bindings, spoken, 0, false);
            let text = revision.text.as_str();
            let reason = if revision.action == Action::Send {
                "submit"
            } else {
                "stop"
            };
            for _ in 0..2 {
                s.voice_event(
                    Event::Final {
                        text: text.into(),
                        reason: reason.into(),
                    },
                    &tx,
                    &cancel,
                );
            }
            let sent: Vec<_> = rx.try_iter().map(|m| m.text).collect();
            rows.push(vec![u32::from(reason == "submit"), sent.len() as u32]);
            for value in [text, &s.input, &sent.concat()] {
                rows.push(value.chars().map(u32::from).collect());
            }
            assert_eq!(s.voice.phase, Phase::Ready);
            assert_eq!(s.voice.settings.submit, submit);
        }
        assert_eq!(rows[0], [1, 1]);
        assert_eq!(rows[3], "Fix".chars().map(u32::from).collect::<Vec<_>>());
        crate::receipts::observe("voiceSubmit.json", &rows);
    }

    #[test]
    fn spoken_submit_respects_live_edits_and_cancel() {
        let mut s = Screen::default();
        s.voice.settings.submit = false;
        let (tx, rx) = mpsc::channel();
        let cancel = AtomicBool::new(false);
        let command = || {
            serde_json::from_str(r#"{"type":"final","text":"fix parser","reason":"submit"}"#)
                .unwrap()
        };
        s.voice_start();
        s.voice_revision("fix parser", 0);
        key(&mut s, K::Home, &tx);
        key(&mut s, K::Delete, &tx);
        key(&mut s, K::Char('F'), &tx);
        s.voice_event(command(), &tx, &cancel);
        assert_eq!(rx.try_recv().unwrap().text, "Fix parser");
        s.voice_start();
        s.voice_revision("fix parser", 0);
        key(&mut s, K::Esc, &tx);
        s.voice_event(command(), &tx, &cancel);
        assert!(rx.try_recv().is_err());
        assert!(s.input.is_empty());
    }

    #[test]
    fn live_edits_survive_revisions_and_finish() {
        let mut rows = Vec::new();
        for submit in [false, true] {
            let mut s = Screen::default();
            s.voice.settings.submit = submit;
            s.voice.phase = Phase::Ready;
            let (tx, rx) = mpsc::channel();
            let cancel = AtomicBool::new(false);
            for ch in "fix  x".chars() {
                key(&mut s, K::Char(ch), &tx);
            }
            assert_eq!(s.voice.phase, Phase::Recording);
            assert_eq!(s.input, "fixx");
            rows.push(s.input.chars().map(u32::from).collect::<Vec<_>>());
            key(&mut s, K::Backspace, &tx);
            let partial = |text: &str| Event::Partial {
                text: text.into(),
                stable: 0,
            };
            s.voice_event(partial("café"), &tx, &cancel);
            key(&mut s, K::Backspace, &tx);
            key(&mut s, K::Char('é'), &tx);
            s.voice_event(partial("cafe test"), &tx, &cancel);
            assert_eq!(s.input, "fix café test");
            rows.push(s.input.chars().map(u32::from).collect());
            key(&mut s, K::Home, &tx);
            key(&mut s, K::Delete, &tx);
            key(&mut s, K::Char('F'), &tx);
            key(&mut s, K::End, &tx);
            key(&mut s, K::Enter, &tx);
            assert_eq!(s.voice.phase, Phase::Finishing);
            key(&mut s, K::Char(' '), &tx);
            s.paste("متن");
            key(&mut s, K::Enter, &tx);
            assert!(rx.try_recv().is_err());
            s.voice_event(
                Event::Final {
                    text: "cafe tests".into(),
                    reason: "stop".into(),
                },
                &tx,
                &cancel,
            );
            let sent = rx.try_iter().map(|m| m.text).collect::<Vec<_>>();
            assert_eq!(sent.len(), usize::from(submit));
            assert_eq!(sent.first().unwrap_or(&s.input), "Fix café tests متن");
            rows.push(s.input.chars().map(u32::from).collect());
            rows.push(sent.join("\n").chars().map(u32::from).collect());
        }
        crate::receipts::observe("voiceEdits.json", &rows);
    }

    #[test]
    fn cancel_keeps_keyboard_and_paste_edits_only() {
        let (tx, rx) = mpsc::channel();
        let mut s = Screen::default();
        s.set_input("base".into());
        s.voice_start();
        s.voice_revision("你好", 0);
        assert_eq!(s.input, "base你好");
        key(&mut s, K::Left, &tx);
        s.paste("🦀");
        key(&mut s, K::Home, &tx);
        key(&mut s, K::Delete, &tx);
        key(&mut s, K::Char('B'), &tx);
        s.voice_revision("你好世界", 0);
        assert_eq!(s.input, "Base你🦀好世界");
        assert_eq!(s.cursor, 1);
        key(&mut s, K::Esc, &tx);
        assert_eq!(s.input, "Base🦀");
        assert_eq!(s.cursor, 1);
        assert!(rx.try_recv().is_err());
    }

    #[test]
    fn editing_shortcuts_and_prompt_do_not_send_live_text() {
        let (tx, rx) = mpsc::channel();
        let mut s = Screen::default();
        s.voice.phase = Phase::Ready;
        s.voice.settings.trigger = "ctrl+space".into();
        let cancel = AtomicBool::new(false);
        let modified = |s: &mut Screen, code, mods| {
            let k = KeyEvent::new(code, mods);
            if !s.voice_key(k) {
                assert!(s.key(k, &tx, &cancel));
            }
        };
        modified(&mut s, K::Char(' '), M::CONTROL);
        s.voice_revision("one two", 0);
        modified(&mut s, K::Char('w'), M::CONTROL);
        assert_eq!(s.input, "one ");
        modified(&mut s, K::Char('_'), M::CONTROL);
        assert_eq!(s.input, "one two");
        modified(&mut s, K::Enter, M::SHIFT);
        key(&mut s, K::Char('a'), &tx);
        s.voice_revision("one three", 0);
        assert_eq!(s.input, "one three\na");
        modified(&mut s, K::Char('f'), M::CONTROL);
        key(&mut s, K::Char('z'), &tx);
        s.voice_event(
            Event::Final {
                text: "late".into(),
                reason: "stop".into(),
            },
            &tx,
            &cancel,
        );
        assert_eq!(s.input, "z");
        key(&mut s, K::Esc, &tx);
        assert_eq!(s.input, "one three\na");
        assert!(rx.try_recv().is_err());

        s.voice.settings.trigger = "double-space".into();
        s.voice_start();
        key(&mut s, K::Char(' '), &tx);
        s.voice_revision("開始", 0);
        s.voice_revision("開始します", 0);
        key(&mut s, K::Char(' '), &tx);
        settle_pair(&mut s);
        assert_eq!(s.voice.phase, Phase::Finishing);
        assert_eq!(s.input, "one three\na開始します");
    }

    #[test]
    fn triple_space_toggles_mute_without_capture_or_submission() {
        let mut rows = Vec::new();
        for phase in [
            Phase::Ready,
            Phase::Recording,
            Phase::Finishing,
            Phase::Muted,
        ] {
            for triple in [false, true] {
                let mut s = Screen::default();
                let (tx, rx) = mpsc::channel();
                s.set_input("x".into());
                s.voice.phase = phase;
                let observe = |s: &Screen| {
                    [
                        u8::from(s.voice.phase == Phase::Recording),
                        u8::from(s.voice.phase == Phase::Finishing),
                        u8::from(s.voice.phase == Phase::Muted),
                        u8::from(s.voice.pair.is_some()),
                        s.display_draft().0.len() as u8,
                        u8::from(rx.try_recv().is_ok()),
                    ]
                };
                for _ in 0..2 {
                    key(&mut s, K::Char(' '), &tx);
                    rows.push(observe(&s));
                    assert_eq!(s.voice.phase, phase);
                }
                let at = s.voice.pair.unwrap().at;
                assert!(!s.expire_spaces(at + Duration::from_millis(300)));
                if triple {
                    key(&mut s, K::Char(' '), &tx);
                    s.voice_event(
                        Event::Final {
                            text: "late".into(),
                            reason: "submit".into(),
                        },
                        &tx,
                        &AtomicBool::new(false),
                    );
                    assert_eq!(s.input, "x");
                    assert_eq!(s.cursor, 1);
                } else {
                    s.expire_spaces(at + Duration::from_millis(301));
                }
                rows.push(observe(&s));
            }
        }
        crate::receipts::observe("voiceSpaces.json", &rows);
    }

    #[test]
    fn space_gestures_preserve_edits_and_cancel_racing_finals() {
        let (tx, rx) = mpsc::channel();
        for trigger in ["double-space", "ctrl+space"] {
            let mut s = ready_screen();
            let id = s.voice.helper.as_ref().unwrap().child.id();
            s.voice.settings.trigger = trigger.into();
            s.set_input("typed ".into());
            s.voice_start();
            wait_for(&mut s, &tx, |s| s.edits.speech.is_some());
            key(&mut s, K::Char('!'), &tx);
            key(&mut s, K::Char(' '), &tx);
            // A spoken send that races the gesture may not win over mute.
            s.voice.deferred_final = Some(Event::Final {
                text: "late".into(),
                reason: "submit".into(),
            });
            for _ in 0..2 {
                s.poll_voice(&tx, &AtomicBool::new(false));
                key(&mut s, K::Char(' '), &tx);
            }
            assert_eq!(s.voice.phase, Phase::Muted);
            assert_eq!(s.input, "typed привет мир!");
            assert!(s.voice.deferred_final.is_none());
            for _ in 0..3 {
                key(&mut s, K::Char(' '), &tx);
            }
            assert_eq!(s.voice.phase, Phase::Ready);
            assert_eq!(s.input, "typed привет мир!");
            assert_eq!(s.voice.helper.as_ref().unwrap().child.id(), id);
            assert!(rx.try_recv().is_err());
        }
    }

    #[test]
    fn pending_double_space_does_not_cross_cancel_paste_or_draft_change() {
        let (tx, _rx) = mpsc::channel();
        let mut s = Screen::default();
        s.voice.phase = Phase::Ready;
        for end in [0, 1, 2] {
            s.set_input("original".into());
            key(&mut s, K::Char(' '), &tx);
            key(&mut s, K::Char(' '), &tx);
            match end {
                0 => key(&mut s, K::Esc, &tx),
                1 => s.paste("   "),
                _ => s.set_input("new".into()),
            }
            assert!(!s.expire_spaces(Instant::now() + Duration::from_secs(2)));
            assert_eq!(s.voice.phase, Phase::Ready);
            assert_eq!(s.input, ["original", "original   ", "new"][end]);
        }
        s.voice.phase = Phase::Off;
        for _ in 0..3 {
            key(&mut s, K::Char(' '), &tx);
        }
        assert_eq!(s.input, "new   ");
        assert_eq!(s.voice.phase, Phase::Off);
    }

    #[test]
    fn gesture_spaces_never_enter_the_draft_history() {
        let (tx, _rx) = mpsc::channel();
        let mut rows = Vec::new();
        for taps in [2, 3] {
            let mut s = Screen::default();
            s.set_input("лево  право".into());
            s.cursor = "лево ".len();
            s.voice_start();
            key(&mut s, K::Char(' '), &tx);
            s.voice_revision("текст", 0);
            for _ in 1..taps {
                key(&mut s, K::Char(' '), &tx);
            }
            if taps == 2 {
                settle_pair(&mut s);
            }
            assert_eq!(s.input, "лево текст право");
            assert_eq!(s.cursor, "лево текст".len());
            rows.push(s.input.chars().map(u32::from).collect::<Vec<_>>());
            s.undo(false);
            assert_eq!(
                s.input, "лево  право",
                "Undo restored a gesture space after {taps} taps"
            );
            assert_eq!(s.cursor, "лево ".len());
            rows.push(s.input.chars().map(u32::from).collect());
        }
        crate::receipts::observe("voiceSpaceDraft.json", &rows);
    }

    #[test]
    fn space_gestures_do_not_lock_a_live_word() {
        let (tx, _rx) = mpsc::channel();
        let mut s = Screen::default();
        s.voice_start();
        s.voice_revision("hello", 0);
        s.cursor = 2;
        key(&mut s, K::Char(' '), &tx);
        key(&mut s, K::Char(' '), &tx);
        settle_pair(&mut s);
        s.voice_revision("help", 0);
        assert_eq!(s.input, "help");
        assert_eq!(s.cursor, 2);
    }

    #[test]
    fn slow_spaces_type_normally() {
        let mut s = ready_screen();
        let (tx, _rx) = mpsc::channel();
        key(&mut s, K::Char('a'), &tx);
        key(&mut s, K::Char(' '), &tx);
        std::thread::sleep(Duration::from_millis(350));
        key(&mut s, K::Char(' '), &tx);
        assert_eq!(s.display_draft().0, "a  ");
        s.expire_spaces(Instant::now() + Duration::from_secs(2));
        assert_eq!(s.input, "a  ");
        assert_eq!(s.voice.phase, Phase::Ready);
        // A space typed after moving the cursor does not pair with an
        // earlier one either.
        key(&mut s, K::Left, &tx);
        key(&mut s, K::Char(' '), &tx);
        assert_eq!(s.voice.phase, Phase::Ready);
    }

    #[test]
    fn escape_cancels_and_keeps_the_draft() {
        let mut s = ready_screen();
        let (tx, rx) = mpsc::channel();
        key(&mut s, K::Char('q'), &tx);
        key(&mut s, K::Char(' '), &tx);
        key(&mut s, K::Char(' '), &tx);
        wait_for(&mut s, &tx, |s| s.edits.speech.is_some());
        key(&mut s, K::Esc, &tx);
        assert_eq!(s.voice.phase, Phase::Ready);
        assert_eq!(s.input, "q");
        assert!(s.edits.speech.is_none());
        assert!(rx.try_recv().is_err());
    }

    #[test]
    fn insert_only_mode_keeps_text_in_the_draft() {
        let mut s = ready_screen();
        s.voice.settings.submit = false;
        let (tx, rx) = mpsc::channel();
        key(&mut s, K::Char(' '), &tx);
        key(&mut s, K::Char(' '), &tx);
        key(&mut s, K::Enter, &tx);
        wait_for(&mut s, &tx, |s| s.voice.phase == Phase::Ready);
        assert_eq!(s.input, "привет мир");
        assert!(rx.try_recv().is_err());
    }

    #[test]
    fn recording_footer_shows_meter_and_partial_text() {
        let mut s = ready_screen();
        let (tx, _rx) = mpsc::channel();
        key(&mut s, K::Char(' '), &tx);
        key(&mut s, K::Char(' '), &tx);
        wait_for(&mut s, &tx, |s| s.edits.speech.is_some());
        let mut terminal = ratatui::Terminal::new(ratatui::backend::TestBackend::new(80, 12))
            .expect("test terminal");
        terminal
            .draw(|f| s.render(f, Instant::now()))
            .expect("draws");
        let screen: Vec<String> = terminal
            .backend()
            .buffer()
            .content
            .chunks(80)
            .map(|row| row.iter().map(|c| c.symbol()).collect::<String>())
            .collect();
        assert!(
            screen.iter().any(|r| r.contains("› привет мир")),
            "{screen:#?}"
        );
        assert!(
            screen
                .iter()
                .any(|r| r.contains("REC") && r.contains("esc cancels"))
        );
    }

    #[test]
    fn final_after_cancel_is_ignored() {
        let mut s = ready_screen();
        let (tx, rx) = mpsc::channel();
        key(&mut s, K::Char('q'), &tx);
        let cancel = AtomicBool::new(false);
        s.voice_event(
            Event::Final {
                text: "late".into(),
                reason: "stop".into(),
            },
            &tx,
            &cancel,
        );
        assert_eq!(s.input, "q");
        assert!(rx.try_recv().is_err());
    }

    #[test]
    fn command_config_is_seeded_only_on_creation() {
        let dir = tempfile::tempdir().unwrap();
        let store = crate::auth::Store(dir.path().into());
        let path = dir.path().join("config.json");
        let starter = json!({"voice":{"commands":{"go go go":"submit_voice_input"}}});
        assert_eq!(crate::config::settings(&store).unwrap(), json!({}));
        assert_eq!(crate::config::settings_for_update(&store).unwrap(), starter);
        assert!(
            !path.exists(),
            "reading or abandoning a write must not create a file"
        );
        let mut rows = Vec::new();
        for existing in [
            None,
            Some(json!({})),
            Some(json!({"voice":{"enabled":true}})),
            Some(json!({"voice":{"commands":{},"stop_words":["go go go"]}})),
            Some(json!({"voice":{"commands":{"go go go":"stop_voice_input"}}})),
            Some(json!({"voice":{"commands":{"go go go":"cancel_voice_input"}}})),
            Some(json!({"voice":{"commands":{"отправляй":"submit_voice_input"}}})),
        ] {
            if let Some(config) = &existing {
                std::fs::write(&path, config.to_string()).unwrap();
            }
            crate::config::initialize_settings(&store).unwrap();
            if let Some(config) = existing {
                assert_eq!(std::fs::read_to_string(&path).unwrap(), config.to_string());
            } else {
                assert_eq!(crate::config::settings(&store).unwrap(), starter);
            }
            // The same locked read/modify/write used by unrelated preferences.
            {
                let _lock = store.lock("config.lock").unwrap();
                let mut saved = crate::config::settings_for_update(&store).unwrap();
                saved["theme"] = json!("light");
                store
                    .write("config.json", saved.to_string().as_bytes())
                    .unwrap();
            }
            let settings = Settings::from_config(&crate::config::settings(&store).unwrap());
            let wire = settings.command_config();
            let bindings = match wire.get("commands") {
                Some(map) => commands::Bindings::parse(map).unwrap(),
                None => {
                    assert_eq!(wire, json!({"stop_words":[]}));
                    commands::Bindings::default()
                }
            };
            for phrase in ["go go go", "отправляй"] {
                let mut s = Screen::default();
                let (tx, rx) = mpsc::channel();
                let cancel = AtomicBool::new(false);
                s.set_input("typed".into());
                s.voice_start();
                s.voice_revision("red", 3);
                let r = commands::scan(&bindings, &format!("red {phrase}"), 0, false);
                let reason = match r.action {
                    commands::Action::Continue => None,
                    commands::Action::Send => Some("submit"),
                    commands::Action::Review => Some("review"),
                    commands::Action::Cancel => Some("cancel"),
                    commands::Action::Off => Some("voice_off"),
                };
                if let Some(reason) = reason {
                    s.voice_event(
                        Event::Final {
                            text: r.text,
                            reason: reason.into(),
                        },
                        &tx,
                        &cancel,
                    );
                } else {
                    s.voice_revision(&r.text, r.visible);
                }
                let sent: Vec<_> = rx.try_iter().map(|m| m.text).collect();
                rows.push(vec![
                    u32::from(s.voice.phase == Phase::Recording),
                    sent.len() as u32,
                ]);
                rows.push(s.input.chars().map(u32::from).collect());
                rows.push(sent.concat().chars().map(u32::from).collect());
            }
        }
        std::fs::write(&path, b"{").unwrap();
        assert!(crate::config::settings_for_update(&store).is_err());
        assert_eq!(std::fs::read(&path).unwrap(), b"{");
        crate::receipts::observe("voiceBindings.json", &rows);
    }

    #[test]
    fn spoken_cancel_keeps_manual_edits_and_ignores_late_finals() {
        let mut s = Screen::default();
        let (tx, rx) = mpsc::channel();
        let cancel = AtomicBool::new(false);
        s.set_input("typed".into());
        s.voice_start();
        s.voice_revision("red blue", 0);
        key(&mut s, K::Char('!'), &tx);
        s.voice_revision("red blue green", 0);
        for reason in ["cancel", "submit"] {
            s.voice_event(
                Event::Final {
                    text: "ignored".into(),
                    reason: reason.into(),
                },
                &tx,
                &cancel,
            );
        }
        assert_eq!(s.input, "typed!");
        assert_eq!(s.voice.phase, Phase::Ready);
        assert!(rx.try_recv().is_err());
    }

    #[test]
    fn settings_defaults_and_overrides() {
        let d = Settings::from_config(&json!({}));
        assert_eq!(d, Settings::default());
        assert_eq!(d.trigger, "double-space");
        assert_eq!(
            Settings::from_config(&json!({"voice":{"trigger":"double-space"}})).trigger,
            "double-space"
        );
        let s = Settings::from_config(&json!({"voice": {
            "enabled": true, "submit": false, "trigger": "ctrl+space",
            "double_tap_ms": 5, "stop_words": ["over"], "model_url": "https://example.test/m.bin",
            "language": "ru", "emoji_cursor": false
        }}));
        assert!(s.enabled && !s.submit && !s.emoji_cursor);
        assert_eq!(s.trigger, "ctrl+space");
        assert_eq!(s.double_tap_ms, 100, "clamped to a usable window");
        assert_eq!(s.command_config(), json!({"stop_words":["over"]}));
        assert_eq!(s.model_urls, ["https://example.test/m.bin"]);
        assert_eq!(s.language, "ru");
        let bad = Settings::from_config(&json!({"voice": {"trigger": "cmd+cmd"}}));
        assert_eq!(bad.trigger, "double-space");
    }

    #[test]
    fn model_path_defaults_to_coder_home() {
        let s = Settings::default();
        assert_eq!(
            s.model(Path::new("/h")),
            Path::new("/h/models/ggml-large-v3-turbo-q5_0.bin")
        );
    }

    #[test]
    fn levels_map_to_bars() {
        assert_eq!(bar(loudness(0.)), '▁');
        assert_eq!(bar(loudness(1.)), '█');
        assert!(loudness(0.01) > loudness(0.001));
    }

    #[test]
    fn helper_events_parse() {
        let e: Event = serde_json::from_str(r#"{"type":"ready","model":"x"}"#).expect("ready");
        assert_eq!(e, Event::Ready {});
        let e: Event =
            serde_json::from_str(r#"{"type":"final","text":"hi","reason":"stop"}"#).expect("final");
        assert_eq!(
            e,
            Event::Final {
                text: "hi".into(),
                reason: "stop".into()
            }
        );
    }
}
