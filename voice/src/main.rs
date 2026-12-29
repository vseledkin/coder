//! `coder-voice`: the local speech-to-text helper behind Coder's `/voice`.
//!
//! Coder starts it as a child process so that audio libraries, ggml and the
//! model's memory stay out of the main binary and a crash in the native
//! code cannot end the session. See `doc-for-agent/voice.md`.
//!
//! ```text
//! coder-voice serve --model PATH [--sha1 HEX] [--commands-stdin] [options]   JSON lines on stdin/stdout
//! coder-voice transcribe --model PATH [--language ru] FILE.wav
//! coder-voice download-isolator --dest PATH
//! coder-voice download --dest PATH --sha1 HEX URL...
//! ```

// Rust guideline compliant 2026-08-12

mod audio;
mod commands;
mod daemon;
mod dictation;
mod download;
mod engine;
mod isolation;
mod link;
mod protocol;
mod service;
mod spacing;
mod text;

use anyhow::{Context, Result, bail};
use dictation::{Dictation, Engine, FRAME, Settings};
use protocol::{Command, Event, Reason};
use std::io::{BufRead, Write};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, Sender};
use std::sync::{Arc, Mutex};
use std::time::Duration;

/// Parsed command line options shared by the subcommands.
#[derive(Default)]
struct Options {
    model: Option<String>,
    language: Option<String>,
    threads: usize,
    cpu: bool,
    input_wav: Option<String>,
    isolate: Option<std::path::PathBuf>,
    dest: Option<String>,
    sha1: Option<String>,
    free: Vec<String>,
    commands_stdin: bool,
    settings: Settings,
}

impl Options {
    fn isolator(&self) -> Result<std::path::PathBuf> {
        let model = self.model.as_deref().context("--model is required")?;
        Ok(self
            .isolate
            .clone()
            .unwrap_or_else(|| std::path::Path::new(model).with_file_name(isolation::FILE)))
    }
}

fn parse(args: &[String]) -> Result<Options> {
    let mut o = Options {
        threads: std::thread::available_parallelism().map_or(4, |n| n.get().min(8)),
        ..Options::default()
    };
    let mut it = args.iter();
    while let Some(arg) = it.next() {
        let mut value = || {
            it.next()
                .cloned()
                .with_context(|| format!("{arg} needs a value"))
        };
        let ms = |v: String| -> Result<u64> {
            v.parse()
                .with_context(|| format!("{arg} takes milliseconds"))
        };
        match arg.as_str() {
            "--model" => o.model = Some(value()?),
            "--language" => {
                let v = value()?;
                o.language = (v != "auto").then_some(v);
            }
            "--threads" => o.threads = value()?.parse().context("--threads takes a number")?,
            "--cpu" => o.cpu = true,
            "--isolate" => o.isolate = Some(value()?.into()),
            "--input-wav" => o.input_wav = Some(value()?),
            "--dest" => o.dest = Some(value()?),
            "--sha1" => o.sha1 = Some(value()?),
            "--partial-ms" => o.settings.partial_every_ms = ms(value()?)?,
            "--pause-ms" => o.settings.pause_ms = ms(value()?)?,
            "--silence-stop-ms" => o.settings.silence_stop_ms = ms(value()?)?,
            "--no-speech-ms" => o.settings.no_speech_stop_ms = ms(value()?)?,
            "--max-ms" => o.settings.max_ms = ms(value()?)?,
            "--commands-stdin" => o.commands_stdin = true,
            "--stop-word" => o.settings.stop_words.push(value()?),
            flag if flag.starts_with("--") => bail!("Unknown option {flag}"),
            _ => o.free.push(arg.clone()),
        }
    }
    Ok(o)
}

/// Serialized writer for protocol events.
#[derive(Clone)]
enum Out {
    Stdio(Arc<Mutex<std::io::Stdout>>),
    Shared(Sender<Control>),
}

impl Out {
    fn new() -> Self {
        Self::Stdio(Arc::new(Mutex::new(std::io::stdout())))
    }

    fn emit(&self, event: &Event) {
        let stdout = match self {
            Self::Shared(tx) => {
                let _ = tx.send(Control::Output(event.clone()));
                return;
            }
            Self::Stdio(stdout) => stdout,
        };
        if let Ok(line) = serde_json::to_string(event) {
            let mut out = stdout
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            // Coder going away ends the helper through stdin, not here.
            let _ = writeln!(out, "{line}");
            let _ = out.flush();
        }
    }
}

fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let result = match args.first().map(String::as_str) {
        Some("daemon") if args.len() == 2 => daemon::run(std::path::Path::new(&args[1])),
        Some("serve") => parse(&args[1..]).and_then(serve),
        Some("transcribe") => parse(&args[1..]).and_then(transcribe),
        Some("download-isolator") => parse(&args[1..]).and_then(|mut o| {
            o.free = vec![isolation::URL.to_owned()];
            download(&o, isolation::SHA256)
        }),
        Some("download") => parse(&args[1..])
            .and_then(|o| download(&o, o.sha1.as_deref().context("--sha1 is required")?)),
        Some("--version") => {
            println!("coder-voice {}", env!("CARGO_PKG_VERSION"));
            Ok(())
        }
        _ => {
            eprintln!(
                "Usage: coder-voice serve|transcribe|download|download-isolator ... (see doc-for-agent/voice.md)"
            );
            return std::process::ExitCode::from(2);
        }
    };
    match result {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("coder-voice: {error:#}");
            std::process::ExitCode::FAILURE
        }
    }
}

fn load(o: &Options) -> Result<engine::Whisper> {
    let model = o.model.as_deref().context("--model is required")?;
    engine::Whisper::load(model, o.language.clone(), o.threads, !o.cpu)
}

fn transcribe(o: Options) -> Result<()> {
    let path = o.free.first().context("Give a WAV file to transcribe")?;
    let mut whisper = load(&o)?;
    let wav = audio::read_wav(path)?;
    let isolator = o.isolator()?;
    let mut frontend =
        isolation::Frontend::open(&isolator, o.cpu)?.context("Invalid Inworld model checksum")?;
    let mut pcm = Vec::new();
    let block = (wav.rate as usize / 5).max(1) * usize::from(wav.channels.max(1));
    for samples in wav.samples.chunks(block) {
        pcm.extend(frontend.push(&audio::Chunk {
            samples: samples.to_vec(),
            rate: wav.rate,
            channels: wav.channels,
        })?);
    }
    pcm.extend(frontend.end(true)?);
    let started = std::time::Instant::now();
    // Use the live speech threshold before decoding a file, too. Whisper
    // can produce high-confidence words in any language on pure silence.
    let text = if contains_speech(&pcm, o.settings.min_speech_ms) {
        whisper.transcribe(&pcm, "", false)?
    } else {
        String::new()
    };
    eprintln!(
        "coder-voice: {:.1} s of audio in {:.2} s",
        pcm.len() as f64 / dictation::RATE as f64,
        started.elapsed().as_secs_f64()
    );
    println!("{}", text::clean(&text));
    Ok(())
}

fn contains_speech(pcm: &[f32], minimum_ms: u64) -> bool {
    let mut detector = earshot::Detector::default();
    let mut voiced = 0;
    for frame in pcm.as_chunks::<FRAME>().0 {
        if detector.predict(&frame[..]).is_voice() {
            voiced += FRAME;
            if voiced >= dictation::samples(minimum_ms) {
                return true;
            }
        }
    }
    false
}

fn download(o: &Options, expected: &str) -> Result<()> {
    let dest = o.dest.as_deref().context("--dest is required")?;

    if o.free.is_empty() {
        bail!("Give at least one URL");
    }
    let out = Out::new();
    let dest = std::path::Path::new(dest);
    match download::fetch(&o.free, dest, expected, &|e| out.emit(&e)) {
        Ok(()) => {
            out.emit(&Event::Downloaded {
                path: dest.display().to_string(),
            });
            Ok(())
        }
        Err(error) => {
            out.emit(&Event::Error {
                message: format!("{error:#}"),
                fatal: true,
            });
            Err(error)
        }
    }
}

/// Messages for the ingest thread, in capture order.
enum Ingest {
    Audio(audio::Chunk),
    Reset,
    Start(String),
    Stop,
    Cancel,
}

/// Messages for the dictation thread, in capture order.
enum Work {
    Frame(Vec<f32>, bool),
    Start(String),
    Stop,
    Cancel,
}

/// Messages for the main thread.
enum Control {
    Output(Event),
    Command(Command),
    /// The dictation ended by itself (stop word, silence, limit).
    Finished,
    /// stdin closed: Coder exited.
    Closed,
}

/// Verify managed models before passing the file to the native decoder.
/// A checksum mismatch is repairable; an I/O or decoder error is not proof of damage.
fn serve_model(o: &Options) -> Result<Option<engine::Whisper>> {
    let path = o.model.as_deref().context("--model is required")?;
    if let Some(expected) = &o.sha1
        && !download::digest(std::path::Path::new(path))?.eq_ignore_ascii_case(expected)
    {
        return Ok(None);
    }
    load(o).map(Some)
}

/// Read only voice bindings over the existing private pipe, before loading models.
fn read_commands(input: &mut impl BufRead, settings: &mut Settings) -> Result<()> {
    let mut line = String::new();
    input.read_line(&mut line)?;
    let config: serde_json::Value =
        serde_json::from_str(&line).context("Invalid voice configuration")?;
    if let Some(value) = config.get("commands") {
        settings.commands = Arc::new(commands::Bindings::parse(value)?);
        settings.stop_words.clear();
    } else if let Some(words) = config.get("stop_words") {
        settings.stop_words =
            serde_json::from_value(words.clone()).context("Invalid voice.stop_words")?;
    } else {
        bail!("Missing voice command configuration");
    }
    Ok(())
}

fn serve(mut o: Options) -> Result<()> {
    let out = Out::new();
    if o.commands_stdin
        && let Err(error) = read_commands(&mut std::io::stdin().lock(), &mut o.settings)
    {
        out.emit(&Event::Error {
            message: format!("Check voice.commands in config.json: {error}"),
            fatal: true,
        });
        return Err(error);
    }
    let mut whisper = match serve_model(&o) {
        Ok(Some(w)) => w,
        Ok(None) => {
            out.emit(&Event::ModelDamaged);
            bail!("The installed speech model failed its checksum");
        }
        Err(error) => {
            out.emit(&Event::Error {
                message: format!("{error:#}"),
                fatal: true,
            });
            return Err(error);
        }
    };
    let (control_tx, control) = mpsc::channel::<Control>();
    let (ingest_tx, ingest_rx) = mpsc::channel::<Ingest>();
    let (work_tx, work_rx) = mpsc::channel::<Work>();
    let isolator = o.isolator()?;
    let mut frontend = match isolation::Frontend::open(&isolator, o.cpu) {
        Ok(Some(input)) => input,
        Ok(None) => {
            out.emit(&Event::IsolationDamaged);
            bail!("The Inworld model failed its checksum");
        }
        Err(error) => {
            out.emit(&Event::Error {
                message: format!("Cannot load Inworld: {error:#}"),
                fatal: true,
            });
            return Err(error);
        }
    };
    // Convert, measure and detect voice in real time, so the level meter
    // keeps moving while the recognizer is busy.
    let levels = out.clone();
    let close = control_tx.clone();
    let ingest_thread = std::thread::Builder::new()
        .name("ingest".into())
        .spawn(move || {
            if let Err(error) = ingest(ingest_rx, work_tx, &levels, &mut frontend) {
                levels.emit(&Event::Error {
                    message: format!("Voice isolation stopped: {error:#}"),
                    fatal: true,
                });
                let _ = close.send(Control::Closed);
            }
        })?;
    // Recognize on its own thread.
    let events = out.clone();
    let finished = control_tx.clone();
    let settings = o.settings.clone();
    let dictation_thread = std::thread::Builder::new()
        .name("dictation".into())
        .spawn(move || work(work_rx, &mut whisper, settings, events, finished))?;
    // Read commands.
    let commands = control_tx;
    std::thread::Builder::new()
        .name("stdin".into())
        .spawn(move || {
            for line in std::io::stdin().lock().lines() {
                let Ok(line) = line else { break };
                if line.trim().is_empty() {
                    continue;
                }
                match serde_json::from_str::<Command>(&line) {
                    Ok(c) => {
                        if commands.send(Control::Command(c)).is_err() {
                            return;
                        }
                    }
                    Err(e) => eprintln!("coder-voice: ignored command {line:?}: {e}"),
                }
            }
            let _ = commands.send(Control::Closed);
        })?;

    out.emit(&Event::Ready {
        model: o.model.clone().unwrap_or_default(),
    });
    let mut input: Option<audio::Input> = None;
    for message in control {
        match message {
            Control::Command(Command::Start { prompt }) => {
                drop(input.take());
                let _ = ingest_tx.send(Ingest::Start(prompt));
                let opened = match &o.input_wav {
                    Some(path) => audio::file(path, ingest_tx.clone()),
                    None => audio::microphone(ingest_tx.clone()),
                };
                match opened {
                    Ok(i) => {
                        input = Some(i);
                        out.emit(&Event::Recording);
                    }
                    Err(error) => {
                        let _ = ingest_tx.send(Ingest::Reset);
                        out.emit(&Event::Error {
                            message: format!("{error:#}"),
                            fatal: false,
                        });
                    }
                }
            }
            Control::Command(Command::Stop) => {
                // Close the device first: every captured chunk is then
                // already queued ahead of the stop.
                drop(input.take());
                let _ = ingest_tx.send(Ingest::Stop);
            }
            Control::Command(Command::Cancel) => {
                drop(input.take());
                let _ = ingest_tx.send(Ingest::Cancel);
            }
            Control::Output(event) => out.emit(&event),
            Control::Finished => {
                drop(input.take());
                let _ = ingest_tx.send(Ingest::Reset);
            }
            Control::Command(Command::Quit) | Control::Closed => break,
        }
    }
    // GGML tears down its shared Metal device at process exit. Close input
    // and join both owners before returning so no GPU allocations survive.
    drop(input);
    drop(ingest_tx);
    let ingested = ingest_thread.join();
    let decoded = dictation_thread.join();
    ingested.map_err(|_| anyhow::anyhow!("Voice input thread failed"))?;
    decoded.map_err(|_| anyhow::anyhow!("Dictation thread failed"))?;
    Ok(())
}

/// Eight equal windows per second of isolated audio. A 125 ms boundary can
/// fall inside a 16 ms detector frame, so keep the remainder for the next one.
#[derive(Default)]
struct Meter {
    energy: f32,
    samples: usize,
    voiced: bool,
}

impl Meter {
    fn push(&mut self, frame: &[f32; FRAME], voiced: bool) -> Option<Event> {
        const WINDOW: usize = dictation::RATE / 8;
        const { assert!(FRAME <= WINDOW) };
        let (head, tail) = frame.split_at((WINDOW - self.samples).min(FRAME));
        self.accumulate(head, voiced);
        if self.samples < WINDOW {
            return None;
        }
        let level = Event::Level {
            rms: (self.energy / WINDOW as f32).sqrt(),
            voice: self.voiced,
        };
        *self = Self::default();
        if !tail.is_empty() {
            self.accumulate(tail, voiced);
        }
        Some(level)
    }

    fn accumulate(&mut self, samples: &[f32], voiced: bool) {
        self.energy += samples.iter().map(|s| s * s).sum::<f32>();
        self.samples += samples.len();
        self.voiced |= voiced;
    }
}

fn ingest(
    rx: Receiver<Ingest>,
    tx: Sender<Work>,
    out: &Out,
    frontend: &mut isolation::Frontend,
) -> Result<()> {
    let mut detector = earshot::Detector::default();
    let mut pending = Vec::new();
    let mut meter = Meter::default();
    let mut active = false;
    for message in rx {
        let stopping = matches!(message, Ingest::Stop);
        match message {
            Ingest::Start(prompt) => {
                if active {
                    frontend.end(false)?;
                }
                active = true;
                detector.reset();
                pending.clear();
                meter = Meter::default();
                if tx.send(Work::Start(prompt)).is_err() {
                    break;
                }
                continue;
            }
            Ingest::Cancel | Ingest::Reset => {
                frontend.end(false)?;
                active = false;
                if matches!(message, Ingest::Cancel) && tx.send(Work::Cancel).is_err() {
                    break;
                }
                continue;
            }
            _ if !active => continue,
            Ingest::Audio(chunk) => pending.extend(frontend.push(&chunk)?),
            Ingest::Stop => {
                pending.extend(frontend.end(true)?);
                // Earshot needs complete frames. Retain the last partial frame.
                pending.resize(pending.len().next_multiple_of(FRAME), 0.);
            }
        }
        let complete = pending.len() / FRAME * FRAME;
        for frame in pending.as_chunks::<FRAME>().0 {
            let voice = detector.predict(&frame[..]).is_voice();
            if let Some(level) = meter.push(frame, voice) {
                out.emit(&level);
            }
            if tx.send(Work::Frame(frame.to_vec(), voice)).is_err() {
                return Ok(());
            }
        }
        pending.drain(..complete);
        if stopping {
            active = false;
            if tx.send(Work::Stop).is_err() {
                break;
            }
        }
    }
    Ok(())
}

fn work(
    rx: Receiver<Work>,
    engine: &mut dyn Engine,
    settings: Settings,
    out: Out,
    control: Sender<Control>,
) {
    let mut current: Option<Dictation> = None;
    loop {
        let mut next = match rx.recv_timeout(Duration::from_millis(100)) {
            Ok(m) => Some(m),
            Err(RecvTimeoutError::Timeout) => None,
            Err(RecvTimeoutError::Disconnected) => return,
        };
        // Drain everything already queued before deciding on a partial, so a
        // slow recognizer never falls further behind the microphone.
        while let Some(message) = next.take() {
            match message {
                Work::Start(prompt) => current = Some(Dictation::new(settings.clone(), prompt)),
                Work::Frame(frame, voice) => {
                    if let Some(d) = &mut current {
                        d.push(&frame, voice);
                    }
                }
                Work::Stop => {
                    if let Some(mut d) = current.take()
                        && !d.finished()
                    {
                        let mut edits = vec![];
                        let done = d.finish(engine, Reason::Stop, &mut edits);
                        for event in edits {
                            out.emit(&event);
                        }
                        out.emit(&done);
                    }
                }
                Work::Cancel => {
                    current = None;
                    out.emit(&Event::Cancelled);
                }
            }
            next = rx.try_recv().ok();
            if matches!(next, Some(Work::Frame(..))) {
                continue;
            }
            if let Some(d) = &mut current {
                for event in d.step(engine, next.is_none()) {
                    let last = matches!(event, Event::Final { .. });
                    out.emit(&event);
                    if last {
                        let _ = control.send(Control::Finished);
                    }
                }
                if d.finished() {
                    current = None;
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Event, FRAME, Meter, dictation::RATE};

    #[test]
    fn meter_reports_eight_levels_per_second_without_drift() {
        let mut meter = Meter::default();
        let mut reports = 0;
        for i in 1..=RATE * 10 / FRAME {
            if let Some(level) = meter.push(&[0.5; FRAME], false) {
                assert_eq!(
                    level,
                    Event::Level {
                        rms: 0.5,
                        voice: false
                    }
                );
                reports += 1;
            }
            assert_eq!(reports, i * FRAME * 8 / RATE);
        }
        assert_eq!(reports, 80);
    }

    #[test]
    fn meter_splits_energy_and_voice_across_windows() {
        let mut meter = Meter::default();
        let levels: Vec<_> = (0..24)
            .filter_map(|i| {
                let active = i == 7;
                meter.push(&[if active { 1. } else { 0. }; FRAME], active)
            })
            .collect();
        // Frame 7 covers samples 1792..2048 and straddles sample 2000.
        assert_eq!(
            levels,
            [
                Event::Level {
                    rms: (208f32 / 2000.).sqrt(),
                    voice: true
                },
                Event::Level {
                    rms: (48f32 / 2000.).sqrt(),
                    voice: true
                },
                Event::Level {
                    rms: 0.,
                    voice: false
                },
            ]
        );
    }

    #[test]
    fn command_prelude_is_consumed_once_and_replaces_legacy_stops() {
        let mut settings = super::Settings::default();
        let mut input =
            &b"{\"stop_words\":[\"old\"]}\n{\"commands\":{}}\n{\"type\":\"start\"}\n"[..];
        super::read_commands(&mut input, &mut settings).unwrap();
        assert_eq!(settings.stop_words, ["old"]);
        super::read_commands(&mut input, &mut settings).unwrap();
        assert!(settings.stop_words.is_empty());
        assert_eq!(input, b"{\"type\":\"start\"}\n");
        for bad in [
            "",
            "{}",
            r#"{"commands":null}"#,
            r#"{"commands":{"oops":"delete_0_words"}}"#,
        ] {
            assert!(super::read_commands(&mut bad.as_bytes(), &mut settings).is_err());
        }
    }

    #[test]
    fn silent_file_never_reaches_whisper() {
        assert!(!super::contains_speech(
            &vec![0.; super::dictation::RATE * 5],
            super::dictation::Settings::default().min_speech_ms
        ));
    }
}
