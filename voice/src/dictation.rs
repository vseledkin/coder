//! Pseudo-streaming dictation on top of a batch recognizer.
//!
//! Whisper decodes whole windows, not a stream. A dictation therefore keeps
//! the recording and splits it into phrases at pauses that the voice
//! activity detector reports:
//!
//! * While a phrase is open, the open phrase is decoded again every
//!   `partial_every_ms`, and the result is shown as provisional text.
//! * When the speaker pauses for `pause_ms`, the phrase is decoded one last
//!   time. Store the recognized words so later commands can edit them.
//! * Configured deletions keep recording; other voice actions end it.
//! * Otherwise dictation ends when Coder sends `stop`, when the committed text ends
//!   with a stop word, after `silence_stop_ms` of silence following speech,
//!   after `no_speech_stop_ms` without any speech, or at `max_ms`.
//!
//! Time is counted in samples, so the logic is deterministic and testable
//! with a fake engine and a scripted voice activity sequence.

// Rust guideline compliant 2026-08-12

use crate::commands::{self, Action, Bindings};
use crate::protocol::{Event, Reason};
use crate::text;
use std::sync::Arc;

/// Whisper's sample rate.
pub const RATE: usize = 16_000;
/// Voice activity frame length (16 ms at 16 kHz), as earshot requires.
pub const FRAME: usize = 256;

/// A speech recognizer that decodes a complete 16 kHz mono buffer.
pub trait Engine {
    /// Decode `audio`. `prompt` is context text that biases spelling.
    /// `quick` asks for a provisional result: no temperature fallback.
    fn transcribe(&mut self, audio: &[f32], prompt: &str, quick: bool) -> anyhow::Result<String>;
}

/// Timing and stop rules for one dictation.
#[derive(Debug, Clone)]
pub struct Settings {
    /// Re-decode the open phrase this often. Zero disables partial results.
    pub partial_every_ms: u64,
    /// Close a phrase after this much silence.
    pub pause_ms: u64,
    /// End the dictation after this much silence following speech. Zero
    /// disables the timeout.
    pub silence_stop_ms: u64,
    /// End the dictation if nothing was said for this long.
    pub no_speech_stop_ms: u64,
    /// Hard limit on the recording length.
    pub max_ms: u64,
    /// Words that end the dictation when they close a phrase. They are
    /// removed from the text.
    pub stop_words: Vec<String>,
    /// Compiled once per helper, never inferred from a default phrase.
    pub commands: Arc<Bindings>,
    /// A phrase with less detected speech than this is treated as noise.
    pub min_speech_ms: u64,
    /// Audio kept before the first voiced frame of a phrase.
    pub preroll_ms: u64,
}

impl Default for Settings {
    fn default() -> Self {
        Self {
            partial_every_ms: 2_000,
            pause_ms: 700,
            silence_stop_ms: 0,
            no_speech_stop_ms: 60_000,
            max_ms: 600_000,
            stop_words: vec![],
            commands: Arc::default(),
            min_speech_ms: 160,
            preroll_ms: 300,
        }
    }
}

pub(crate) fn samples(ms: u64) -> usize {
    usize::try_from(ms).unwrap_or(usize::MAX / RATE) * RATE / 1000
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Decode {
    Preview,
    Pause,
    Stop(Reason),
}

/// One recording, from `start` to its final event.
pub struct Dictation {
    settings: Settings,
    prompt: String,
    audio: Vec<f32>,
    /// Start of the open phrase in `audio`.
    phrase_start: usize,
    /// Voiced samples in the open phrase.
    phrase_speech: usize,
    /// End of the last voiced frame.
    voice_end: usize,
    /// Consecutive unvoiced samples.
    silence: usize,
    heard_speech: bool,
    last_partial: usize,
    shown: String,
    /// Unedited recognized phrases, including command words.
    committed: String,
    /// Confirmed display prefix after reducing spoken edits.
    confirmed: String,
    finished: bool,
}

impl Dictation {
    /// Begin an empty dictation.
    pub fn new(settings: Settings, prompt: String) -> Self {
        Self {
            settings,
            prompt,
            audio: Vec::with_capacity(RATE * 30),
            phrase_start: 0,
            phrase_speech: 0,
            voice_end: 0,
            silence: 0,
            heard_speech: false,
            last_partial: 0,
            shown: String::new(),
            committed: String::new(),
            confirmed: String::new(),
            finished: false,
        }
    }

    /// Whether a final event has been produced.
    pub fn finished(&self) -> bool {
        self.finished
    }

    /// Append one frame and its voice activity decision.
    pub fn push(&mut self, frame: &[f32], voice: bool) {
        if self.finished {
            return;
        }
        self.audio.extend_from_slice(frame);
        if voice {
            self.phrase_speech += frame.len();
            self.voice_end = self.audio.len();
            self.silence = 0;
            if self.phrase_speech >= samples(self.settings.min_speech_ms) {
                self.heard_speech = true;
            }
        } else {
            self.silence += frame.len();
            if self.phrase_speech == 0 {
                // Keep a short lead-in only, so phrases stay small.
                let keep = samples(self.settings.preroll_ms);
                self.phrase_start = self.phrase_start.max(self.audio.len().saturating_sub(keep));
            }
        }
    }

    /// Advance the dictation after new frames. `caught_up` is false while
    /// more captured audio waits to be pushed: partials are skipped then, so
    /// a slow machine spends its time on committed phrases.
    pub fn step(&mut self, engine: &mut dyn Engine, caught_up: bool) -> Vec<Event> {
        let mut events = vec![];
        if self.finished {
            return events;
        }
        let len = self.audio.len();
        if self.phrase_speech > 0
            && self.silence >= samples(self.settings.pause_ms)
            && let Some(done) = self.commit(engine, &mut events, Decode::Pause)
        {
            events.push(done);
            return events;
        }
        if len >= samples(self.settings.max_ms) {
            let done = self.finish(engine, Reason::Limit, &mut events);
            events.push(done);
            return events;
        }
        if self.heard_speech
            && self.settings.silence_stop_ms > 0
            && self.phrase_speech == 0
            && self.silence >= samples(self.settings.silence_stop_ms)
        {
            let done = self.finish(engine, Reason::Silence, &mut events);
            events.push(done);
            return events;
        }
        if !self.heard_speech && len >= samples(self.settings.no_speech_stop_ms) {
            let done = self.finish(engine, Reason::NoSpeech, &mut events);
            events.push(done);
            return events;
        }
        let every = samples(self.settings.partial_every_ms);
        if caught_up
            && every > 0
            && self.phrase_speech >= samples(self.settings.min_speech_ms)
            && len - self.last_partial >= every
        {
            self.last_partial = len;
            match engine.transcribe(&self.audio[self.phrase_start..len], &self.prompt, true) {
                Ok(raw) => {
                    if let Some(done) = self.update(&raw, &mut events, Decode::Preview) {
                        events.push(done);
                    }
                }
                Err(error) => events.push(Event::Error {
                    message: format!("{error:#}"),
                    fatal: false,
                }),
            }
        }
        events
    }

    /// End the dictation, preserving confirmed edits before the final event.
    pub fn finish(
        &mut self,
        engine: &mut dyn Engine,
        reason: Reason,
        events: &mut Vec<Event>,
    ) -> Event {
        if !self.finished
            && self.phrase_speech >= samples(self.settings.min_speech_ms)
            && let Some(done) = self.commit(engine, events, Decode::Stop(reason))
        {
            return done;
        }
        // A normal stop must restore any unfinished command as literal speech.
        let revision = commands::scan(
            &self.settings.commands,
            &self.committed,
            self.committed.len(),
            false,
        );
        self.finalize(revision.text, reason)
    }

    fn finalize(&mut self, text: String, reason: Reason) -> Event {
        self.finished = true;
        Event::Final { text, reason }
    }

    /// Apply one complete recognition snapshot, never incremental edits to a preview.
    fn update(&mut self, raw: &str, events: &mut Vec<Event>, decode: Decode) -> Option<Event> {
        let bindings = &self.settings.commands;
        let joined = text::join(&self.committed, &text::dictation(raw, bindings));
        let revision = commands::scan(
            bindings,
            &joined,
            self.committed.len(),
            decode == Decode::Preview,
        );
        let terminal = match revision.action {
            Action::Send => Some(Reason::Submit),
            Action::Off => Some(Reason::VoiceOff),
            Action::Review => Some(Reason::Review),
            Action::Cancel => return Some(self.finalize(String::new(), Reason::Cancel)),
            Action::Continue => None,
        };
        // Only confirmed edits may change a manually locked anchor. A quick
        // decode with a terminal command counts as the final confirmation.
        if (decode != Decode::Preview || terminal.is_some())
            && let Some(keep) = revision.keep
        {
            events.push(Event::Rewind { keep });
        }
        if let Some(reason) = terminal {
            return Some(self.finalize(revision.text, reason));
        }
        let visible = &revision.text[..revision.visible];
        if decode != Decode::Preview {
            // Replay from actual speech at every decode. In particular an edit
            // joining separate words must never synthesize a command.
            self.committed = joined;
            // Deleting a suffix must not turn earlier prose into a stop command.
            if let Some(kept) = text::strip_stop_word(&revision.text, &self.settings.stop_words)
                && text::strip_stop_word(&self.committed, &self.settings.stop_words).is_some()
            {
                return Some(self.finalize(kept, Reason::StopWord));
            }
            if let Decode::Stop(reason) = decode {
                return Some(self.finalize(revision.text, reason));
            }
            self.confirmed = visible.to_owned();
        } else if visible == self.shown {
            return None;
        }
        self.shown = visible.to_owned();
        let stable = self
            .confirmed
            .chars()
            .zip(visible.chars())
            .take_while(|(a, b)| a == b)
            .map(|(c, _)| c.len_utf8())
            .sum();
        events.push(Event::Partial {
            text: self.shown.clone(),
            stable,
        });
        None
    }

    /// Commit the open phrase, checking configured commands before optional stop words.
    fn commit(
        &mut self,
        engine: &mut dyn Engine,
        events: &mut Vec<Event>,
        decode: Decode,
    ) -> Option<Event> {
        let pad = samples(200);
        let end = (self.voice_end + pad).min(self.audio.len());
        let speech = self.phrase_speech;
        let start = self.phrase_start;
        self.phrase_start = end;
        self.phrase_speech = 0;
        self.last_partial = self.audio.len();
        if speech < samples(self.settings.min_speech_ms) || end <= start {
            return None;
        }
        match engine.transcribe(&self.audio[start..end], &self.prompt, false) {
            Ok(raw) => self.update(&raw, events, decode),
            Err(error) => {
                events.push(Event::Error {
                    message: format!("{error:#}"),
                    fatal: false,
                });
                None
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A fake recognizer. Each voiced frame carries a word id as its sample
    /// value; consecutive frames with the same id form one word.
    struct Fake {
        words: Vec<&'static str>,
        calls: usize,
        prompts: Vec<String>,
    }

    impl Engine for Fake {
        fn transcribe(
            &mut self,
            audio: &[f32],
            prompt: &str,
            _quick: bool,
        ) -> anyhow::Result<String> {
            self.calls += 1;
            self.prompts.push(prompt.to_owned());
            let mut out: Vec<&str> = vec![];
            let mut last = 0usize;
            for chunk in audio.chunks(FRAME) {
                let id = (chunk[0] * 100.).round() as usize;
                if id != 0 && id != last {
                    out.push(self.words[id - 1]);
                }
                last = id;
            }
            Ok(out.join(" "))
        }
    }

    fn fake(words: &[&'static str]) -> Fake {
        Fake {
            words: words.to_vec(),
            calls: 0,
            prompts: Vec::new(),
        }
    }

    /// Feed `ms` of a word (id > 0) or silence (id 0), stepping after every
    /// frame like the helper does when it keeps up.
    fn feed(d: &mut Dictation, e: &mut Fake, id: usize, ms: u64, out: &mut Vec<Event>) {
        let frame = vec![id as f32 / 100.; FRAME];
        for _ in 0..samples(ms) / FRAME {
            d.push(&frame, id != 0);
            out.extend(d.step(e, true));
            if d.finished() {
                return;
            }
        }
    }

    fn settings() -> Settings {
        Settings {
            partial_every_ms: 1_000,
            stop_words: vec!["готово".into()],
            commands: Arc::new(Bindings::parse(&serde_json::json!({
                "go go go": "submit_voice_input", "turn voice mode off": "disable_voice_mode",
                "delete the last 2 words": "delete_2_words", "delete last word": "delete_1_words",
                "delete last two words": "delete_2_words", "remove the last two words": "delete_2_words"
            })).unwrap()),
            ..Settings::default()
        }
    }

    #[test]
    fn partials_then_commit_then_stop() {
        let mut e = fake(&["fix", "the", "parser"]);
        let mut d = Dictation::new(settings(), String::new());
        let mut events = vec![];
        feed(&mut d, &mut e, 1, 600, &mut events);
        feed(&mut d, &mut e, 2, 600, &mut events);
        // One partial after a second of audio, while the phrase is open.
        assert!(
            matches!(events.as_slice(), [Event::Partial { text, stable: 0 }] if text == "fix the")
        );
        feed(&mut d, &mut e, 0, 800, &mut events);
        // The pause commits the phrase.
        assert!(
            matches!(events.last(), Some(Event::Partial { text, stable: 7 }) if text == "fix the")
        );
        feed(&mut d, &mut e, 3, 400, &mut events);
        let done = d.finish(&mut e, Reason::Stop, &mut vec![]);
        assert_eq!(
            done,
            Event::Final {
                text: "fix the parser".into(),
                reason: Reason::Stop
            }
        );
    }

    #[test]
    fn previous_phrases_are_never_fed_back_as_spelling_hints() {
        for prompt in ["", "explicit hint"] {
            let mut e = fake(&["Проверь", "ввод"]);
            let mut d = Dictation::new(settings(), prompt.to_owned());
            let mut events = vec![];
            feed(&mut d, &mut e, 1, 600, &mut events);
            feed(&mut d, &mut e, 0, 800, &mut events);
            feed(&mut d, &mut e, 2, 1200, &mut events);
            let done = d.finish(&mut e, Reason::Stop, &mut vec![]);
            // One partial and one commit per phrase.
            assert_eq!(e.prompts, [prompt; 4]);
            assert!(matches!(done, Event::Final {text, ..} if text == "Проверь ввод"));
        }
    }

    #[test]
    fn command_ends_the_first_matching_partial_without_waiting_for_silence() {
        let mut e = fake(&["Проверь код. Go, GO! go! ignore this go go go"]);
        let mut d = Dictation::new(settings(), String::new());
        let mut events = vec![];
        feed(&mut d, &mut e, 1, 1200, &mut events);
        assert!(d.finished());
        feed(&mut d, &mut e, 1, 1200, &mut events);
        assert_eq!(e.calls, 1);
        assert_eq!(
            events,
            [Event::Final {
                text: "Проверь код.".into(),
                reason: Reason::Submit,
            }]
        );
    }

    #[test]
    fn command_spans_committed_phrases_without_leaking_into_the_editor() {
        let mut e = fake(&["Fix it, Go.", "GO!", "go and ignore готово"]);
        let mut d = Dictation::new(
            Settings {
                partial_every_ms: 0,
                ..settings()
            },
            String::new(),
        );
        let mut events = vec![];
        for id in 1..=3 {
            feed(&mut d, &mut e, id, 400, &mut events);
            feed(&mut d, &mut e, 0, 800, &mut events);
        }
        assert!(d.finished());
        assert_eq!(
            events,
            [
                Event::Partial {
                    text: "Fix it".into(),
                    stable: 6
                },
                Event::Partial {
                    text: "Fix it".into(),
                    stable: 6
                },
                Event::Final {
                    text: "Fix it".into(),
                    reason: Reason::Submit
                },
            ]
        );
    }

    #[test]
    fn stop_decodes_commands_but_keeps_incomplete_or_embedded_words() {
        for (spoken, kept, reason) in [
            ("go go go never send this", "", Reason::Submit),
            ("“Go! GO! go!”", "", Reason::Submit),
            ("Run it — Go, go, go, go, go!", "Run it", Reason::Submit),
            ("Test Go.", "Test Go.", Reason::Stop),
            ("go go", "go go", Reason::Stop),
            ("cargo go go", "cargo go go", Reason::Stop),
            ("go go going", "go go going", Reason::Stop),
            ("go now go go", "go now go go", Reason::Stop),
            ("go go go_test", "go go go_test", Reason::Stop),
            ("go go gó", "go go gó", Reason::Stop),
        ] {
            let mut e = fake(&[spoken]);
            let mut d = Dictation::new(settings(), String::new());
            feed(&mut d, &mut e, 1, 400, &mut vec![]);
            assert_eq!(
                d.finish(&mut e, Reason::Stop, &mut vec![]),
                Event::Final {
                    text: kept.into(),
                    reason
                }
            );
        }
    }

    #[test]
    fn incomplete_command_is_restored_when_speech_continues() {
        let mut e = fake(&["Use Go", "for this"]);
        let mut d = Dictation::new(settings(), String::new());
        let mut events = vec![];
        feed(&mut d, &mut e, 1, 400, &mut events);
        feed(&mut d, &mut e, 0, 800, &mut events);
        feed(&mut d, &mut e, 2, 1200, &mut events);
        assert!(
            matches!(events.last(), Some(Event::Partial { text, .. }) if text == "Use Go for this")
        );
        assert_eq!(
            d.finish(&mut e, Reason::Stop, &mut vec![]),
            Event::Final {
                text: "Use Go for this".into(),
                reason: Reason::Stop
            }
        );
    }

    #[test]
    fn deletion_replays_from_raw_speech_and_can_be_revised() {
        let mut d = Dictation::new(settings(), String::new());
        let mut events = vec![];
        d.update("первый второй третий", &mut events, Decode::Pause);
        for (spoken, expected) in [
            ("delete the last 2 words", "первый"),
            ("delete the last 2 words", "первый"),
            ("delete last word", "первый второй"),
            ("обычный текст", "первый второй третий обычный текст"),
        ] {
            assert!(d.update(spoken, &mut events, Decode::Preview).is_none());
            assert_eq!(d.shown, expected);
        }
        assert!(!events.iter().any(|e| matches!(e, Event::Rewind { .. })));
        d.update("delete last two words", &mut events, Decode::Pause);
        d.update("четвертый", &mut events, Decode::Pause);
        assert_eq!(d.shown, "первый четвертый");
        assert_eq!(
            events
                .iter()
                .filter(|e| matches!(e, Event::Rewind { keep: 1 }))
                .count(),
            1
        );
        for event in events {
            if let Event::Partial { text, stable } = event {
                assert!(text.is_char_boundary(stable));
            }
        }
        assert!(!d.finished());
    }

    #[test]
    fn deletion_across_pauses_then_stop_keeps_corrected_words() {
        let mut d = Dictation::new(settings(), String::new());
        let mut e = fake(&["save old files. Remove the", "last two", "words new files"]);
        let mut events = vec![];
        for id in 1..=3 {
            feed(&mut d, &mut e, id, 400, &mut events);
            if id < 3 {
                feed(&mut d, &mut e, 0, 800, &mut events);
            }
        }
        assert_eq!(d.shown, "save old files.");
        assert_eq!(
            d.finish(&mut e, Reason::Stop, &mut events),
            Event::Final {
                text: "save new files".into(),
                reason: Reason::Stop
            }
        );
        assert_eq!(events.last(), Some(&Event::Rewind { keep: 1 }));
    }

    #[test]
    fn a_deletion_cannot_create_a_spoken_submit() {
        let mut d = Dictation::new(settings(), String::new());
        let mut events = vec![];
        for phrase in ["go go back delete last word go", "now"] {
            assert!(d.update(phrase, &mut events, Decode::Pause).is_none());
        }
        assert_eq!(d.shown, "go go go now");
    }

    #[test]
    fn voice_off_ends_capture_without_submitting() {
        let mut d = Dictation::new(settings(), String::new());
        let mut events = vec![];
        assert!(
            d.update("keep this Turn voice", &mut events, Decode::Pause)
                .is_none()
        );
        assert_eq!(d.shown, "keep this");
        assert_eq!(
            d.update("mode OFF! go go go", &mut events, Decode::Preview),
            Some(Event::Final {
                text: "keep this".into(),
                reason: Reason::VoiceOff
            })
        );
        assert!(d.finished());
    }

    #[test]
    fn deleting_words_does_not_activate_an_earlier_custom_stop() {
        let mut d = Dictation::new(settings(), String::new());
        let mut events = vec![];
        assert!(
            d.update(
                "всё готово сейчас delete last word",
                &mut events,
                Decode::Pause
            )
            .is_none()
        );
        assert_eq!(d.shown, "всё готово");
        assert_eq!(
            d.update("дальше готово", &mut events, Decode::Pause),
            Some(Event::Final {
                text: "всё готово дальше".into(),
                reason: Reason::StopWord,
            })
        );
    }

    #[test]
    fn counts_and_command_boundaries() {
        let commands = Bindings::parse(&serde_json::json!({
            "oops":"delete_1_words", "очень плохо": "delete_2_words",
            "scratch that":"delete_56_words", "delete ten":"delete_10_words",
            "全部": "delete_99999_words", "go go go": "stop_voice_input"
        }))
        .unwrap();
        for (spoken, expected) in [
            ("use café 茶 ОЧЕНЬ, плохо now", "use now"),
            ("a b c oops d очень плохо", "a"),
            ("a b c scratch that", ""),
            ("a b c 全部", ""),
            ("a b oops c", "a c"),
            ("a b oops", "a"),
        ] {
            assert_eq!(commands::scan(&commands, spoken, 0, false).text, expected);
        }
        for phrase in [
            "delete last word",
            "delete last 10 words",
            "delete the last two words",
            "remove last word",
            "turn voice mode off",
            "oopsie",
            "scratch this",
        ] {
            let r = commands::scan(&commands, phrase, 0, false);
            assert_eq!(r.action, Action::Continue);
            assert_eq!(r.text, phrase);
        }
        for (trigger, left) in [("scratch that", 44), ("delete ten", 90)] {
            let phrase = format!("{}{trigger}", "a ".repeat(100));
            assert_eq!(
                commands::scan(&commands, &phrase, 0, false)
                    .text
                    .split_whitespace()
                    .count(),
                left
            );
        }
        assert_eq!(
            commands::scan(&commands, "edit go go go", 0, false).action,
            Action::Review
        );
    }

    #[test]
    fn empty_bindings_and_invalid_maps_never_supply_commands() {
        let mut d = Dictation::new(Settings::default(), String::new());
        let speech = "test go go go delete last word turn voice mode off";
        assert!(d.update(speech, &mut vec![], Decode::Pause).is_none());
        assert_eq!(d.shown, speech);
        for name in [
            "delete_0_words",
            "delete_-5_words",
            "delete_+2_words",
            "delete_2.5_words",
            "delete_ten_words",
            "delete_{n}_words",
            "delete_18446744073709551616_words",
            "submit",
            "execute_shell_command",
        ] {
            assert!(
                Bindings::parse(&serde_json::json!({"ok":"submit_voice_input","oops": name}))
                    .is_err(),
                "{name}"
            );
        }
        for invalid in [
            "null",
            "[]",
            r#"{"one":42}"#,
            r#"{"!!!":"submit_voice_input"}"#,
            r#"{"ÇA":"submit_voice_input", "c\u0327a!":"disable_voice_mode"}"#,
        ] {
            assert!(Bindings::parse(&serde_json::from_str(invalid).unwrap()).is_err());
        }
    }

    #[test]
    fn overlapping_phrases_wait_for_disambiguation_and_cancel_discards_edits() {
        let settings = Settings { commands: Arc::new(Bindings::parse(&serde_json::json!({
            "send":"submit_voice_input", "send later":"stop_voice_input",
            "never mind":"cancel_voice_input", "oops":"delete_1_words", "envoyé": "submit_voice_input"
        })).unwrap()), ..Settings::default() };
        for (phrase, text, reason) in [
            ("ok send later ignore", "ok", Reason::Review),
            ("ok send now", "ok", Reason::Submit),
            ("ok now oops never mind send", "", Reason::Cancel),
            ("ok ENVOYE\u{301}", "ok", Reason::Submit),
        ] {
            let mut d = Dictation::new(settings.clone(), String::new());
            let mut events = vec![];
            assert!(d.update("ok send", &mut events, Decode::Preview).is_none());
            assert_eq!(d.shown, "ok");
            assert_eq!(
                d.update(phrase, &mut events, Decode::Preview),
                Some(Event::Final {
                    text: text.into(),
                    reason
                })
            );
            assert!(d.finished());
            assert!(
                !events
                    .iter()
                    .any(|event| matches!(event, Event::Rewind { .. }))
            );
        }
        let mut d = Dictation::new(settings, String::new());
        assert_eq!(
            d.update("ok send", &mut vec![], Decode::Pause),
            Some(Event::Final {
                text: "ok".into(),
                reason: Reason::Submit
            })
        );
    }

    #[test]
    fn stop_word_ends_and_is_removed() {
        let mut e = fake(&["тест", "готово"]);
        let mut d = Dictation::new(settings(), String::new());
        let mut events = vec![];
        feed(&mut d, &mut e, 1, 500, &mut events);
        feed(&mut d, &mut e, 2, 500, &mut events);
        feed(&mut d, &mut e, 0, 800, &mut events);
        assert!(d.finished());
        assert_eq!(
            events.last(),
            Some(&Event::Final {
                text: "тест".into(),
                reason: Reason::StopWord
            })
        );
    }

    #[test]
    fn silence_timeout_ends_after_speech() {
        let mut e = fake(&["hello"]);
        let mut d = Dictation::new(
            Settings {
                silence_stop_ms: 2_000,
                ..settings()
            },
            String::new(),
        );
        let mut events = vec![];
        feed(&mut d, &mut e, 1, 500, &mut events);
        feed(&mut d, &mut e, 0, 3_000, &mut events);
        assert_eq!(
            events.last(),
            Some(&Event::Final {
                text: "hello".into(),
                reason: Reason::Silence
            })
        );
    }

    #[test]
    fn no_speech_times_out_empty() {
        let mut e = fake(&[]);
        let mut d = Dictation::new(
            Settings {
                no_speech_stop_ms: 1_000,
                ..settings()
            },
            String::new(),
        );
        let mut events = vec![];
        feed(&mut d, &mut e, 0, 1_200, &mut events);
        assert_eq!(
            events.last(),
            Some(&Event::Final {
                text: String::new(),
                reason: Reason::NoSpeech
            })
        );
        assert_eq!(e.calls, 0, "silence is never sent to the recognizer");
    }

    #[test]
    fn short_noise_is_not_decoded() {
        let mut e = fake(&["click"]);
        let mut d = Dictation::new(settings(), String::new());
        let mut events = vec![];
        feed(&mut d, &mut e, 1, 48, &mut events);
        feed(&mut d, &mut e, 0, 800, &mut events);
        let done = d.finish(&mut e, Reason::Stop, &mut vec![]);
        assert_eq!(
            done,
            Event::Final {
                text: String::new(),
                reason: Reason::Stop
            }
        );
        assert_eq!(e.calls, 0);
    }

    #[test]
    fn partials_wait_while_behind() {
        let mut e = fake(&["one"]);
        let mut d = Dictation::new(settings(), String::new());
        let frame = vec![0.01; FRAME];
        for _ in 0..samples(3_000) / FRAME {
            d.push(&frame, true);
            assert!(d.step(&mut e, false).is_empty());
        }
        assert_eq!(e.calls, 0);
        assert!(matches!(
            d.step(&mut e, true).as_slice(),
            [Event::Partial { .. }]
        ));
    }

    #[test]
    fn stop_word_said_right_before_release() {
        let mut e = fake(&["run", "готово"]);
        let mut d = Dictation::new(settings(), String::new());
        let mut events = vec![];
        feed(&mut d, &mut e, 1, 400, &mut events);
        feed(&mut d, &mut e, 2, 400, &mut events);
        assert_eq!(
            d.finish(&mut e, Reason::Stop, &mut vec![]),
            Event::Final {
                text: "run".into(),
                reason: Reason::StopWord
            }
        );
    }
}
