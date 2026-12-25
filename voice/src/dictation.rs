//! Pseudo-streaming dictation on top of a batch recognizer.
//!
//! Whisper decodes whole windows, not a stream. A dictation therefore keeps
//! the recording and splits it into phrases at pauses that the voice
//! activity detector reports:
//!
//! * While a phrase is open, the open phrase is decoded again every
//!   `partial_every_ms`, and the result is shown as provisional text.
//! * When the speaker pauses for `pause_ms`, the phrase is decoded one last
//!   time and its text is committed. Later partials never change it.
//! * “Go go go” in any decode submits only the speech before it.
//! * Otherwise dictation ends when Coder sends `stop`, when the committed text ends
//!   with a stop word, after `silence_stop_ms` of silence following speech,
//!   after `no_speech_stop_ms` without any speech, or at `max_ms`.
//!
//! Time is counted in samples, so the logic is deterministic and testable
//! with a fake engine and a scripted voice activity sequence.

// Rust guideline compliant 2026-08-12

use crate::protocol::{Event, Reason};
use crate::submit::{self, Decision};
use crate::text;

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
            min_speech_ms: 160,
            preroll_ms: 300,
        }
    }
}

pub(crate) fn samples(ms: u64) -> usize {
    usize::try_from(ms).unwrap_or(usize::MAX / RATE) * RATE / 1000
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
    committed: String,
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
            && let Some(done) = self.commit(engine, &mut events)
        {
            events.push(done);
            return events;
        }
        if len >= samples(self.settings.max_ms) {
            events.push(self.finish(engine, Reason::Limit));
            return events;
        }
        if self.heard_speech
            && self.settings.silence_stop_ms > 0
            && self.phrase_speech == 0
            && self.silence >= samples(self.settings.silence_stop_ms)
        {
            events.push(self.finish(engine, Reason::Silence));
            return events;
        }
        if !self.heard_speech && len >= samples(self.settings.no_speech_stop_ms) {
            events.push(self.finish(engine, Reason::NoSpeech));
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
                    let text = text::join(&self.committed, &text::dictation(&raw));
                    match submit::scan(&text) {
                        Decision::Send(prefix) => events.push(self.submit(prefix)),
                        Decision::Preview(visible) if visible != self.shown => {
                            self.shown = visible.to_owned();
                            events.push(Event::Partial {
                                stable: self.committed.len().min(visible.len()),
                                text: self.shown.clone(),
                            });
                        }
                        Decision::Preview(_) => {}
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

    /// End the dictation now with everything heard so far.
    pub fn finish(&mut self, engine: &mut dyn Engine, reason: Reason) -> Event {
        let mut reason = reason;
        if !self.finished && self.phrase_speech >= samples(self.settings.min_speech_ms) {
            let mut ignored = vec![];
            if let Some(done) = self.commit(engine, &mut ignored) {
                return done;
            }
        }
        if let Some(kept) = text::strip_stop_word(&self.committed, &self.settings.stop_words) {
            self.committed = kept;
            if reason == Reason::Stop {
                reason = Reason::StopWord;
            }
        }
        self.finished = true;
        Event::Final {
            text: std::mem::take(&mut self.committed),
            reason,
        }
    }

    fn submit(&mut self, prefix: &str) -> Event {
        self.finished = true;
        Event::Final {
            text: prefix.to_owned(),
            reason: Reason::Submit,
        }
    }

    /// Commit the open phrase, checking the submit command before optional stop words.
    fn commit(&mut self, engine: &mut dyn Engine, events: &mut Vec<Event>) -> Option<Event> {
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
        let phrase = match engine.transcribe(&self.audio[start..end], &self.prompt, false) {
            Ok(raw) => text::dictation(&raw),
            Err(error) => {
                events.push(Event::Error {
                    message: format!("{error:#}"),
                    fatal: false,
                });
                return None;
            }
        };
        let joined = text::join(&self.committed, &phrase);
        let visible = match submit::scan(&joined) {
            Decision::Send(prefix) => return Some(self.submit(prefix)),
            Decision::Preview(prefix) => prefix.len(),
        };
        self.committed = joined;
        if let Some(kept) = text::strip_stop_word(&self.committed, &self.settings.stop_words) {
            self.committed = kept;
            self.finished = true;
            return Some(Event::Final {
                text: std::mem::take(&mut self.committed),
                reason: Reason::StopWord,
            });
        }
        // Always report a commit, even with unchanged text: the stable
        // prefix grew, and Coder shows committed text differently.
        self.shown = self.committed[..visible].to_owned();
        events.push(Event::Partial {
            text: self.shown.clone(),
            stable: visible,
        });
        None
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
        let done = d.finish(&mut e, Reason::Stop);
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
            let done = d.finish(&mut e, Reason::Stop);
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
                d.finish(&mut e, Reason::Stop),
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
            d.finish(&mut e, Reason::Stop),
            Event::Final {
                text: "Use Go for this".into(),
                reason: Reason::Stop
            }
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
        let done = d.finish(&mut e, Reason::Stop);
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
            d.finish(&mut e, Reason::Stop),
            Event::Final {
                text: "run".into(),
                reason: Reason::StopWord
            }
        );
    }
}
