//! JSON-lines protocol between `coder` and `coder-voice`.
//!
//! Commands arrive on stdin, one JSON object per line. Events leave on
//! stdout, one JSON object per line. Nothing else is written to stdout, so
//! whisper.cpp and ggml diagnostics go to stderr.

// Rust guideline compliant 2026-08-12

use serde::{Deserialize, Serialize};

/// A command from Coder.
#[derive(Debug, Deserialize, Serialize, PartialEq)]
#[serde(tag = "type", rename_all = "snake_case")]
pub enum Command {
    /// Open the microphone and start a dictation. `prompt` biases
    /// recognition towards project words such as the folder and branch name.
    Start {
        #[serde(default)]
        prompt: String,
    },
    /// Close the microphone and finish the dictation with all audio heard.
    Stop,
    /// Close the microphone and discard the dictation.
    Cancel,
    /// Exit the helper.
    Quit,
}

/// Why a dictation ended.
#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum Reason {
    /// Coder sent `stop` (the dictation key was released or pressed again).
    Stop,
    /// The speaker explicitly requested submission.
    Submit,
    /// Keep the edited draft even when ordinary stops submit.
    Review,
    /// Discard dictated input and keep manual edits.
    Cancel,
    /// Keep the draft locally and persistently disable voice mode.
    VoiceOff,
    /// The speaker said one of the configured stop words.
    StopWord,
    /// The speaker was silent for the configured silence timeout.
    Silence,
    /// No speech was heard for the no-speech timeout.
    NoSpeech,
    /// The recording reached its length limit.
    Limit,
}

/// An event for Coder.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
#[serde(tag = "type", rename_all = "snake_case")]
pub enum Event {
    /// The model is loaded and the helper accepts `start`.
    Ready { model: String },
    /// The microphone is open.
    Recording,
    /// Input level for the meter, eight times per second of audio.
    Level { rms: f32, voice: bool },
    /// Confirmed spoken edit: reset the live anchor before the next revision.
    Rewind { keep: usize },
    /// The dictation so far. `stable` is the committed byte count after edits.
    Partial { text: String, stable: usize },
    /// The finished dictation.
    Final { text: String, reason: Reason },
    /// A `cancel` was handled.
    Cancelled,
    /// Model download progress, in bytes.
    Progress { done: u64, total: u64 },
    /// The model file is downloaded and verified.
    Downloaded { path: String },
    /// The installed file failed its checksum. Whisper was not started.
    ModelDamaged,
    /// The Inworld checkpoint failed its SHA-256 check before startup.
    IsolationDamaged,
    /// Something failed. `fatal` means the helper is about to exit.
    Error { message: String, fatal: bool },
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn commands_round_trip() {
        let start: Command = serde_json::from_str(r#"{"type":"start","prompt":"coder main"}"#)
            .expect("start parses");
        assert_eq!(
            start,
            Command::Start {
                prompt: "coder main".into()
            }
        );
        let stop: Command = serde_json::from_str(r#"{"type":"stop"}"#).expect("stop parses");
        assert_eq!(stop, Command::Stop);
        let bare: Command =
            serde_json::from_str(r#"{"type":"start"}"#).expect("prompt is optional");
        assert_eq!(
            bare,
            Command::Start {
                prompt: String::new()
            }
        );
    }

    #[test]
    fn events_are_tagged() {
        let line = serde_json::to_string(&Event::Final {
            text: "hi".into(),
            reason: Reason::StopWord,
        })
        .expect("serializes");
        assert_eq!(line, r#"{"type":"final","text":"hi","reason":"stop_word"}"#);
        assert_eq!(
            serde_json::to_string(&Reason::Submit).unwrap(),
            r#""submit""#
        );
    }
}
