//! Detect the built-in submit command in recognized speech, never in the draft.

// Rust guideline compliant 2026-08-12

use unicode_segmentation::UnicodeSegmentation;

#[derive(Debug, PartialEq)]
pub enum Decision<'a> {
    /// Show this prefix, retaining any ambiguous trailing words in the decoder.
    Preview(&'a str),
    /// End dictation and send only this prefix.
    Send(&'a str),
}

/// Find the first three consecutive whole “go” words across Whisper punctuation.
pub fn scan(text: &str) -> Decision<'_> {
    let mut prefix = "";
    let mut count = 0;
    for (index, (at, word)) in text.unicode_word_indices().enumerate() {
        if !word.eq_ignore_ascii_case("go") {
            count = 0;
            continue;
        }
        if count == 0 {
            // A leading quote or punctuation is not a message by itself.
            prefix = if index == 0 {
                ""
            } else {
                before_command(&text[..at])
            };
        }
        count += 1;
        if count == 3 {
            return Decision::Send(prefix);
        }
    }
    // An edit can lock a partial in the composer. Don't expose a command
    // fragment there, but keep the full transcript for the next decode or Stop.
    Decision::Preview(if count == 0 { text } else { prefix })
}

/// Remove dangling separators but preserve sentence-ending punctuation.
pub fn before_command(prefix: &str) -> &str {
    prefix.trim_end_matches(|c: char| {
        c.is_whitespace() || matches!(c, ',' | ';' | ':' | '-' | '—' | '–' | '…')
    })
}
