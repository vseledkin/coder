//! Interpret commands on recognized words, never on the contents of the editor.

// Rust guideline compliant 2026-08-12

use super::spacing;
use unicode_segmentation::UnicodeSegmentation;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Action {
    Continue,
    Send,
    Off,
}

/// A replacement snapshot, not a sequence of destructive editor operations.
#[derive(Debug)]
pub struct Revision {
    pub text: String,
    pub action: Action,
    /// Byte boundary before an ambiguous trailing command fragment.
    pub visible: usize,
    /// Smallest surviving prefix in words across newly recognized deletions.
    pub keep: Option<usize>,
}

const OFF: &[&[&str]] = &[
    &["turn", "voice", "mode", "off"],
    &["turn", "off", "voice"],
    &["turn", "voice", "off"],
    &["switch", "voice", "mode", "off"],
    &["switch", "off", "voice"],
    &["switch", "voice", "off"],
    &["disable", "voice"],
    &["voice", "mode", "off"],
];

const SMALL: &[&str] = &[
    "one",
    "two",
    "three",
    "four",
    "five",
    "six",
    "seven",
    "eight",
    "nine",
    "ten",
    "eleven",
    "twelve",
    "thirteen",
    "fourteen",
    "fifteen",
    "sixteen",
    "seventeen",
    "eighteen",
    "nineteen",
];
const TENS: &[&str] = &[
    "twenty", "thirty", "forty", "fifty", "sixty", "seventy", "eighty", "ninety",
];

type Word<'a> = (usize, &'a str);

/// True when the available words and the command agree up to the shorter one.
fn starts(words: &[Word<'_>], phrase: &[&str]) -> bool {
    words
        .iter()
        .zip(phrase)
        .all(|((_, w), expected)| w.eq_ignore_ascii_case(expected))
}

fn number(word: &str) -> Option<usize> {
    if let Some(i) = SMALL.iter().position(|s| s.eq_ignore_ascii_case(word)) {
        return Some(i + 1);
    }
    if let Some(i) = TENS.iter().position(|s| s.eq_ignore_ascii_case(word)) {
        return Some((i + 2) * 10);
    }
    word.parse().ok().filter(|n: &usize| *n > 0)
}

enum Match {
    Delete { count: usize, consumed: usize },
    End(Action),
    Pending,
    Literal,
}

fn deletion(text: &str, words: &[Word<'_>]) -> Match {
    let mut i = 1;
    if words
        .get(i)
        .is_some_and(|(_, w)| w.eq_ignore_ascii_case("the"))
    {
        i += 1;
    }
    let Some(&(_, last)) = words.get(i) else {
        return Match::Pending;
    };
    if !last.eq_ignore_ascii_case("last") {
        return Match::Literal;
    }
    i += 1;
    let Some(&(at, word)) = words.get(i) else {
        return Match::Pending;
    };
    if word.eq_ignore_ascii_case("word") {
        return Match::Delete {
            count: 1,
            consumed: i + 1,
        };
    }
    // A minus sign is punctuation to the Unicode tokenizer, not a positive count.
    if text[..at].trim_end().ends_with(['-', '−']) {
        return Match::Literal;
    }
    let Some(mut count) = number(word) else {
        return Match::Literal;
    };
    i += 1;
    if TENS.iter().any(|s| s.eq_ignore_ascii_case(word))
        && let Some(&(_, unit)) = words.get(i)
        && let Some(n) = SMALL[..9].iter().position(|s| s.eq_ignore_ascii_case(unit))
    {
        count += n + 1;
        i += 1;
    }
    let Some(&(_, noun)) = words.get(i) else {
        return Match::Pending;
    };
    if noun.eq_ignore_ascii_case("words") || count == 1 && noun.eq_ignore_ascii_case("word") {
        Match::Delete {
            count,
            consumed: i + 1,
        }
    } else {
        Match::Literal
    }
}

fn recognize(text: &str, words: &[Word<'_>]) -> Match {
    let first = words[0].1;
    if first.eq_ignore_ascii_case("delete") || first.eq_ignore_ascii_case("remove") {
        return deletion(text, words);
    }
    if starts(words, &["go", "go", "go"]) {
        return if words.len() < 3 {
            Match::Pending
        } else {
            Match::End(Action::Send)
        };
    }
    for phrase in OFF {
        if starts(words, phrase) {
            return if words.len() < phrase.len() {
                Match::Pending
            } else {
                Match::End(Action::Off)
            };
        }
    }
    Match::Literal
}

/// Replay one decode against the last commit. Never feed back a preview.
pub fn scan(text: &str, committed: usize) -> Revision {
    let words: Vec<_> = text.unicode_word_indices().collect();
    let mut result = String::with_capacity(text.len());
    let mut offsets = Vec::new();
    let mut keep = None;
    let mut i = 0;
    let mut start = 0;
    while i < words.len() {
        match recognize(text, &words[i..]) {
            Match::Literal => i += 1,
            Match::Pending => {
                // Keep incomplete commands for an ordinary Stop, not the preview.
                let previous = result.len();
                let first_pending = offsets.len() + (i - start);
                append(&mut result, &mut offsets, text, &words, start, words.len());
                let visible = if i == start {
                    previous
                } else {
                    before_command(&result[..offsets[first_pending]]).len()
                };
                return Revision {
                    text: result,
                    action: Action::Continue,
                    visible,
                    keep,
                };
            }
            Match::End(action) => {
                append(&mut result, &mut offsets, text, &words, start, i);
                return Revision {
                    visible: result.len(),
                    text: result,
                    action,
                    keep,
                };
            }
            Match::Delete { count, consumed } => {
                append(&mut result, &mut offsets, text, &words, start, i);
                let left = offsets.len().saturating_sub(count);
                if let Some(&cut) = offsets.get(left) {
                    result.truncate(before_command(&result[..cut]).len());
                    offsets.truncate(left);
                    let (at, last) = words[i + consumed - 1];
                    if at + last.len() > committed {
                        keep = Some(keep.map_or(left, |old: usize| old.min(left)));
                    }
                }
                i += consumed;
                start = i;
            }
        }
    }
    append(&mut result, &mut offsets, text, &words, start, words.len());
    Revision {
        visible: result.len(),
        text: result,
        action: Action::Continue,
        keep,
    }
}

/// Copy an uninterrupted run verbatim, retaining byte offsets for later edits.
fn append(
    out: &mut String,
    offsets: &mut Vec<usize>,
    text: &str,
    words: &[Word<'_>],
    start: usize,
    end: usize,
) {
    if start == end {
        return;
    }
    let from = if start == 0 { 0 } else { words[start].0 };
    let part = if end == words.len() {
        &text[from..]
    } else {
        before_command(&text[from..words[end].0])
    };
    out.push_str(spacing::separator(out, part));
    let base = out.len();
    for &(at, _) in &words[start..end] {
        offsets.push(if offsets.is_empty() {
            0
        } else {
            base + (at - from)
        });
    }
    out.push_str(part);
}

/// Remove dangling separators but preserve sentence-ending punctuation.
pub fn before_command(prefix: &str) -> &str {
    prefix.trim_end_matches(|c: char| {
        c.is_whitespace() || matches!(c, ',' | ';' | ':' | '-' | '—' | '–' | '…')
    })
}
