//! Interpret commands on recognized words, never on the contents of the editor.

// Rust guideline compliant 2026-08-12

use super::spacing;
use anyhow::{Result, bail, ensure};
use icu_normalizer::ComposingNormalizer;
use serde_json::Value;
use std::{collections::BTreeMap, num::NonZeroUsize};
use unicode_segmentation::UnicodeSegmentation;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Action {
    Continue,
    Send,
    Review,
    Cancel,
    Off,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Binding {
    End(Action),
    Delete(NonZeroUsize),
}

fn parse_action(value: &str) -> Result<Binding> {
    Ok(match value {
        "submit_voice_input" => Binding::End(Action::Send),
        "stop_voice_input" => Binding::End(Action::Review),
        "cancel_voice_input" => Binding::End(Action::Cancel),
        "disable_voice_mode" => Binding::End(Action::Off),
        _ => {
            let count = value
                .strip_prefix("delete_")
                .and_then(|s| s.strip_suffix("_words"))
                .filter(|s| s.bytes().all(|b| b.is_ascii_digit()))
                .and_then(|s| s.parse().ok());
            let Some(count) = count else {
                bail!("Unknown voice action or invalid delete_N_words count");
            };
            Binding::Delete(count)
        }
    })
}

/// Compare canonically equivalent spellings without dropping accents or marks.
pub fn normalize(word: &str) -> String {
    ComposingNormalizer::new_nfc()
        .normalize(&word.to_lowercase())
        .into_owned()
}

/// A normalized word trie. No bindings exist unless supplied by the caller.
#[derive(Clone, Debug, Default)]
pub struct Bindings {
    next: BTreeMap<String, Self>,
    binding: Option<Binding>,
}

impl Bindings {
    /// Compile the complete phrase map or reject it before recording starts.
    pub fn parse(value: &Value) -> Result<Self> {
        let Some(map) = value.as_object() else {
            bail!("voice.commands must be an object")
        };
        let mut root = Self::default();
        for (phrase, value) in map {
            let Some(name) = value.as_str() else {
                bail!("Voice actions must be strings")
            };
            let mut node = &mut root;
            let mut words = phrase.unicode_words().peekable();
            ensure!(words.peek().is_some(), "Voice phrases must contain a word");
            for word in words {
                node = node.next.entry(normalize(word)).or_default();
            }
            ensure!(node.binding.is_none(), "Duplicate normalized voice phrase");
            node.binding = Some(parse_action(name)?);
        }
        Ok(root)
    }

    /// Do not strip a repeated command word as a hallucinated filler loop.
    pub fn starts_with(&self, word: &str) -> bool {
        self.next.contains_key(word)
    }

    fn recognize(&self, words: &[Word<'_>], preview: bool) -> Match {
        let mut node = self;
        let mut found = Match::Literal;
        for (i, &(_, word)) in words.iter().enumerate() {
            let Some(next) = node.next.get(&normalize(word)) else {
                return found;
            };
            node = next;
            if let Some(binding) = node.binding {
                found = match binding {
                    Binding::End(action) => Match::End(action),
                    Binding::Delete(n) => Match::Delete {
                        count: n.get(),
                        consumed: i + 1,
                    },
                };
            }
            if node.next.is_empty() {
                return found;
            }
        }
        // A short command can prefix a longer one. Do not fire it on a
        // provisional decode until the next word or a pause disambiguates it.
        if preview || matches!(found, Match::Literal) {
            Match::Pending
        } else {
            found
        }
    }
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

type Word<'a> = (usize, &'a str);

enum Match {
    Delete { count: usize, consumed: usize },
    End(Action),
    Pending,
    Literal,
}

/// Replay one decode against the last commit. Never feed back a preview.
pub fn scan(bindings: &Bindings, text: &str, committed: usize, preview: bool) -> Revision {
    if bindings.next.is_empty() {
        return Revision {
            text: text.to_owned(),
            action: Action::Continue,
            visible: text.len(),
            keep: None,
        };
    }
    let words: Vec<_> = text.unicode_word_indices().collect();
    let mut result = String::with_capacity(text.len());
    let mut offsets = Vec::new();
    let mut keep = None;
    let mut i = 0;
    let mut start = 0;
    while i < words.len() {
        match bindings.recognize(&words[i..], preview) {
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
