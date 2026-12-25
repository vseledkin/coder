//! Track dictated spans in the real editor, including undo and paste edits.

// Rust guideline compliant 2026-08-12

use super::{Screen, spacing};
use std::{ops::Range, sync::Arc};
use unicode_segmentation::UnicodeSegmentation;

/// Only the untouched tail is replaceable by another Whisper revision.
/// Only cancellation or an explicit deletion can remove earlier fragments.
#[derive(Clone, Default)]
pub(in crate::terminal) struct Speech {
    earlier: Vec<Range<usize>>,
    tail: Range<usize>,
    stable: usize,
    previous: Arc<str>,
    // Preserved independently of shorter speculative deletion previews.
    locked: Arc<str>,
}

impl Speech {
    pub(in crate::terminal) fn highlight(&self) -> (usize, usize, usize) {
        (self.tail.start, self.stable, self.tail.end)
    }

    /// Record a manual edit, excluding inserted bytes from voice ownership.
    pub(in crate::terminal) fn edit(&mut self, change: Range<usize>, inserted: usize) {
        if change.is_empty() && inserted == 0 {
            return;
        }
        let shift = |pos: usize| pos - change.len() + inserted;
        if change.end <= self.tail.start {
            self.tail = shift(self.tail.start)..shift(self.tail.end);
            self.stable = shift(self.stable);
        } else if change.start < self.tail.end {
            self.earlier.push(self.tail.clone());
            let end = shift(self.tail.end.max(change.end));
            self.tail = end..end;
            self.stable = end;
            self.locked = Arc::clone(&self.previous);
        }
        if self.earlier.is_empty() {
            return;
        }
        let mut kept = Vec::new();
        for range in self.earlier.drain(..) {
            if range.start < change.start {
                kept.push(range.start..range.end.min(change.start));
            }
            if range.end > change.end {
                kept.push(shift(range.start.max(change.end))..shift(range.end));
            }
        }
        self.earlier = kept;
    }

    /// A decoder may revise an edited word. Resume after the corresponding
    /// Unicode words instead of restoring what the user deleted.
    fn resume_at(&self, text: &str) -> usize {
        let prefix = self.locked.as_ref();
        if prefix.is_empty()
            || text.starts_with(prefix)
                && !text
                    .unicode_word_indices()
                    .any(|(i, w)| i < prefix.len() && prefix.len() < i + w.len())
        {
            return prefix.len();
        }
        text.unicode_word_indices()
            .nth(prefix.unicode_words().count())
            .map_or(text.len(), |(at, _)| at)
    }
}

impl Screen {
    /// Release deleted words from the lock without deleting manual corrections.
    pub(super) fn voice_rewind(&mut self, keep: usize) {
        let Some(speech) = &mut self.edits.speech else {
            return;
        };
        let Some((at, _)) = speech.locked.unicode_word_indices().nth(keep) else {
            return;
        };
        let removed = speech.locked[at..].unicode_words().count();
        speech.locked = Arc::from(speech.locked[..at].trim_end());
        // Only fully speech-owned words are removable. Include punctuation
        // up to the next word, but never trim the space before a correction.
        let end = speech.tail.start;
        let mut right = end;
        let mut cuts = Vec::new();
        for (at, word) in self.input[..end].unicode_word_indices().rev().take(removed) {
            if let Some(r) = speech
                .earlier
                .iter()
                .rev()
                .find(|r| r.start <= at && r.end >= at + word.len())
            {
                let from = r.start + self.input[r.start..at].trim_end().len();
                let until = right.min(r.end);
                let until = if until < end {
                    from + self.input[from..until].trim_end().len()
                } else {
                    until
                };
                cuts.push(from..until);
            }
            right = at;
        }
        for range in cuts {
            self.cursor -= self.cursor.min(range.end).saturating_sub(range.start);
            self.replace_text(range, "");
        }
        self.align_cursor();
    }

    pub(super) fn voice_revision(&mut self, text: &str, stable: usize) {
        if text.is_empty() && self.edits.speech.is_none() {
            return;
        }
        // A partial can arrive between the two spaces of a stop gesture.
        // Keep the actual typed space after the revision until it is paired.
        let tapped = self.voice.tap.filter(|&(at, after)| {
            after == self.cursor
                && at.elapsed().as_millis() <= u128::from(self.voice.settings.double_tap_ms)
                && self.input[..self.cursor].ends_with(' ')
        });
        let mut speech = self.edits.speech.take().unwrap_or_else(|| {
            self.checkpoint(false);
            let anchor = self.cursor - usize::from(tapped.is_some());
            Speech {
                tail: anchor..anchor,
                ..Speech::default()
            }
        });
        let old = speech.tail.clone();
        let offset = speech.resume_at(text);
        let words = text[offset..].trim_start();
        let lead = spacing::separator(&self.input[..old.start], words);
        let new = format!("{lead}{words}");
        let end = old.start + new.len();
        // Preserve a cursor in the middle of the draft. Only a cursor at
        // the live edge follows the growing transcript automatically.
        if self.input[old.clone()] != new {
            if self.cursor >= old.end {
                self.cursor = self.cursor - old.len() + new.len();
            } else if self.cursor > old.start {
                let before = self.input[old.start..self.cursor].graphemes(true).count();
                self.cursor = old.start
                    + new
                        .grapheme_indices(true)
                        .nth(before)
                        .map_or(new.len(), |(i, _)| i);
            }
            self.replace_text(old.clone(), &new);
            self.align_cursor();
            self.column = None;
            if let Some((at, _)) = tapped {
                self.voice.tap = Some((at, self.cursor));
            }
        }
        speech.tail = old.start..end;
        speech.stable = old.start
            + lead.len()
            + stable
                .min(text.len())
                .saturating_sub(text.len() - words.len());
        speech.previous = Arc::from(text);
        self.edits.speech = Some(speech);
    }

    pub(super) fn end_speech(&mut self, discard: bool) {
        let speech = self.edits.speech.take();
        self.edits.end_speech(discard);
        if discard && let Some(speech) = speech {
            for range in speech.earlier.into_iter().chain([speech.tail]).rev() {
                self.cursor -= self.cursor.min(range.end).saturating_sub(range.start);
                self.replace_text(range, "");
            }
            self.align_cursor();
        }
    }
}
