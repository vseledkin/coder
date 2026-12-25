//! Track display-only paste numbers separately from the raw text sent to the model.

// Rust guideline compliant 2026-08-12

use super::Screen;
use crossterm::event::KeyCode;
use std::{collections::HashMap, ops::Range};

#[derive(Clone)]
pub(super) struct Mark {
    pub(super) range: Range<usize>,
    pub(super) number: usize,
}

impl Mark {
    pub(super) fn shift(mut self, offset: usize) -> Self {
        self.range.start += offset;
        self.range.end += offset;
        self
    }
}

#[derive(Default)]
pub(super) struct Labels {
    next: usize,
    // First number assigned to each distinct body, for restored plain text.
    defaults: Vec<usize>,
    history: HashMap<usize, Vec<Mark>>,
    pub(super) cut: Vec<Mark>,
}

impl Labels {
    pub(super) fn clear_history(&mut self) {
        self.history.clear();
    }
}

impl Screen {
    /// Each insertion gets a fresh number, even when its body is already known.
    /// Only one copy of the body is needed for command classification and recall.
    pub(super) fn register_paste(&mut self, range: Range<usize>) {
        let text = &self.input[range.clone()];
        self.labels.next += 1;
        if !self.pastes.iter().any(|body| body == text) {
            self.pastes.push(text.to_owned());
            self.labels.defaults.push(self.labels.next);
        }
        let index = self
            .edits
            .marks
            .partition_point(|mark| mark.range.start < range.start);
        self.edits.marks.insert(
            index,
            Mark {
                range,
                number: self.labels.next,
            },
        );
    }

    pub(super) fn paste_spans(&self) -> Vec<(Range<usize>, String)> {
        let mut spans = Vec::new();
        let mut add = |range: Range<usize>, number| {
            let lines = self.input[range.clone()]
                .trim_end_matches('\n')
                .matches('\n')
                .count()
                + 1;
            spans.push((range, format!("[Pasted text #{number} +{lines} lines]")));
        };
        // Search only unmarked text for recalls and yanks. Matching the
        // entire draft could mistake a typed prefix for part of a paste.
        let mut start = 0;
        for mark in &self.edits.marks {
            if start < mark.range.start {
                self.recovered_pastes(start..mark.range.start, &mut add);
            }
            add(mark.range.clone(), mark.number);
            start = mark.range.end;
        }
        if start < self.input.len() {
            self.recovered_pastes(start..self.input.len(), &mut add);
        }
        spans
    }

    fn recovered_pastes(&self, range: Range<usize>, add: &mut impl FnMut(Range<usize>, usize)) {
        for (body, &number) in self.pastes.iter().zip(&self.labels.defaults) {
            for (i, _) in self.input[range.clone()].match_indices(body) {
                let at = range.start + i;
                add(at..at + body.len(), number);
            }
        }
    }

    pub(super) fn reset_pastes(&mut self) {
        self.voice_detach();
        self.pastes
            .retain(|body| self.input.contains(body.as_str()));
        self.labels = Labels {
            next: self.pastes.len(),
            defaults: (1..=self.pastes.len()).collect(),
            ..Default::default()
        };
        let mut marks = std::mem::take(&mut self.edits.marks);
        self.edits = Default::default();
        // Only the visible draft follows a session change. Renumber its
        // occurrences so the next paste cannot reuse an existing label.
        for (i, mark) in marks.iter_mut().enumerate() {
            mark.number = i + 1;
        }
        self.labels.next = self.labels.next.max(marks.len());
        self.edits.marks = marks;
    }

    pub(super) fn remember_marks(&mut self) {
        if !self.edits.marks.is_empty() {
            self.labels
                .history
                .insert(self.history.len(), self.edits.marks.clone());
        }
    }

    pub(super) fn restore_marks(&mut self, index: usize) {
        if let Some(marks) = self.labels.history.get(&index) {
            self.edits.marks.clone_from(marks);
        }
    }

    // Insertions before a mark move it, edits through it unfold the body.
    // Undo snapshots restore the original marks along with the original text.
    fn move_marks(&mut self, range: &Range<usize>, inserted: usize) {
        if let Some(speech) = &mut self.edits.speech {
            speech.edit(range.clone(), inserted);
        }
        self.edits.marks.retain_mut(|mark| {
            if mark.range.end <= range.start {
                return true;
            }
            if mark.range.start < range.end {
                return false;
            }
            mark.range.start = mark.range.start - range.len() + inserted;
            mark.range.end = mark.range.end - range.len() + inserted;
            true
        });
    }

    pub(super) fn replace_text(&mut self, range: Range<usize>, value: &str) {
        self.move_marks(&range, value.len());
        self.input.replace_range(range, value);
    }

    pub(super) fn cut_text(&mut self, range: Range<usize>) -> String {
        self.labels.cut.clear();
        for mark in &self.edits.marks {
            if range.start <= mark.range.start && mark.range.end <= range.end {
                self.labels.cut.push(Mark {
                    range: mark.range.start - range.start..mark.range.end - range.start,
                    number: mark.number,
                });
            }
        }
        self.move_marks(&range, 0);
        self.input.drain(range).collect()
    }

    pub(super) fn cut_word(&mut self, to: usize, key: KeyCode, last_cut: Option<KeyCode>) {
        if to == self.cursor {
            return;
        }
        let backwards = to < self.cursor;
        let range = self.cursor.min(to)..self.cursor.max(to);
        self.cursor = range.start;
        self.vi.linewise = false;
        self.edits.last_cut = Some(key);
        if last_cut != Some(key) {
            self.killed = self.cut_text(range);
            return;
        }
        // Adjacent cuts form one yank in the original draft order.
        let mut head = std::mem::take(&mut self.labels.cut);
        let mut tail = self.cut_text(range);
        if backwards {
            std::mem::swap(&mut self.killed, &mut tail);
            std::mem::swap(&mut head, &mut self.labels.cut);
        }
        head.extend(
            self.labels
                .cut
                .drain(..)
                .map(|m| m.shift(self.killed.len())),
        );
        self.labels.cut = head;
        self.killed.push_str(&tail);
    }

    pub(super) fn yank_text(&mut self) {
        let start = self.cursor;
        self.insert(&self.killed.clone());
        for mark in &self.labels.cut {
            let mut mark = mark.clone().shift(start);
            if self.edits.marks.iter().any(|m| m.number == mark.number) {
                self.labels.next += 1;
                mark.number = self.labels.next;
            }
            self.edits.marks.push(mark);
        }
        self.edits.marks.sort_by_key(|mark| mark.range.start);
    }
}
