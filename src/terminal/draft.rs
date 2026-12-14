//! Render compact attachments and pastes while keeping the original draft intact.

// Rust guideline compliant 2026-08-12

use super::Screen;
use std::{borrow::Cow, ops::Range};

impl Screen {
    fn folds(&self) -> Vec<(Range<usize>, String)> {
        if self.search
            || self.history_search
            || self.expanded
            || self.input.trim_start().starts_with(['!', '/'])
        {
            return vec![];
        }
        let mut spans = vec![];
        for (n, body) in self.pastes.iter().enumerate() {
            for (i, _) in self.input.match_indices(body) {
                spans.push((
                    i..i + body.len(),
                    format!("[Pasted text #{} +{} lines]", n + 1, body.lines().count()),
                ))
            }
        }
        if self.input.contains('@') {
            for (n, (range, _)) in crate::images::references(&self.input).enumerate() {
                spans.push((range, format!("@[Image #{}]", n + 1)))
            }
        }
        spans.sort_by_key(|(r, _)| (r.start, std::cmp::Reverse(r.end)));
        let mut end = 0;
        spans.retain(|(r, _)| {
            if r.start < end {
                false
            } else {
                end = r.end;
                true
            }
        });
        spans
    }

    pub(super) fn edge(&self, pos: usize, right: bool) -> usize {
        self.folds()
            .into_iter()
            .find(|(r, _)| r.start < pos && pos < r.end)
            .map_or(pos, |(r, _)| if right { r.end } else { r.start })
    }

    pub(super) fn display_draft(&self) -> (Cow<'_, str>, usize) {
        let mut text = Cow::Borrowed(self.input.as_str());
        let mut cursor = self.cursor;
        for (range, label) in self.folds().into_iter().rev() {
            if self.cursor >= range.end {
                cursor = cursor - range.len() + label.len()
            } else if self.cursor > range.start {
                cursor = range.start
            }
            text.to_mut().replace_range(range, &label);
        }
        (text, cursor)
    }

    pub(super) fn restore_queue(&mut self) {
        let mut restored = Vec::new();
        for input in self.queued.lines().drain(..) {
            self.drops.extend(input.drops);
            restored.push(input.text);
        }
        if restored.is_empty() {
            return;
        }
        if !self.input.is_empty() && !self.search {
            restored.push(std::mem::take(&mut self.input))
        }
        if self.search {
            self.search = false;
            self.input = std::mem::take(&mut self.draft);
            if !self.input.is_empty() {
                restored.push(std::mem::take(&mut self.input))
            }
        }
        self.history_search = false;
        self.set_input(restored.join("\n"));
        self.index = None;
    }
}
