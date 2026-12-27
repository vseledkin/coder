//! Render compact attachments and pastes while keeping the original draft intact.

// Rust guideline compliant 2026-08-12

use super::Screen;
use std::{borrow::Cow, ops::Range};

impl Screen {
    pub(super) fn paste_clipboard(&mut self, bytes: Vec<u8>) {
        self.checkpoint(false);
        self.next_clipboard = self.next_clipboard.max(
            crate::images::numbered_references(&self.input)
                .last()
                .map_or(0, |(n, ..)| n),
        );
        let marker = loop {
            self.next_clipboard += 1;
            let candidate = format!("[Image #{}]", self.next_clipboard);
            if !self.input.contains(&candidate) && !self.drops.images.contains_key(&candidate) {
                break candidate;
            }
        };
        self.insert(&marker);
        self.insert(" ");
        self.drops.images.insert(marker, bytes);
    }

    pub(super) fn folds(&self) -> Vec<(Range<usize>, String)> {
        if self.prompt().is_some() || self.expanded || self.command_draft() {
            return vec![];
        }
        let mut spans = self.paste_spans();
        if !self.drops.is_empty() {
            for m in self.drops.output_markers(&self.input) {
                spans.push((m.range(), m.as_str().to_owned()));
            }
            for m in crate::images::markers(&self.input) {
                if self.drops.images.contains_key(m.as_str()) {
                    spans.push((m.range(), m.as_str().to_owned()));
                }
            }
        }
        if self.input.contains('@') {
            for (n, range, _) in crate::images::numbered_references(&self.input) {
                spans.push((range, format!("@[Image #{n}]")))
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
        let spaces = self.voice.space_preview();
        if !spaces.is_empty() {
            text.to_mut().insert_str(cursor, spaces);
            cursor += spaces.len();
        }
        (text, cursor)
    }

    pub(super) fn restore_queue(&mut self) -> usize {
        let restored = std::mem::take(&mut *self.queued.lines());
        let count = restored.len();
        if count == 0 {
            return 0;
        }
        self.close_prompt();
        // Skip every literal already in the restored queue or unfinished draft.
        let reserved: std::collections::HashSet<_> = restored
            .iter()
            .map(|item| item.text.as_str())
            .chain([self.input.as_str()])
            .flat_map(crate::images::Drops::output_labels)
            .map(str::to_owned)
            .collect();
        let mut next = 0;
        let mut text = String::new();
        let mut marks = Vec::new();
        for (i, input) in restored.into_iter().enumerate() {
            if i > 0 {
                text.push_str("\n\n");
            }
            let shell = input.shell_output();
            self.drops.extend(input.drops);
            if shell {
                let marker = loop {
                    next += 1;
                    let label = format!("[Command output #{next}]");
                    if !reserved.contains(&label) && !self.drops.outputs.contains_key(&label) {
                        break label;
                    }
                };
                text.push_str(&marker);
                self.drops.outputs.insert(marker, input.text);
            } else {
                marks.extend(input.marks.into_iter().map(|mark| mark.shift(text.len())));
                text.push_str(&input.text);
            }
        }
        let cursor = text.len();
        if !self.input.trim().is_empty() {
            text.push_str("\n\n");
            marks.extend(
                self.edits
                    .marks
                    .drain(..)
                    .map(|mark| mark.shift(text.len())),
            );
            text.push_str(&self.input);
        }
        self.set_input(text);
        self.edits.marks = marks;
        self.cursor = cursor;
        self.index = None;
        count
    }
}

impl Screen {
    /// Folded pastes and image references each occupy one editing position.
    pub(super) fn line_at(&self, at: usize) -> Range<usize> {
        let spans = self.folds();
        let mut start = 0;
        let mut end = self.input.len();
        let mut offset = 0;
        for (span, _) in spans.into_iter().chain([(end..end, String::new())]) {
            let until = span.start.min(at);
            if offset < until
                && let Some(i) = self.input[offset..until].rfind('\n')
            {
                start = offset + i + 1;
            }
            let from = offset.max(at);
            if from < span.start
                && let Some(i) = self.input[from..span.start].find('\n')
            {
                end = from + i;
                break;
            }
            offset = span.end;
        }
        start..end
    }

    pub(super) fn vertical(&mut self, up: bool) {
        use unicode_segmentation::UnicodeSegmentation;
        let row = self.line_at(self.cursor);
        let at = if up {
            row.start.checked_sub(1)
        } else {
            (row.end < self.input.len()).then_some(row.end + 1)
        };
        let Some(at) = at else {
            if self.prompt().is_none() {
                self.history(up);
            }
            return;
        };
        let next = self.line_at(at);
        let spans = self.folds();
        let input = self.input.as_str();
        let positions = |line: Range<usize>| {
            let mut pos = line.start;
            let rows = line.clone();
            let mut folds = spans
                .iter()
                .filter(move |(r, _)| rows.contains(&r.start))
                .peekable();
            std::iter::from_fn(move || {
                if pos > line.end {
                    return None;
                }
                let here = pos;
                pos = if pos == line.end {
                    pos + 1
                } else if let Some((range, _)) = folds.next_if(|(r, _)| r.start == pos) {
                    range.end
                } else {
                    pos + input[pos..line.end].graphemes(true).next()?.len()
                };
                Some(here)
            })
        };
        let column = self
            .column
            .unwrap_or_else(|| positions(row).take_while(|&i| i < self.cursor).count());
        let new = positions(next.clone()).nth(column).unwrap_or(next.end);
        self.column = Some(column);
        self.cursor = new;
    }
}
