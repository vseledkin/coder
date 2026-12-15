//! Highlight and copy terminal cells, omitting thread lines and visual wraps.

// Rust guideline compliant 2026-08-12

use super::Screen;
use ratatui::{Frame, style::Style};
use unicode_width::UnicodeWidthStr;

impl Screen {
    pub(super) fn highlight_selection(&mut self, f: &mut Frame<'_>) {
        self.selection.clear();
        let Some((a, b)) = self.drag else {
            return;
        };
        if a == b && !self.select_word {
            return;
        }
        let ((y1, x1), (y2, x2)) = (a.min(b), a.max(b));
        let area = f.area();
        let buf = f.buffer_mut();
        let mut glyphs = Vec::new();
        for y in y1..=y2.min(area.height - 1) {
            let info = self
                .copy_rows
                .get(usize::from(y))
                .copied()
                .unwrap_or_default();
            let start = if y == y1 { x1 } else { 0 }.max(info.prefix);
            let end = if y == y2 {
                x2.min(area.width - 1)
            } else {
                area.width - 1
            };
            if start > end {
                continue;
            }
            // The trailing cells of a wide glyph look like spaces in the
            // frame. Hit-test whole glyphs before trimming or expanding.
            glyphs.clear();
            let mut x = info.prefix;
            while x < area.width {
                let width = u16::try_from(buf[(x, y)].symbol().width()).unwrap_or(u16::MAX);
                let next = x.saturating_add(width.max(1)).min(area.width);
                glyphs.push(x..next);
                x = next;
            }
            let mut first = glyphs.partition_point(|g| g.end <= start);
            let mut last = glyphs.partition_point(|g| g.start <= end);
            let symbol = |i: usize| buf[(glyphs[i].start, y)].symbol();
            if self.select_word && a == b {
                // Include path and URL punctuation, excluding delimiters
                // like quotes, parentheses and commas around the token.
                let word = |i| {
                    symbol(i).starts_with(|c: char| c.is_alphanumeric() || "_./~:@%+=-".contains(c))
                };
                if !word(first) {
                    return;
                }
                while first > 0 && word(first - 1) {
                    first -= 1;
                }
                while last < glyphs.len() && word(last) {
                    last += 1;
                }
            }
            while first < last && symbol(last - 1).trim().is_empty() {
                last -= 1;
            }
            if y > y1 {
                self.selection.push_str(info.before);
            }
            for glyph in &glyphs[first..last] {
                self.selection.push_str(buf[(glyph.start, y)].symbol());
                for x in glyph.clone() {
                    buf[(x, y)].set_style(Style::default().reversed());
                }
            }
        }
    }
}
