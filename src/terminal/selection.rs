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
        for y in y1..=y2.min(area.height - 1) {
            let info = self
                .copy_rows
                .get(usize::from(y))
                .copied()
                .unwrap_or_default();
            let mut start = if y == y1 { x1 } else { 0 }.max(info.prefix);
            let mut end = if y == y2 {
                x2.min(area.width - 1)
            } else {
                area.width - 1
            };
            if start > end {
                continue;
            }
            let blank = |x| buf[(x, y)].symbol().trim().is_empty();
            if self.select_word && a == b {
                if blank(start) {
                    return;
                }
                while start > info.prefix && !blank(start - 1) {
                    start -= 1;
                }
                while end + 1 < area.width && !blank(end + 1) {
                    end += 1;
                }
            }
            while start <= end && blank(end) {
                if end == 0 {
                    break;
                }
                end -= 1;
            }
            let mut line = String::new();
            let mut skip = 0;
            for x in start..=end {
                let cell = &mut buf[(x, y)];
                cell.set_style(Style::default().reversed());
                if skip > 0 {
                    skip -= 1;
                } else {
                    line.push_str(cell.symbol());
                    skip = cell.symbol().width().saturating_sub(1);
                }
            }
            if y > y1 {
                self.selection.push_str(info.before);
            }
            self.selection.push_str(line.trim_end());
        }
    }
}
