//! Highlight and copy terminal cells, omitting thread lines and visual wraps.

// Rust guideline compliant 2026-08-12

use super::{Screen, Theme};
use ratatui::{Frame, layout::Rect, style::Style};
use unicode_segmentation::UnicodeSegmentation;
use unicode_width::UnicodeWidthStr;

/// Mark occurrences in a visible row without disturbing the surrounding styles.
pub(super) fn highlight_matches(
    f: &mut Frame<'_>,
    row: u16,
    text: &str,
    needle: &str,
    current: Option<usize>,
    theme: Theme,
) {
    // Lowercasing can change byte lengths. Map the match back to
    // complete original glyphs, including combining marks and wide cells.
    let folded = text.to_lowercase();
    let mut hits = folded.match_indices(needle).enumerate().peekable();
    let mut offset = 0;
    let mut x = 0;
    for glyph in text.graphemes(true) {
        let Some(&(index, (at, _))) = hits.peek() else {
            break;
        };
        let end = offset
            + glyph
                .chars()
                .flat_map(char::to_lowercase)
                .map(char::len_utf8)
                .sum::<usize>();
        let width = glyph.width() as u16;
        if at < end {
            let style = if Some(index) == current {
                Style::default().fg(theme.band).bg(theme.accent).bold()
            } else {
                Style::default().fg(theme.accent).bg(theme.band)
            };
            f.buffer_mut()
                .set_style(Rect::new(x, row, width, 1), style.underlined());
            while hits
                .peek()
                .is_some_and(|(_, (start, _))| start + needle.len() <= end)
            {
                hits.next();
            }
        }
        x = x.saturating_add(width);
        offset = end;
    }
}

impl Screen {
    fn link_at(&self, (y, x): (u16, u16)) -> Option<&std::sync::Arc<str>> {
        self.copy_rows
            .get(usize::from(y))?
            .links
            .iter()
            .find(|link| link.cells.contains(&usize::from(x)))
            .map(|link| &link.url)
    }

    pub(super) fn press_link(&mut self, at: (u16, u16)) {
        self.pressed_link = if self.mouse && !self.select_word {
            self.link_at(at).cloned()
        } else {
            None
        };
    }

    /// Recheck both the position and destination: a stream can move between events.
    pub(super) fn release_link(&mut self, at: (u16, u16)) -> Option<std::sync::Arc<str>> {
        let url = self.pressed_link.take()?;
        (self.mouse && self.drag == Some((at, at)) && self.link_at(at) == Some(&url)).then_some(url)
    }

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
            let (prefix, before) = self
                .copy_rows
                .get(usize::from(y))
                .map(|info| (info.prefix, info.before))
                .unwrap_or((0, "\n"));
            let start = if y == y1 { x1 } else { 0 }.max(prefix);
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
            let mut x = prefix;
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
                self.selection.push_str(before);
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
