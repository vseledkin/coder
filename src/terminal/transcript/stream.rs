//! Keep stable reply rows, including the copy boundaries and hyperlink targets.

// Rust guideline compliant 2026-08-12

use super::{Row, Rows, Theme, append_lines, markdown};
use ratatui::style::Stylize;

// Only the append API can mutate a live reply. Replacing or taking it also
// discards its cache, even if the replacement has exactly the same length.
#[derive(Default)]
pub(in crate::terminal) struct Reply {
    text: String,
    key: Option<(usize, Theme, usize)>,
    rows: Rows,
    stable_bytes: usize,
    stable_rows: usize,
    #[cfg(test)]
    parsed: usize,
}

impl From<&str> for Reply {
    fn from(text: &str) -> Self {
        Self {
            text: text.to_owned(),
            ..Default::default()
        }
    }
}

impl Reply {
    pub fn is_empty(&self) -> bool {
        self.text.is_empty()
    }

    pub fn push_str(&mut self, delta: &str) {
        self.text.push_str(delta);
    }

    pub(super) fn take(&mut self) -> String {
        std::mem::take(self).text
    }

    pub fn rows(&self) -> &Rows {
        &self.rows
    }

    pub fn layout(&mut self, width: usize, theme: Theme) -> &Rows {
        let key = (width, theme, self.text.len());
        if self.key == Some(key) {
            return &self.rows;
        }
        if !matches!(self.key, Some((w, p, _)) if (w, p) == (width, theme)) {
            self.stable_bytes = 0;
            self.rows = Rows::default();
            self.rows.part(Row::from(" │".fg(theme.rule)), 2, "\n");
            self.stable_rows = 1;
        }
        self.rows.lines.truncate(self.stable_rows);
        self.rows.copy.truncate(self.stable_rows);
        let w = width.saturating_sub(4).max(1);
        let mut tail = &self.text[self.stable_bytes..];
        while !tail.is_empty() {
            // A blank line closes a single prose line or ATX heading. Never
            // split lists, tables, fences, HTML, or possible reference links:
            // later definitions can change an earlier link's meaning.
            let block = tail.split_once("\n\n").filter(|(line, _)| {
                (line.starts_with(char::is_alphabetic) || line.starts_with('#'))
                    && !line.contains(['[', '\r', '\n'])
            });
            let raw = block.map_or(tail, |(line, _)| line);
            let lines = markdown::render(raw, theme, w, true);
            #[cfg(test)]
            {
                self.parsed += raw.len();
            }
            if !lines.is_empty() {
                let first = self.rows.lines.len() == 1;
                if !first {
                    self.rows.part(Row::from(" │".fg(theme.rule)), 4, "\n");
                }
                append_lines(lines, w, theme, first, &mut self.rows);
            }
            let Some((_, rest)) = block else { break };
            tail = rest;
            self.stable_bytes = self.text.len() - rest.len();
            self.stable_rows = self.rows.lines.len();
        }
        self.key = Some(key);
        &self.rows
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::terminal::transcript::reply;

    fn compare(stream: &mut Reply, width: usize, theme: Theme) {
        let mut expected = Rows::default();
        reply(&stream.text, width, theme, true, &mut expected);
        stream.layout(width, theme);
        let actual = &stream.rows;
        assert_eq!(actual.lines, expected.lines, "text: {:?}", stream.text);
        assert_eq!(actual.copy, expected.copy, "text: {:?}", stream.text);
    }

    #[test]
    fn cached_stream_matches_whole_markdown_at_every_prefix() {
        let theme = Theme::new("dark");
        for text in [
            "# One\n\nTwo **bold** words.\n\nMore 文字 and https://example.com/test?q=1\n\nNext.",
            "One\\\n\nEnd\n\n```rust\n\nfn main() {}\n```\n\nNext",
            "Title  \n\nMeet *team* and `code`\n\n# Bold\n\nNext",
            "Read [url][ref]\n\n[ref]: https://example.org\n\nEnd",
            "Intro\n\nSee [reference][key].\n\n[key]: https://example.org/\n\nEnd",
            "Intro\n\n```rust\nlet x = 1;\n\nlet y = 2;\n```\n\n- list\n\n  more\n\n- end",
            "Heading\n====\n\n> quote\n\nline\n\n# title\n\n|a|b|\n|---|---|\n|x|y|",
            "##\n\nTest  \n\n# Empty\n\n\n<hr>\n\n[link](https://example.org)",
            "One\n\n###\n\nTwo\n\n<pre>\n\nThree\n\n</pre>\n\n___",
        ] {
            let mut stream = Reply::default();
            for c in text.chars() {
                stream.push_str(&c.to_string());
                compare(&mut stream, 23, theme);
            }
            compare(&mut stream, 12, theme);
            compare(&mut stream, 12, Theme::new("light"));
        }
    }

    #[test]
    fn unchanged_frames_reuse_rows_and_appends_reparse_only_the_open_tail() {
        let mut stream = Reply::default();
        let mut rows = Vec::new();
        for (append, width, color) in [
            ("One\n\nA", 23, "dark"),
            ("", 23, "dark"),
            ("B", 23, "dark"),
            ("\n\nC", 23, "dark"),
            ("", 20, "dark"),
            ("", 20, "light"),
            ("", 20, "light"),
            ("D", 20, "light"),
        ] {
            stream.push_str(append);
            let before = stream.parsed;
            compare(&mut stream, width, Theme::new(color));
            rows.push([
                stream.text.len(),
                stream.stable_bytes,
                stream.parsed - before,
                stream.rows.lines.len(),
            ]);
        }
        let old = stream.take();
        stream.push_str(&"x".repeat(old.len()));
        compare(&mut stream, 20, Theme::new("light"));
        rows.push([
            stream.text.len(),
            stream.stable_bytes,
            stream.parsed,
            stream.rows.lines.len(),
        ]);
        crate::receipts::observe("streamCache.json", &rows);
    }
}
