//! Render conversation entries and cache completed rows across animation frames.

// Rust guideline compliant 2026-08-12

use super::{
    markdown,
    theme::{Theme, fit},
};
use ratatui::{
    style::{Style, Stylize},
    text::{Line, Span},
};
use std::{collections::VecDeque, time::Instant};
use unicode_segmentation::UnicodeSegmentation;
use unicode_width::UnicodeWidthStr;

type Row = Line<'static>;

pub(super) fn duration(sec: u64) -> String {
    if sec < 60 {
        format!("{sec}s")
    } else if sec < 3600 {
        format!("{}m {:02}s", sec / 60, sec % 60)
    } else {
        format!("{}h {:02}m", sec / 3600, sec / 60 % 60)
    }
}

pub(super) enum Entry {
    User(String),
    Reply(String),
    Note(String, bool),
    Tool(String, String),
    Done(String, bool),
}
impl Entry {
    pub fn receipt(status: &str, seconds: u64) -> Self {
        if matches!(status, "done" | "idle" | "replied") {
            Self::Done(format!("Worked for {}", duration(seconds)), true)
        } else {
            Self::Done(
                if status == "interrupted" {
                    "Interrupted".into()
                } else {
                    "Stopped".into()
                },
                false,
            )
        }
    }
}

#[derive(Default)]
pub(super) struct Log {
    pub entries: VecDeque<Entry>,
    pub partial: String,
    pub running: Option<(String, String, Instant)>,
    rows: Vec<Row>,
    rendered: usize,
    width: usize,
    expanded: bool,
}
impl From<Vec<Entry>> for Log {
    fn from(entries: Vec<Entry>) -> Self {
        Self {
            entries: entries.into(),
            ..Self::default()
        }
    }
}
impl Log {
    pub fn push(&mut self, e: Entry) {
        self.entries.push_back(e);
        if self.entries.len() > 10000 {
            self.entries.pop_front();
            self.invalidate();
        }
    }
    pub fn close(&mut self) {
        if !self.partial.is_empty() {
            let reply = std::mem::take(&mut self.partial);
            self.push(Entry::Reply(reply));
        }
    }
    pub fn invalidate(&mut self) {
        self.rows.clear();
        self.rendered = 0;
    }
    pub fn rows(&mut self, width: usize, expanded: bool, p: Theme) -> &[Row] {
        if self.width != width || self.expanded != expanded {
            self.invalidate();
            self.width = width;
            self.expanded = expanded;
        }
        for e in self.entries.iter().skip(self.rendered) {
            render(e, width, expanded, p, &mut self.rows);
        }
        self.rendered = self.entries.len();
        &self.rows
    }
}

// Wrap at word boundaries when possible, splitting long tokens only between grapheme clusters.
fn wrap(line: Row, limit: usize) -> Vec<Row> {
    if line.width() <= limit {
        return vec![line];
    }
    let mut out = vec![];
    let mut row = Row::default();
    let mut cells = 0;
    for span in line.spans {
        let style = line.style.patch(span.style);
        for word in span.content.split_word_bounds() {
            let w = word.width();
            if cells > 0 && cells + w > limit && w <= limit {
                out.push(std::mem::take(&mut row));
                cells = 0;
                if word.trim().is_empty() {
                    continue;
                }
            }
            if w <= limit {
                row.push_span(Span::styled(word.to_owned(), style));
                cells += w;
            } else {
                for ch in word.graphemes(true) {
                    if cells + ch.width() > limit {
                        out.push(std::mem::take(&mut row));
                        cells = 0;
                    }
                    row.push_span(Span::styled(ch.to_owned(), style));
                    cells += ch.width();
                }
            }
        }
    }
    if !row.spans.is_empty() {
        out.push(row);
    }
    out
}

pub fn reply(s: &str, width: usize, p: Theme, streaming: bool, out: &mut Vec<Row>) {
    let w = width.saturating_sub(4).max(1);
    let mut first = true;
    out.push(Row::from(" │".fg(p.rule)));
    for line in markdown::render(s, p, w, streaming) {
        for mut row in wrap(line, w) {
            let lead = if first {
                " ├─ "
            } else if row.spans.is_empty() {
                " │"
            } else {
                " │  "
            };
            row.spans.insert(0, lead.fg(p.rule));
            out.push(row);
            first = false;
        }
    }
}
fn render(e: &Entry, width: usize, expanded: bool, p: Theme, out: &mut Vec<Row>) {
    match e {
        Entry::Reply(s) => reply(s, width, p, false, out),
        Entry::User(s) => {
            let mut text = std::borrow::Cow::Borrowed(s.as_str());
            if !expanded && s.contains('@') {
                let spans = crate::images::references(s)
                    .map(|(r, _)| r)
                    .collect::<Vec<_>>();
                for (i, range) in spans.into_iter().enumerate().rev() {
                    text.to_mut()
                        .replace_range(range, &format!("@[Image #{}]", i + 1));
                }
            }
            out.push(Row::default());
            let mut first = true;
            let lines: Vec<_> = text.lines().collect();
            for (i, line) in lines.iter().enumerate() {
                let mut body = (*line).to_owned();
                if !expanded && lines.len() > 12 && i >= 6 && i < lines.len() - 3 {
                    if i != 6 {
                        continue;
                    }
                    body = format!("… {} more lines", lines.len() - 9);
                }
                for mut row in wrap(
                    Row::from(body).bold().fg(p.text),
                    width.saturating_sub(3).max(1),
                ) {
                    row.spans.insert(
                        0,
                        if first {
                            " › ".fg(p.accent).bold()
                        } else {
                            "   ".into()
                        },
                    );
                    row.push_span(" ".repeat(width.saturating_sub(row.width())));
                    row.style = row.style.bg(p.band);
                    out.push(row);
                    first = false;
                }
            }
        }
        Entry::Tool(cmd, output) => {
            out.push(Row::from(" │".fg(p.rule)));
            let (text, status) = output
                .rsplit_once('\n')
                .filter(|(_, tail)| tail.starts_with("[exit ") || tail.starts_with("[killed "))
                .unwrap_or_else(|| {
                    if output.starts_with("[exit ") {
                        ("", output)
                    } else {
                        (output, "")
                    }
                });
            let ok = status.starts_with("[exit 0,");
            let badge = if status.is_empty() {
                String::new()
            } else {
                status.trim_matches(['[', ']']).replace(", ", " · ")
            };
            let space = width.min(110).saturating_sub(7);
            let first = fit(
                cmd.lines().next().unwrap_or_default(),
                space.saturating_sub(badge.width() + 2),
            );
            let pad = space.saturating_sub(first.width() + badge.width());
            out.push(Row::from(vec![
                " ├─ ".fg(p.rule),
                "$ ".fg(p.shell),
                first.fg(p.text),
                " ".repeat(pad).into(),
                badge.fg(if ok { p.dim } else { p.err }),
            ]));
            let lines: Vec<_> = text.lines().collect();
            for (i, line) in lines.iter().enumerate() {
                if !expanded && lines.len() > 6 && i >= 3 && i < lines.len() - 3 {
                    if i == 3 {
                        out.push(
                            Row::from(format!(" │    … {} more lines · ctrl+o", lines.len() - 6))
                                .fg(p.dim),
                        );
                    }
                    continue;
                }
                for mut row in wrap(
                    Row::from((*line).to_owned().fg(p.dim)),
                    width.saturating_sub(6).max(1),
                ) {
                    row.spans.insert(0, " │    ".fg(p.rule));
                    out.push(row);
                }
            }
        }
        Entry::Done(text, ok) => {
            out.push(Row::from(" │".fg(p.rule)));
            out.push(Row::from(vec![
                " ╰─ ".fg(p.rule),
                if *ok {
                    "✓ ".fg(p.ok)
                } else {
                    "× ".fg(p.err)
                },
                text.clone().fg(p.dim),
            ]));
        }
        Entry::Note(s, dim) => {
            for line in s.lines() {
                let style = if *dim {
                    p.dim
                } else if line.starts_with('+') {
                    p.ok
                } else if line.starts_with('-') {
                    p.err
                } else {
                    p.text
                };
                out.extend(wrap(
                    Line::styled(line.to_owned(), Style::default().fg(style)),
                    width,
                ));
            }
        }
    }
}
