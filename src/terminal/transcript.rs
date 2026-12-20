//! Render conversation entries and cache completed rows across animation frames.

// Rust guideline compliant 2026-08-12

mod commands;
mod stream;
pub(super) use commands::Step;

use super::{markdown, theme::Theme};
use ratatui::{
    style::{Style, Stylize},
    text::{Line, Span},
};
use std::collections::VecDeque;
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
    Attachments(Vec<String>),
    Reply(String),
    Note(String, bool),
    Branch(String, bool),
    Summary(String),
    Commands(Vec<Step>),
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

/// Mouse targets and copy boundaries for one physical row.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct CopyText {
    pub prefix: u16,
    pub links: Vec<markdown::Link>,
    pub before: &'static str,
}

impl Default for CopyText {
    fn default() -> Self {
        Self {
            prefix: 0,
            links: Vec::new(),
            before: "\n",
        }
    }
}

#[derive(Default)]
pub(super) struct Rows {
    pub lines: Vec<Row>,
    pub copy: Vec<CopyText>,
}

impl Rows {
    fn push(&mut self, row: Row) {
        self.part(row, 0, "\n");
    }

    fn part(&mut self, row: Row, prefix: u16, before: &'static str) {
        self.lines.push(row);
        self.copy.push(CopyText {
            prefix,
            before,
            links: Vec::new(),
        });
    }
}

#[derive(Default)]
pub(super) struct Log {
    pub entries: VecDeque<(u64, Entry)>,
    // Reserve an ID for the live reply before notices can be inserted ahead
    // of it. Only closing the reply transfers that ID to a cached entry.
    pub live_id: u64,
    last_id: u64,
    pub partial: stream::Reply,
    // Sorted positions owned by the current attempt. Notices and manual
    // commands can arrive between two responses and survive a retry.
    pending: Vec<usize>,
    active_step: Option<usize>,
    foreground_step: Option<usize>,
    height: usize,
    pub rows: Rows,
    pub starts: Vec<usize>,
    pub marks: Vec<usize>,
    rendered: usize,
    width: usize,
    expanded: bool,
}
impl From<Vec<Entry>> for Log {
    fn from(entries: Vec<Entry>) -> Self {
        let mut log = Self::default();
        for item in entries {
            match item {
                Entry::Commands(steps) => {
                    for step in steps {
                        log.add_step(step);
                    }
                }
                item => log.push(item),
            }
        }
        log
    }
}
impl Log {
    fn fresh_id(&mut self) -> u64 {
        self.last_id += 1;
        self.last_id
    }

    pub fn push(&mut self, e: Entry) {
        let id = self.fresh_id();
        self.push_with_id(id, e);
    }

    fn push_with_id(&mut self, id: u64, e: Entry) {
        self.entries.push_back((id, e));
        if self.entries.len() > 10000 {
            self.entries.pop_front();
            self.pending.retain_mut(|i| {
                let keep = *i != 0;
                *i = i.saturating_sub(1);
                keep
            });
            self.active_step = self.active_step.and_then(|i| i.checked_sub(1));
            self.foreground_step = self.foreground_step.and_then(|i| i.checked_sub(1));
            self.invalidate();
        }
    }
    pub fn close(&mut self) {
        if !self.partial.is_empty() {
            let reply = self.partial.take();
            self.push_with_id(self.live_id, Entry::Reply(reply));
            self.live_id = self.fresh_id();
            self.pending.push(self.entries.len() - 1);
        }
    }
    pub fn stream_entry(&mut self, entry: Entry) {
        self.push(entry);
        self.pending.push(self.entries.len() - 1);
    }
    pub fn commit(&mut self) {
        self.pending.clear();
    }
    pub fn rollback(&mut self) -> usize {
        self.live_id = self.fresh_id();
        let mut chars = self.partial.take().chars().count();
        if self.pending.is_empty() {
            return chars;
        }
        for i in [&mut self.active_step, &mut self.foreground_step]
            .into_iter()
            .flatten()
        {
            *i -= self.pending.partition_point(|&p| p < *i);
        }
        let mut removed = self.pending.iter().copied().peekable();
        let mut index = 0;
        self.entries.retain(|(_, entry)| {
            let discard = removed.next_if_eq(&index).is_some();
            index += 1;
            if discard && let Entry::Reply(text) = entry {
                chars += text.chars().count();
            }
            !discard
        });
        self.commit();
        self.invalidate();
        chars
    }
    pub fn invalidate(&mut self) {
        self.rows.lines.clear();
        self.rows.copy.clear();
        self.starts.clear();
        self.marks.clear();
        self.rendered = 0;
    }
    pub fn layout(&mut self, width: usize, height: usize, expanded: bool, p: Theme) {
        if self.width != width || self.height != height || self.expanded != expanded {
            self.height = height;
            self.invalidate();
            self.width = width;
            self.expanded = expanded;
        }
        for (_, e) in self.entries.iter().skip(self.rendered) {
            self.starts.push(self.rows.lines.len());
            if matches!(e, Entry::User(_)) {
                self.marks.push(self.rows.lines.len() + 1);
            }
            render(e, width, height, expanded, p, &mut self.rows);
        }
        self.rendered = self.entries.len();
    }
}

fn cjk(c: char) -> bool {
    matches!(c,
        '\u{2e80}'..='\u{31ff}' | '\u{3400}'..='\u{9fff}' |
        '\u{ac00}'..='\u{d7af}' | '\u{f900}'..='\u{faff}' |
        '\u{20000}'..='\u{323af}'
    )
}

/// Preserve style boundaries while keeping opening punctuation with the
/// following word and closing punctuation with the preceding one.
pub(super) fn wrap(line: Row, limit: usize) -> Vec<(Row, &'static str)> {
    let mut out = vec![];
    wrap_each(line, limit, |row, before, _| out.push((row, before)));
    out
}

/// Track source columns, including whitespace discarded at a soft wrap.
fn wrap_each(line: Row, limit: usize, mut emit: impl FnMut(Row, &'static str, usize)) {
    let mut start = 0;
    const OPEN: &str = "$（「『【《〈〔［｛“‘";
    const CLOSE: &str = "，。、；：！？）」』】》〉〕］｝”’…—·％";
    let mut before = "\n";
    if line.width() <= limit {
        return emit(line, before, start);
    }
    let mut pieces = Vec::new();
    for span in &line.spans {
        for word in span.content.split_word_bounds() {
            // Unicode word boundaries can group an entire run of kana.
            // A CJK line can also break between its grapheme clusters.
            if word.starts_with(cjk) {
                pieces.extend(word.graphemes(true).map(|g| (g, &span.style)));
            } else {
                pieces.push((word, &span.style));
            }
        }
    }

    let mut row = Row::default();
    let mut cells = 0;
    for group in pieces.chunk_by(|(left, _), (right, _)| {
        left.ends_with(|c: char| OPEN.contains(c)) || right.starts_with(|c: char| CLOSE.contains(c))
    }) {
        let width: usize = group.iter().map(|(s, _)| s.width()).sum();
        if cells > 0 && cells + width > limit && width <= limit {
            let blank = group.iter().all(|(text, _)| text.trim().is_empty());
            let space = blank
                || row
                    .spans
                    .last()
                    .is_some_and(|s| s.content.ends_with(char::is_whitespace));
            emit(std::mem::take(&mut row), before, start);
            start += cells;
            before = if space { " " } else { "" };
            cells = 0;
            if blank {
                start += width;
                continue;
            }
        }
        if width <= limit {
            cells += width;
        }
        for &(word, style) in group {
            let style = line.style.patch(*style);
            if width <= limit {
                row.push_span(Span::styled(word.to_owned(), style));
            } else {
                for ch in word.graphemes(true) {
                    if cells > 0 && cells + ch.width() > limit {
                        let space = row
                            .spans
                            .last()
                            .is_some_and(|s| s.content.ends_with(char::is_whitespace));
                        emit(std::mem::take(&mut row), before, start);
                        start += cells;
                        before = if space { " " } else { "" };
                        cells = 0;
                    }
                    row.push_span(Span::styled(ch.to_owned(), style));
                    cells += ch.width();
                }
            }
        }
    }
    if !row.spans.is_empty() {
        emit(row, before, start);
    }
}

pub fn reply(s: &str, width: usize, p: Theme, streaming: bool, out: &mut Rows) {
    let w = width.saturating_sub(4).max(1);
    out.part(Row::from(" │".fg(p.rule)), 2, "\n");
    append_lines(markdown::render(s, p, w, streaming), w, p, true, out);
}

fn append_lines(
    lines: impl IntoIterator<Item = markdown::RichLine>,
    w: usize,
    p: Theme,
    mut first: bool,
    out: &mut Rows,
) {
    for line in lines {
        wrap_each(line.row, w, |mut row, before, start| {
            let lead = if first {
                " ├─ "
            } else if row.spans.is_empty() {
                " │"
            } else {
                " │  "
            };
            let mut info = CopyText {
                prefix: 4,
                before,
                links: Vec::new(),
            };
            if !line.links.is_empty() {
                let end = start + row.width();
                let i = line.links.partition_point(|l| l.cells.end <= start);
                for link in line.links[i..].iter().take_while(|l| l.cells.start < end) {
                    info.links.push(markdown::Link {
                        cells: 4 + link.cells.start.saturating_sub(start)
                            ..4 + link.cells.end.min(end) - start,
                        url: std::sync::Arc::clone(&link.url),
                    });
                }
            }
            row.spans.insert(0, lead.fg(p.rule));
            out.lines.push(row);
            out.copy.push(info);
            first = false;
        });
    }
}
fn render(e: &Entry, width: usize, height: usize, expanded: bool, p: Theme, out: &mut Rows) {
    match e {
        Entry::Reply(s) => reply(s, width, p, false, out),
        Entry::User(s) => {
            let mut text = std::borrow::Cow::Borrowed(s.as_str());
            if !expanded && s.contains('@') {
                let spans = crate::images::numbered_references(s)
                    .map(|(n, r, _)| (n, r))
                    .collect::<Vec<_>>();
                for (n, range) in spans.into_iter().rev() {
                    text.to_mut()
                        .replace_range(range, &format!("@[Image #{n}]"));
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
                for (mut row, before) in wrap(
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
                    out.part(row, 3, before);
                    first = false;
                }
            }
        }
        Entry::Attachments(labels) => {
            for label in labels {
                let label = super::clean(label)
                    .replace('\n', "\\n")
                    .replace('\t', "\\t");
                for (i, (mut row, before)) in
                    wrap(Row::from(label).fg(p.dim), width.saturating_sub(6).max(1))
                        .into_iter()
                        .enumerate()
                {
                    row.spans.insert(
                        0,
                        if i == 0 {
                            "   ⎿  ".fg(p.dim)
                        } else {
                            "      ".into()
                        },
                    );
                    row.push_span(" ".repeat(width.saturating_sub(row.width())));
                    row.style = row.style.bg(p.band);
                    out.part(row, 6, before);
                }
            }
        }
        Entry::Summary(text) => {
            let mut lines = text.lines();
            if let Some(title) = lines.next() {
                // The diamond belongs to the gutter, not the copied title.
                let start = out.copy.len();
                append_lines(
                    [Row::from(title.to_owned().fg(p.dim)).into()],
                    width.saturating_sub(6).max(1),
                    p,
                    true,
                    out,
                );
                if let Some(row) = out.lines.get_mut(start) {
                    row.spans.insert(1, "◇ ".fg(p.dim));
                    out.copy[start].prefix = 6;
                }
                append_lines(
                    lines.map(|line| Row::from(line.to_owned().fg(p.dim)).into()),
                    width.saturating_sub(4).max(1),
                    p,
                    false,
                    out,
                );
            }
        }
        Entry::Commands(steps) => commands::render(steps, width, height, expanded, p, out),
        Entry::Done(text, ok) => {
            out.part(Row::from(" │".fg(p.rule)), 2, "\n");
            let mark = if *ok {
                "✓ ".fg(p.ok)
            } else {
                "× ".fg(p.err)
            };
            wrap_each(
                Row::from(text.clone().fg(p.dim)),
                width.saturating_sub(6).max(1),
                |mut row, before, start| {
                    if start == 0 {
                        row.spans.insert(0, mark.clone());
                        row.spans.insert(0, " ╰─ ".fg(p.rule));
                    } else {
                        row.spans.insert(0, "      ".into());
                    }
                    out.part(row, 6, before);
                },
            );
        }
        Entry::Note(s, dim) | Entry::Branch(s, dim) => {
            let lines = s.lines().map(|line| {
                let style = if *dim {
                    p.dim
                } else if line.starts_with('+') {
                    p.ok
                } else if line.starts_with('-') {
                    p.err
                } else {
                    p.text
                };
                Line::styled(line.to_owned(), Style::default().fg(style))
            });
            if matches!(e, Entry::Branch(..)) {
                append_lines(
                    lines.map(Into::into),
                    width.saturating_sub(4).max(1),
                    p,
                    true,
                    out,
                );
            } else {
                for line in lines {
                    wrap_each(line, width, |row, before, _| out.part(row, 0, before));
                }
            }
        }
    }
}
