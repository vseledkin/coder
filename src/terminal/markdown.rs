//! Turn streamed Markdown into styled terminal lines without interpreting terminal escapes.

// Rust guideline compliant 2026-08-12

use super::theme::{Theme, fit};
use pulldown_cmark::{CodeBlockKind, Event, Options, Parser, Tag, TagEnd, TextMergeStream};
use ratatui::{
    style::{Color, Style, Stylize},
    text::{Line, Span},
};
use std::{
    ops::Range,
    sync::{Arc, LazyLock},
};
use syntect::{easy::HighlightLines, highlighting::ThemeSet, parsing::SyntaxSet};
use unicode_width::UnicodeWidthStr;

type Row = Line<'static>;

/// A destination is metadata, never a terminal escape in the text stream.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct Link {
    pub cells: Range<usize>,
    pub url: Arc<str>,
}

#[derive(Default)]
pub(super) struct RichLine {
    pub row: Row,
    pub links: Vec<Link>,
}

impl From<Row> for RichLine {
    fn from(row: Row) -> Self {
        Self {
            row,
            links: Vec::new(),
        }
    }
}

fn web_url(raw: &str) -> Option<Arc<str>> {
    if raw.contains(|c: char| c.is_control() || c.is_whitespace() || c == '\\') {
        return None;
    }
    let (scheme, rest) = raw.split_once("://")?;
    if !(scheme.eq_ignore_ascii_case("http") || scheme.eq_ignore_ascii_case("https"))
        || rest.starts_with('/')
    {
        return None;
    }
    let url = reqwest::Url::parse(raw).ok()?;
    (url.has_host() && url.username().is_empty() && url.password().is_none())
        .then(|| Arc::from(url.as_str()))
}

impl RichLine {
    fn push(&mut self, span: Span<'static>, url: Option<&Arc<str>>) {
        if let Some(url) = url {
            let start = self.row.width();
            self.links.push(Link {
                cells: start..start + span.width(),
                url: Arc::clone(url),
            });
            self.row.push_span(span.underlined());
        } else {
            self.row.push_span(span);
        }
    }

    fn append_cell(&mut self, cell: &Self, width: usize, bold: bool) -> usize {
        let offset = self.row.width();
        let full = cell.row.width();
        // Preserve span styling, but never make the truncation mark clickable.
        let clipped = (full > width).then(|| fit(&cell.row.to_string(), width));
        let used = clipped.as_ref().map_or(full, |text| text.width());
        let limit = used.saturating_sub(usize::from(clipped.is_some()));
        for link in &cell.links {
            if link.cells.start < limit {
                self.links.push(Link {
                    cells: offset + link.cells.start..offset + link.cells.end.min(limit),
                    url: Arc::clone(&link.url),
                });
            }
        }
        let mut bytes = clipped
            .as_deref()
            .and_then(|s| s.strip_suffix('…'))
            .map_or(usize::MAX, str::len);
        for span in &cell.row.spans {
            if bytes == 0 {
                break;
            }
            let mut part = span.clone();
            if bytes < part.content.len() {
                part.content.to_mut().truncate(bytes);
            }
            bytes -= part.content.len();
            self.row.push_span(if bold { part.bold() } else { part });
        }
        if clipped.is_some() {
            self.row.push_span("…");
        }
        used
    }

    fn text(&mut self, text: String, style: Style, p: Theme) {
        static URL: LazyLock<regex::Regex> = LazyLock::new(|| {
            regex::Regex::new(r#"(?i)\bhttps?://[^\s<>"`]+"#).expect("URL pattern")
        });
        let mut offset = 0;
        for candidate in URL.find_iter(&text) {
            let mut raw = candidate
                .as_str()
                .trim_end_matches(['.', ',', ';', ':', '!', '?', '\'', '。', '，']);
            for (open, close) in [('(', ')'), ('[', ']'), ('{', '}')] {
                if raw.ends_with(close) && raw.matches(close).count() > raw.matches(open).count() {
                    raw = &raw[..raw.len() - 1];
                }
            }
            if let Some(url) = web_url(raw) {
                if candidate.start() > offset {
                    self.row.push_span(Span::styled(
                        text[offset..candidate.start()].to_owned(),
                        style,
                    ));
                }
                self.push(Span::styled(raw.to_owned(), style.fg(p.code)), Some(&url));
                offset = candidate.start() + raw.len();
            }
        }
        if offset == 0 {
            self.row.push_span(Span::styled(text, style));
        } else if offset < text.len() {
            self.row
                .push_span(Span::styled(text[offset..].to_owned(), style));
        }
    }
}

fn code(text: &str, language: &str, p: Theme, output: &mut Vec<RichLine>) {
    static SYNTAX: LazyLock<SyntaxSet> = LazyLock::new(SyntaxSet::load_defaults_newlines);
    static THEMES: LazyLock<ThemeSet> = LazyLock::new(ThemeSet::load_defaults);
    // Use the pure Rust regex engine. Very large or untyped blocks stay literal.
    let syntax = if !language.is_empty() && text.len() < 64 * 1024 {
        SYNTAX.find_syntax_by_token(language)
    } else {
        None
    };
    let key = if matches!(p.text, Color::Rgb(245, ..)) {
        "base16-ocean.dark"
    } else {
        "InspiredGitHub"
    };
    let mut lexer = syntax
        .zip(THEMES.themes.get(key))
        .map(|(s, t)| HighlightLines::new(s, t));
    for line in text.split_inclusive('\n') {
        let mut row = Row::default();
        if let Some(l) = &mut lexer
            && let Ok(spans) = l.highlight_line(line, &SYNTAX)
        {
            for (style, part) in spans {
                let c = style.foreground;
                let s = part.trim_end_matches('\n');
                let color = if s.starts_with(['\'', '"']) {
                    p.string
                } else if s.starts_with(|c: char| c.is_ascii_digit()) {
                    p.num
                } else {
                    Color::Rgb(c.r, c.g, c.b)
                };
                row.push_span(s.to_owned().fg(color));
            }
        } else {
            row.push_span(line.trim_end_matches('\n').to_owned().fg(p.code));
        }
        output.push(row.into());
    }
}
fn table(rows: &[Vec<RichLine>], width: usize, p: Theme, out: &mut Vec<RichLine>) {
    let n = rows.iter().map(Vec::len).max().unwrap_or(0);
    if n == 0 {
        return;
    }
    if width < n * 5 + 1 {
        for r in rows {
            let mut line = RichLine::default();
            for (i, cell) in r.iter().enumerate() {
                if i != 0 {
                    line.row.push_span(" · ".fg(p.text));
                }
                line.append_cell(cell, cell.row.width(), false);
            }
            out.push(line);
        }
        return;
    }
    let mut widths: Vec<_> = (0..n)
        .map(|i| {
            rows.iter()
                .filter_map(|r| r.get(i))
                .map(|s| s.row.width())
                .max()
                .unwrap_or(1)
                .max(1)
        })
        .collect();
    let room = width - 3 * n - 1;
    let mut left = room;
    for (i, entry) in widths.iter_mut().enumerate() {
        let v = (*entry).min(left / (n - i));
        left -= v;
        *entry = v;
    }
    let border = |a: &str, b: &str, c: &str| {
        Row::from(format!(
            "{a}{}{c}",
            widths
                .iter()
                .map(|n| "─".repeat(n + 2))
                .collect::<Vec<_>>()
                .join(b)
        ))
        .fg(p.rule)
    };
    out.push(border("┌", "┬", "┐").into());
    for (i, row) in rows.iter().enumerate() {
        if i != 0 {
            out.push(border("├", "┼", "┤").into());
        }
        let mut line = RichLine::from(Row::from("│".fg(p.rule)));
        for (j, &w) in widths.iter().enumerate() {
            line.row.push_span(" ");
            let used = row
                .get(j)
                .map_or(0, |cell| line.append_cell(cell, w, i == 0));
            line.row.push_span(" ".repeat(w - used + 1));
            line.row.push_span("│".fg(p.rule));
        }
        out.push(line);
    }
    out.push(border("└", "┴", "┘").into());
}
fn flush(lines: &mut Vec<RichLine>, row: &mut RichLine) {
    if !row.row.spans.is_empty() {
        lines.push(std::mem::take(row));
    }
}
fn gap(lines: &mut Vec<RichLine>) {
    if lines.last().is_some_and(|l| !l.row.spans.is_empty()) {
        lines.push(RichLine::default());
    }
}
pub(super) fn render(raw: &str, p: Theme, width: usize, streaming: bool) -> Vec<RichLine> {
    let mut result = vec![];
    let mut line = RichLine::default();
    let mut link = None;
    let mut link_depth = 0;
    let mut lists: Vec<Option<u64>> = vec![];
    let mut styles = vec![Style::default().fg(p.text)];
    let mut block = None;
    let mut data = String::new();
    let mut rows: Vec<Vec<RichLine>> = vec![];
    let mut in_table = false;
    let mut quote = false;
    for event in TextMergeStream::new(Parser::new_ext(
        raw,
        Options::ENABLE_TABLES | Options::ENABLE_STRIKETHROUGH | Options::ENABLE_TASKLISTS,
    )) {
        let style = *styles.last().expect("base style");
        let inline_code = matches!(event, Event::Code(_));
        match event {
            Event::Start(Tag::Table(_)) => {
                in_table = true;
                rows.clear();
            }
            Event::End(TagEnd::Table) => {
                table(&rows, width, p, &mut result);
                in_table = false;
                gap(&mut result);
            }
            Event::Start(Tag::TableHead | Tag::TableRow) => rows.push(vec![]),
            Event::Start(Tag::TableCell) => {
                if let Some(r) = rows.last_mut() {
                    r.push(RichLine::default());
                }
            }
            Event::Start(Tag::CodeBlock(kind)) => {
                block = Some(match kind {
                    CodeBlockKind::Fenced(s) if !streaming => {
                        s.split_whitespace().next().unwrap_or_default().to_owned()
                    }
                    _ => String::new(),
                });
            }
            Event::End(TagEnd::CodeBlock) => {
                code(&data, &block.take().unwrap_or_default(), p, &mut result);
                data.clear();
                gap(&mut result);
            }
            Event::Text(s) if block.is_some() => data.push_str(&s),
            Event::Start(Tag::Heading { .. } | Tag::Strong) => styles.push(style.bold()),
            Event::Start(Tag::Emphasis) => styles.push(style.italic()),
            Event::Start(Tag::Strikethrough) => styles.push(style.crossed_out()),
            Event::Start(Tag::Link { dest_url, .. } | Tag::Image { dest_url, .. }) => {
                // For a linked image the enclosing link, not the thumbnail, wins.
                if link_depth == 0 {
                    link = web_url(&dest_url);
                }
                link_depth += 1;
                styles.push(if link.is_some() {
                    style.fg(p.code)
                } else {
                    style
                });
            }
            Event::End(TagEnd::Link | TagEnd::Image) => {
                link_depth -= 1;
                if link_depth == 0 {
                    link = None;
                }
                styles.pop();
            }
            Event::End(TagEnd::Strong | TagEnd::Emphasis | TagEnd::Strikethrough) => {
                styles.pop();
            }
            Event::Start(Tag::BlockQuote(_)) => quote = true,
            Event::End(TagEnd::BlockQuote(_)) => quote = false,
            Event::Start(Tag::List(n)) => lists.push(n),
            Event::Start(Tag::Item) => {
                flush(&mut result, &mut line);
                let indent = "  ".repeat(lists.len().saturating_sub(1));
                let marker = if let Some(Some(n)) = lists.last_mut() {
                    let mark = format!("{n}. ");
                    *n += 1;
                    mark
                } else {
                    "- ".to_owned()
                };
                line.row.push_span(format!("{indent}{marker}").fg(p.accent));
            }
            Event::End(TagEnd::List(_)) => {
                lists.pop();
                if lists.is_empty() {
                    gap(&mut result);
                }
            }
            Event::End(TagEnd::Heading(_)) => {
                styles.pop();
                flush(&mut result, &mut line);
                gap(&mut result);
            }
            Event::End(TagEnd::Paragraph | TagEnd::Item) => {
                flush(&mut result, &mut line);
                if lists.is_empty() {
                    gap(&mut result);
                }
            }
            Event::SoftBreak => line.push(Span::styled(" ", style), link.as_ref()),
            Event::HardBreak => flush(&mut result, &mut line),
            Event::Rule => result.push(Row::from("─".repeat(width)).fg(p.rule).into()),
            Event::Text(s) | Event::Code(s) => {
                let target = if in_table {
                    let Some(cell) = rows.last_mut().and_then(|r| r.last_mut()) else {
                        continue;
                    };
                    cell
                } else {
                    if quote && line.row.spans.is_empty() {
                        line.row.push_span("▎ ".fg(p.dim));
                    }
                    &mut line
                };
                if inline_code {
                    target.push(s.into_string().fg(p.code), link.as_ref());
                } else if link_depth > 0 {
                    target.push(Span::styled(s.into_string(), style), link.as_ref());
                } else {
                    target.text(s.into_string(), style, p);
                }
            }
            Event::Html(s) | Event::InlineHtml(s) => {
                line.row.push_span(Span::styled(s.into_string(), style))
            }
            Event::TaskListMarker(done) => line.row.push_span(if done {
                "[x] ".fg(p.ok)
            } else {
                "[ ] ".fg(p.dim)
            }),
            _ => {}
        }
    }
    flush(&mut result, &mut line);
    while result.last().is_some_and(|v| v.row.spans.is_empty()) {
        result.pop();
    }
    result
}
