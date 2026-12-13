//! Turn streamed Markdown into styled terminal lines without interpreting terminal escapes.

// Rust guideline compliant 2026-08-12

use super::theme::{Theme, fit};
use pulldown_cmark::{CodeBlockKind, Event, Options, Parser, Tag, TagEnd};
use ratatui::{
    style::{Color, Style, Stylize},
    text::{Line, Span},
};
use std::sync::LazyLock;
use syntect::{easy::HighlightLines, highlighting::ThemeSet, parsing::SyntaxSet};
use unicode_width::UnicodeWidthStr;

type Row = Line<'static>;

fn code(text: &str, language: &str, p: Theme, output: &mut Vec<Row>) {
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
        output.push(row);
    }
}
fn table(rows: &[Vec<String>], width: usize, p: Theme, out: &mut Vec<Row>) {
    let n = rows.iter().map(Vec::len).max().unwrap_or(0);
    if n == 0 {
        return;
    }
    if width < n * 5 + 1 {
        for r in rows {
            out.push(Row::from(r.join(" · ")).fg(p.text));
        }
        return;
    }
    let mut widths: Vec<_> = (0..n)
        .map(|i| {
            rows.iter()
                .filter_map(|r| r.get(i))
                .map(|s| s.width())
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
    out.push(border("┌", "┬", "┐"));
    for (i, row) in rows.iter().enumerate() {
        if i != 0 {
            out.push(border("├", "┼", "┤"));
        }
        let mut line = Row::from("│".fg(p.rule));
        for (j, &w) in widths.iter().enumerate() {
            let cell = fit(row.get(j).map_or("", String::as_str), w);
            let pad = w - cell.width();
            let value = format!(" {cell}{} ", " ".repeat(pad)).fg(p.text);
            line.push_span(if i == 0 { value.bold() } else { value });
            line.push_span("│".fg(p.rule));
        }
        out.push(line);
    }
    out.push(border("└", "┴", "┘"));
}
fn flush(lines: &mut Vec<Row>, row: &mut Row) {
    if !row.spans.is_empty() {
        lines.push(std::mem::take(row));
    }
}
fn gap(lines: &mut Vec<Row>) {
    if lines.last().is_some_and(|l| !l.spans.is_empty()) {
        lines.push(Row::default());
    }
}
pub(super) fn render(raw: &str, p: Theme, width: usize, streaming: bool) -> Vec<Row> {
    let mut result = vec![];
    let mut line = Row::default();
    let mut lists: Vec<Option<u64>> = vec![];
    let mut styles = vec![Style::default().fg(p.text)];
    let mut block = None;
    let mut data = String::new();
    let mut rows: Vec<Vec<String>> = vec![];
    let mut in_table = false;
    let mut quote = false;
    for event in Parser::new_ext(
        raw,
        Options::ENABLE_TABLES | Options::ENABLE_STRIKETHROUGH | Options::ENABLE_TASKLISTS,
    ) {
        let style = *styles.last().expect("base style");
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
                    r.push(String::new());
                }
            }
            Event::Text(s) | Event::Code(s) if in_table => {
                if let Some(cell) = rows.last_mut().and_then(|r| r.last_mut()) {
                    cell.push_str(&s);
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
            Event::Start(Tag::Link { .. }) => styles.push(style.fg(p.code).underlined()),
            Event::End(
                TagEnd::Link | TagEnd::Strong | TagEnd::Emphasis | TagEnd::Strikethrough,
            ) => {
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
                line.push_span(format!("{indent}{marker}").fg(p.accent));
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
            Event::SoftBreak => line.push_span(" "),
            Event::HardBreak => flush(&mut result, &mut line),
            Event::Rule => result.push(Row::from("─".repeat(width)).fg(p.rule)),
            Event::Text(s) | Event::Html(s) | Event::InlineHtml(s) => {
                if quote && line.spans.is_empty() {
                    line.push_span("▎ ".fg(p.dim));
                }
                line.push_span(Span::styled(s.into_string(), style));
            }
            Event::Code(s) => line.push_span(s.into_string().fg(p.code)),
            Event::TaskListMarker(done) => line.push_span(if done {
                "[x] ".fg(p.ok)
            } else {
                "[ ] ".fg(p.dim)
            }),
            _ => {}
        }
    }
    flush(&mut result, &mut line);
    while result.last().is_some_and(|v| v.spans.is_empty()) {
        result.pop();
    }
    result
}
