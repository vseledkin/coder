//! Draw the context window, compaction threshold, and reserved tokens.

// Rust guideline compliant 2026-08-12

use super::{
    Screen,
    theme::{Theme, blend},
};
use crate::compaction::Budget;
use ratatui::{
    style::{Color, Stylize},
    text::Line,
};
use unicode_width::UnicodeWidthStr;

type Row = Line<'static>;

fn tokens(n: u64) -> String {
    match n {
        0..1000 => n.to_string(),
        1000..1_000_000 => format!("{}k", (n + 500) / 1000),
        _ => {
            let millions = format!("{:.2}", n as f64 / 1_000_000.);
            format!("{}M", millions.trim_end_matches('0').trim_end_matches('.'))
        }
    }
}

pub(super) fn usage(b: Budget, p: Theme) -> (String, Color) {
    let ratio = b.used as f64 / b.window as f64;
    let color = if ratio >= 0.90 {
        p.critical
    } else if ratio >= 0.70 {
        p.warning
    } else {
        p.accent
    };
    let percent = if b.used > 0 && ratio < 0.01 {
        "<1%".into()
    } else {
        format!("{:.0}%", ratio.min(1.) * 100.)
    };
    (percent, color)
}

fn labels(b: Budget, w: usize, p: Theme) -> Row {
    let (pct, color) = usage(b, p);
    let used = tokens(b.used);
    let left = tokens(b.limit.saturating_sub(b.used));
    let reserve = tokens(b.reserve);
    let early = b.limit < b.window - b.reserve;
    let label = if early { "to compact" } else { "available" };
    for (a, mid, z) in [
        (
            format!("{used} used ({pct})"),
            format!("{left} {label}"),
            format!("{reserve} reserve"),
        ),
        (
            format!("{used} ({pct})"),
            format!("{left} {label}"),
            format!("{reserve} res"),
        ),
        (
            pct.clone(),
            format!("{left} {}", if early { "to compact" } else { "free" }),
            format!("{reserve} res"),
        ),
        (pct.clone(), format!("+{left}"), format!("{reserve} res")),
    ] {
        // Keep the center caption centered until the longer side would overlap it.
        let pad = if w >= 56 { 4 } else { 2 };
        let side = (w - pad * 2).saturating_sub(mid.width());
        if side >= a.width() + z.width() + 2 {
            let start = (side / 2).clamp(a.width() + 1, side - z.width() - 1);
            let gap = side - start - z.width();
            let mut row = Row::from(" ".repeat(pad));
            let space = start - a.width();
            row.push_span(a.fg(color).bold());
            row.push_span(" ".repeat(space));
            row.push_span(mid.fg(p.text));
            row.push_span(" ".repeat(gap));
            row.push_span(z.fg(p.dim));
            return row;
        }
    }
    Row::from(format!("  {pct} used")).fg(color)
}

impl Screen {
    pub(super) fn ruler(&self, w: usize, b: Budget) -> Vec<Row> {
        let p = self.theme;
        let (_, color) = usage(b, p);
        let end = format!("┤ {}  ", tokens(b.window));
        let start = "  0 ├";
        let marker = b.limit < b.window;
        let n = w.saturating_sub(start.width() + end.width() + usize::from(marker));
        if n < 6 {
            return vec![];
        }
        let cells = |count: u64| {
            ((count.min(b.window) as f64 / b.window as f64 * n as f64).round() as usize)
                .clamp(usize::from(count > 0), n)
        };
        let reserved = cells(b.reserve);
        let boundary = cells(b.limit).min(n - reserved.max(1));
        let filled = cells(b.used);
        let mut row = Row::from(start.fg(p.dim));
        let t = self.busy.map_or(0., |start| start.elapsed().as_secs_f64());
        for i in 0..n {
            if marker && i == boundary {
                row.push_span("┊".fg(p.text).bold());
            }
            if i < filled {
                let ink = if self.compacting {
                    let phase = (t * 0.8 - i as f64 / n as f64).rem_euclid(1.);
                    blend(p.accent, p.text, (1. - (phase - 0.5).abs() * 5.).max(0.))
                } else {
                    color
                };
                row.push_span("━".fg(ink));
            } else if i >= n - reserved {
                row.push_span("░".fg(p.dim));
            } else {
                row.push_span("─".fg(p.rule));
            }
        }
        row.push_span(end.fg(p.dim));
        vec![row, labels(b, w, p)]
    }
}
