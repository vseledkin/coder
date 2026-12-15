//! Draw the context window, compaction threshold, and reserved tokens.

// Rust guideline compliant 2026-08-12

use super::{
    Screen,
    theme::{Theme, blend},
};
use crate::{compaction::Budget, usage::PriceBreak};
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

fn price_caption(tier: PriceBreak, space: usize) -> Option<String> {
    let threshold = if tier.above.is_multiple_of(1000) {
        format!("{}k", tier.above / 1000)
    } else {
        crate::history::grouped(tier.above)
    };
    // Converting decimal prices to per-token rates can leave a whole
    // multiplier (e.g. Haiku's 5×) a few floating-point steps off.
    let rate = match tier.multiplier {
        Some(m)
            if (m - m.round()).abs() <= 4. * f64::EPSILON * m
                && (2.0..=999.).contains(&m.round()) =>
        {
            format!("{m:.0}×")
        }
        _ if tier.increases => "higher".into(),
        _ => "lower".into(),
    };
    if tier.reference {
        return [
            format!(" · ≈{rate} API input above {threshold}"),
            format!(" · ≈{rate} API >{threshold}"),
            format!(" · ≈{rate} API"),
        ]
        .into_iter()
        .find(|s| s.width() <= space);
    }
    [
        format!(" · {rate} input rate above {threshold}"),
        format!(" · {rate} above {threshold}"),
        format!(" · {rate} >{threshold}"),
    ]
    .into_iter()
    .find(|s| s.width() <= space)
}

/// Positions are measured in terminal columns. Keep the reserve label over
/// the same cells as its tint, even when that means putting it before usage.
struct Slots {
    used: usize,
    reserve: usize,
    countdown: std::ops::Range<usize>,
}

fn slots(
    width: usize,
    shaded: &std::ops::Range<usize>,
    used: usize,
    reserve: usize,
) -> Option<Slots> {
    let pad = if width >= 56 { 4 } else { 2 };
    let right = width - pad;
    let first = pad + used + 1;
    if first + reserve >= right {
        return None;
    }
    if reserve == 0 {
        return Some(Slots {
            used: pad,
            reserve: right,
            countdown: first..right,
        });
    }
    let last = right - reserve;
    let target = (shaded.start + shaded.end).saturating_sub(reserve) / 2;
    if first >= shaded.end {
        let anchor = target.clamp(pad, last);
        let x = anchor + reserve + 2;
        return Some(Slots {
            used: x,
            reserve: anchor,
            countdown: x + used + 1..right,
        });
    }
    let anchor = target.clamp(first, last);
    let countdown = if last - anchor > anchor - first {
        anchor + reserve + 1..right
    } else {
        first..anchor - 1
    };
    Some(Slots {
        used: pad,
        reserve: anchor,
        countdown,
    })
}

fn labels(
    b: Budget,
    w: usize,
    p: Theme,
    tier: Option<PriceBreak>,
    shaded: std::ops::Range<usize>,
) -> Row {
    let (pct, color) = usage(b, p);
    let used = tokens(b.used);
    let left = tokens(b.limit.saturating_sub(b.used));
    let reserve = tokens(b.reserve);
    let early = b.marker().is_some();
    let label = if early { "to compact" } else { "available" };
    for (usage, mid, mut amount) in [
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
        if shaded.is_empty() {
            amount.clear();
        }
        let Some(layout) = slots(w, &shaded, usage.width(), amount.width()) else {
            continue;
        };
        let room = layout.countdown.len();
        if room < mid.width() {
            continue;
        }
        let mut countdown = Row::from(mid.fg(p.text));
        if let Some(tier) = tier
            && let Some(caption) = price_caption(tier, room - countdown.width())
        {
            let ink = if b.used <= tier.above {
                p.dim
            } else if tier.increases {
                p.err
            } else {
                p.ok
            };
            countdown.push_span(caption.fg(ink));
        }
        let center = layout.countdown.start + (room - countdown.width()) / 2;
        let mut parts = [
            (layout.used, Row::from(usage.fg(color))),
            (layout.reserve, Row::from(amount.fg(p.dim))),
            (center, countdown),
        ];
        parts.sort_unstable_by_key(|part| part.0);
        let mut row = Row::default();
        for (x, part) in parts {
            if part.width() != 0 {
                row.push_span(" ".repeat(x - row.width()));
                row.spans.extend(part.spans);
            }
        }
        return row;
    }
    Row::from(format!("  {pct} used")).fg(color)
}

impl Screen {
    pub(super) fn ruler(&self, w: usize, b: Budget) -> Vec<Row> {
        let p = self.theme;
        let (_, color) = usage(b, p);
        // These thin blocks sit on the inner edges of the label cells,
        // touching the track without taking any space from it.
        let end = format!("▏{}  ", tokens(b.window));
        let start = "  0▕";
        let n = w.saturating_sub(start.width() + end.width());
        if n < 6 {
            return vec![];
        }
        // Use the same integer projection for the band, marker and reserve.
        // The marker shares a track cell so settings cannot shift the bands.
        let cells = |count: u64| {
            let scaled = u128::from(count.min(b.window)) * n as u128;
            ((scaled + u128::from(b.window / 2)) / u128::from(b.window)) as usize
        };
        let interior = |count| cells(count).clamp(1, n - 1);
        let split = self
            .status
            .price_break
            .map(|price| (interior(price.above), price.increases));
        let marker = b.marker().map(interior);
        // The reserved tokens always follow the actual trigger. Align a
        // sub-cell reserve to the marked edge, even on narrow terminals.
        let reserve = if b.reserve == 0 {
            0..0
        } else if let (None, Some(start)) = (b.price_ceiling, marker) {
            start..cells(b.limit + b.reserve).max(start + 1)
        } else {
            let end = marker.unwrap_or(n);
            cells(b.limit).min(end - 1)..end
        };
        let filled = cells(b.used).max(usize::from(b.used > 0));
        let mut row = Row::from(start.fg(p.dim));
        let t = self.busy.map_or(0., |start| start.elapsed().as_secs_f64());
        for i in 0..n {
            // Price spans the whole window, including the reserved tokens.
            let band = split.map(
                |(at, increases)| {
                    if (i >= at) == increases { p.err } else { p.ok }
                },
            );
            let ink = if i < filled {
                if self.compacting {
                    let phase = (t * 0.8 - i as f64 / n as f64).rem_euclid(1.);
                    blend(p.accent, p.text, (1. - (phase - 0.5).abs() * 5.).max(0.))
                } else {
                    color
                }
            } else {
                band.map_or(p.rule, |price| blend(p.rule, price, 0.36))
            };
            // Box-drawing junctions sit half a cell past the color change.
            // Use a left-edge block and draw the same horizontal decoration
            // across the whole marked track, including the divider itself.
            let cell = if let Some(at) = marker {
                let glyph = if i == at { "▏" } else { " " };
                glyph.fg(ink).crossed_out()
            } else {
                "─".fg(ink)
            };
            let background = if reserve.contains(&i) {
                Some(blend(p.band, band.unwrap_or(p.dim), 0.30))
            } else {
                band.map(|price| blend(p.band, price, 0.18))
            };
            row.push_span(match background {
                Some(bg) => cell.bg(bg),
                None => cell,
            });
        }
        row.push_span(end.fg(p.dim));
        let shaded = start.width() + reserve.start..start.width() + reserve.end;
        vec![row, labels(b, w, p, self.status.price_break, shaded)]
    }
}
