//! Render the observed frontier as a self-contained accessible SVG.

// Rust guideline compliant 2026-08-12

use super::{Point, Result, Trial};
use std::fmt::Write;

const NAMES: [&str; 4] = ["Full", "Core", "Economic", "Adaptive"];
const GREEN: &str = "#007567";
const SLATE: &str = "#536781";

struct Axis {
    low: u64,
    high: u64,
    step: u64,
}

impl Axis {
    fn new(values: impl Iterator<Item = u64>) -> Self {
        let (min, max) = values.fold((u64::MAX, 0), |(a, b), v| (a.min(v), b.max(v)));
        if min > max {
            return Self {
                low: 0,
                high: 5,
                step: 1,
            };
        }
        let span = (max - min).max(max / 20).max(5);
        let base = 10_u64.pow((span / 5).ilog10());
        let step = [1, 2, 5, 10]
            .map(|n| n * base)
            .into_iter()
            .find(|n| n * 6 >= span)
            .unwrap_or(10 * base);
        let padding = step.div_ceil(3);
        let low = min.saturating_sub(padding) / step * step;
        let high = (max + padding).div_ceil(step) * step;
        Self {
            low,
            high: high.max(low + 3 * step),
            step,
        }
    }
    fn ratio(&self, n: u64) -> f64 {
        (n - self.low) as f64 / (self.high - self.low) as f64
    }
    fn ticks(&self) -> impl Iterator<Item = u64> + '_ {
        (self.low..=self.high).step_by(self.step as usize)
    }
}

pub(super) fn draw(trial: &Trial) -> Result<String> {
    let points = &trial.points;
    let eligible = points.iter().filter(|p| p.passed);
    let time = Axis::new(eligible.clone().map(|p| p.ms));
    let price = Axis::new(eligible.clone().map(|p| p.micros));
    let xy = |p: Point| {
        (
            114. + 630. * time.ratio(p.ms),
            524. - 344. * price.ratio(p.micros),
        )
    };
    let mut front: Vec<_> = eligible
        .clone()
        .filter(|p| p.optimal(points))
        .copied()
        .collect();
    front.sort_by_key(|p| p.ms);
    let count = points.iter().filter(|p| p.optimal(points)).count();
    let mut svg = String::new();
    writeln!(
        svg,
        r##"<svg xmlns="http://www.w3.org/2000/svg" width="1140" height="674" viewBox="0 0 1140 674" role="img" aria-labelledby="title desc">
<title id="title">Cost and time · Task {} v{} · observed Pareto frontier</title>
<desc id="desc">Lower left is better. Only successful live attempts can be optimal. Each policy has one observation. Exact values and classification follow in the key.</desc>
<style>text{{font-family:Inter,Arial,sans-serif;fill:#14283d}}.muted{{fill:#506680;font-size:15px}}.label{{font-size:13px;letter-spacing:1.6px;font-weight:700}}.num{{font-variant-numeric:tabular-nums}}.grid{{stroke:#dbe3ea;stroke-width:1}}.letter{{font-weight:700;font-size:13px;fill:white;text-anchor:middle}}</style>
<rect width="1140" height="674" rx="20" fill="#f6f9fb"/>
<text x="40" y="42" class="label" style="fill:{GREEN}">LIVE EXPERIMENT   /   TASK {}   ·   V{}</text>
<text x="40" y="88" font-size="36" font-weight="700">Cost vs. time</text>
<text x="40" y="119" class="muted">{} · {} reasoning · one attempt per policy</text>
<rect x="802" y="38" width="303" height="70" rx="12" fill="#d8f3ec"/>
<text x="825" y="66" class="label" style="fill:{GREEN}">PARETO FRONTIER</text>
<text x="825" y="93" font-size="21" font-weight="700">{count} of 4 policies</text>
<rect x="30" y="143" width="752" height="454" rx="16" fill="white"/>
<text x="48" y="167" class="label">API-EQUIVALENT COST · USD</text>"##,
        trial.task,
        trial.version,
        trial.task,
        trial.version,
        crate::MODEL,
        crate::EFFORT
    )?;
    let seconds = if time.step.is_multiple_of(1000) { 0 } else { 3 };
    for t in time.ticks() {
        let x = 114. + 630. * time.ratio(t);
        writeln!(
            svg,
            r#"<path class="grid" d="M{x:.2} 180V524"/><text class="muted num" x="{x:.2}" y="549" text-anchor="middle">{:.seconds$}</text>"#,
            t as f64 / 1000.
        )?;
    }
    let decimals = if price.step.is_multiple_of(1000) {
        3
    } else {
        6
    };
    for p in price.ticks() {
        let y = 524. - 344. * price.ratio(p);
        writeln!(
            svg,
            r#"<path class="grid" d="M114 {y:.2}H744"/><text class="muted num" x="104" y="{:.2}" text-anchor="end">${:.decimals$}</text>"#,
            y + 5.,
            p as f64 / 1e6
        )?;
    }
    writeln!(
        svg,
        r##"<path d="M114 180V524H744" fill="none" stroke="#7890a5"/><text x="429" y="582" text-anchor="middle" class="label">WALL TIME · SECONDS</text>"##
    )?;
    // Use steps, not a fitted curve suggesting unmeasured configurations.
    front.dedup();
    if let Some(first) = front.first() {
        let (x, y) = xy(*first);
        write!(
            svg,
            r#"<path stroke="{GREEN}" stroke-width="3" fill="none" d="M{x:.2} {y:.2}"#
        )?;
        for &p in front.iter().skip(1) {
            let (x, y) = xy(p);
            write!(svg, "H{x:.2}V{y:.2}")?;
        }
        writeln!(svg, "\"/>")?;
    } else {
        writeln!(
            svg,
            r#"<text x="429" y="355" text-anchor="middle" font-size="20">No successful attempts</text>"#
        )?;
    }
    for (i, &p) in points.iter().enumerate() {
        let name = NAMES[i];
        let key = &name[..1];
        let optimal = p.optimal(points);
        let (color, status) = if optimal {
            (GREEN, "FRONTIER")
        } else if p.passed {
            (SLATE, "DOMINATED")
        } else {
            ("#984220", "EXCLUDED")
        };
        let cost = p.micros as f64 / 1e6;
        let elapsed = p.ms as f64 / 1000.;
        if p.passed && !points[..i].contains(&p) {
            let (x, y) = xy(p);
            let letters: String = points
                .iter()
                .zip(NAMES)
                .filter_map(|(other, n)| (*other == p).then_some(&n[..1]))
                .collect();
            let r = 14 + 5 * (letters.len() - 1);
            writeln!(
                svg,
                r##"<g transform="translate({x:.2} {y:.2})"><title>{letters}: ${cost:.6}, {elapsed:.3} s — {status}</title><circle r="{r}" fill="{color}" stroke="white" stroke-width="2"/><text class="letter" y="5">{letters}</text></g>"##
            )?;
        }
        let y = 143 + 116 * i;
        writeln!(
            svg,
            r##"<g transform="translate(802 {y})"><rect width="303" height="106" rx="12" fill="white"/>
<circle cx="27" cy="30" r="14" fill="{color}"/><text x="27" y="35" class="letter">{key}</text>
<text x="50" y="36" font-size="19" font-weight="700">{name}</text><text x="286" y="35" text-anchor="end" style="fill:{color}" font-size="12" font-weight="700">{status}</text>
<text class="num" x="18" y="78" font-size="20" font-weight="600">${cost:.6}</text><text class="num" x="285" y="78" font-size="20" text-anchor="end">{elapsed:.3} s</text></g>"##
        )?;
    }
    svg.push_str(r#"<text x="40" y="631" font-size="17" font-weight="700">Lower left is better.</text><text class="muted" x="215" y="631">A frontier result cannot be improved on one axis without giving up ground on the other.</text>
<text x="40" y="654" class="muted">Only successful repairs are plotted. Axes are zoomed. Logged estimates are not invoices. One batch cannot establish a winner.</text>
</svg>
"#);
    Ok(svg)
}
