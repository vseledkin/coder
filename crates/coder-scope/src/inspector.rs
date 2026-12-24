//! Read-only Sigil source and artifact provenance for one selected visit.

// Rust guideline compliant 2026-08-12

use crate::{
    Example, Palette, Scope, browser,
    definition::{Graph, Site},
    diagram,
    live::{self, Feed, Link},
};
use eframe::egui::{self, Frame, Id, Margin, RichText, Ui, vec2};

// A site can be dispatched repeatedly. Follow validated control links within
// one invocation, stopping at the latest write, a call boundary or a gap.
fn producer(feed: &Feed, mut id: u64, source: &str) -> Option<u64> {
    while let Some(edge) = feed.incoming(id) {
        match edge {
            Link::Call(parent) => return (source == "input").then_some(parent),
            Link::Control(prev) => {
                let name = feed.name(feed.visits[&prev].site);
                if name.split_once('.')?.1 == source {
                    return Some(prev);
                }
                id = prev;
            }
        }
    }
    None
}

// A returned visit alone is not evidence that any particular port was
// consumed. Report only bindings of observed continuations until overwrite.
fn consumers<'a>(
    graph: &'a Graph,
    feed: &Feed,
    id: u64,
    site: &Site,
) -> Vec<(u64, &'a crate::definition::Binding)> {
    let mut uses = Vec::new();
    let mut last = id;
    for v in feed.visits.range(id..).map(|(_, v)| v) {
        if feed.incoming(v.id) != Some(Link::Control(last)) {
            continue;
        }
        let Some(node) = graph.sites.iter().find(|s| s.name == feed.name(v.site)) else {
            break;
        };
        for binding in &node.inputs {
            if site
                .name
                .split_once('.')
                .is_some_and(|(_, name)| name == binding.source)
            {
                uses.push((v.id, binding));
            }
        }
        if node.name == site.name {
            break;
        }
        last = v.id;
    }
    uses
}

fn section(ui: &mut Ui, title: &str) {
    ui.add_space(9.);
    ui.separator();
    ui.add_space(5.);
    ui.label(RichText::new(title).strong().size(12.));
    ui.add_space(2.);
}

// Only bundled, revision-bound files. No path from a session or relay is read.
fn source(example: Example, node: &Site) -> Option<(&'static str, usize, &'static str)> {
    let (file, text) = match example {
        Example::Coder => ("coder.sgl", live::SOURCE),
        Example::Loop => (
            "bounded-loop.sgl",
            include_str!("../../../benchmarks/sigil/bounded-loop.sgl"),
        ),
        _ => (
            "brief.sgl",
            include_str!("../../../benchmarks/sigil/brief.sgl"),
        ),
    };
    // The illustrative Teams graph has no validated spans. Its bundled
    // declarations have unique names; never guess a line in a checked graph.
    let line = match node.line {
        Some(line) => line,
        None if file == "brief.sgl" => {
            let (_, name) = node.name.split_once('.')?;
            text.lines()
                .position(|line| line.split_whitespace().take(2).eq(["node", name]))?
                + 1
        }
        None => return None,
    };
    Some((file, line, text))
}

fn code(ui: &mut Ui, raw: &str, p: Palette) {
    let mut job = egui::text::LayoutJob::default();
    for token in raw.split_inclusive([' ', '\n']) {
        let color = match token.trim() {
            "node" | "success" | "fail" | "when" | "otherwise" => p.accent,
            "->" | "=" | ":" => p.call,
            word if word.contains('.') => p.relation,
            _ => p.ink,
        };
        job.append(
            token,
            0.,
            egui::TextFormat::simple(egui::FontId::monospace(12.), color),
        );
    }
    Frame::NONE
        .fill(p.canvas)
        .corner_radius(5)
        .inner_margin(9)
        .show(ui, |ui| {
            ui.set_min_width(ui.available_width());
            ui.add(egui::Label::new(job).selectable(true).wrap());
        });
}

fn definition(ui: &mut Ui, scope: &Scope, node: &Site) {
    let p = Palette::of(ui);
    if let Some((file, line, text)) = source(scope.example, node)
        && let Some(raw) = text.lines().nth(line - 1)
    {
        section(ui, "Sigil source");
        ui.horizontal_wrapped(|ui| {
            ui.weak(format!("{file}:{line}"));
            if ui.small_button("Copy code").clicked() {
                ui.ctx().copy_text(raw.trim().to_owned());
            }
        });
        code(ui, raw.trim(), p);
        if !node.routes.is_empty() {
            section(ui, "Control routes");
            let routes = node
                .routes
                .iter()
                .filter_map(|&line| text.lines().nth(line - 1))
                .map(str::trim)
                .collect::<Vec<_>>()
                .join("\n");
            code(ui, &routes, p);
        }
    }
    if !node.inputs.is_empty() {
        section(ui, "Input bindings");
        for b in &node.inputs {
            ui.label(
                RichText::new(format!("{} : {}", b.input, b.ty))
                    .monospace()
                    .color(p.relation),
            );
            ui.weak(format!("← {}.{}", b.source, b.port));
        }
    }
    ui.add_space(10.);
    ui.weak(format!("Revision {}", &scope.defs.revision[..12]))
        .on_hover_text(&scope.defs.revision);
}

enum Jump {
    Source,
    Visit(u64),
}

fn link(ui: &mut Ui, feed: &Feed, id: u64, jump: &mut Option<Jump>) {
    let name = feed.name(feed.visits[&id].site);
    if ui.link(format!("#{id}  {name}")).clicked() {
        *jump = Some(Jump::Visit(id));
    }
}

fn execution(
    ui: &mut Ui,
    graph: &Graph,
    node: &Site,
    feed: &Feed,
    id: u64,
    jump: &mut Option<Jump>,
) {
    let Some(v) = feed
        .visits
        .get(&id)
        .filter(|v| feed.name(v.site) == node.name)
    else {
        ui.weak("Visit no longer in retained history.");
        return;
    };
    let p = Palette::of(ui);
    let (phase, color) = diagram::live_style(p, v.phase);
    ui.horizontal_wrapped(|ui| {
        ui.colored_label(color, phase);
        if let Some(us) = feed.duration(id) {
            ui.monospace(format!("{us} µs"));
        }
    });
    section(ui, "Input artifacts");
    for b in &node.inputs {
        ui.label(
            RichText::new(format!("{} : {}", b.input, b.ty))
                .monospace()
                .color(p.relation),
        );
        let from = producer(feed, id, &b.source);
        ui.horizontal_wrapped(|ui| {
            ui.weak(format!("← {}.{}", b.source, b.port));
            if let Some(prev) = from {
                link(ui, feed, prev, jump);
            } else if !matches!(b.source.as_str(), "input" | "host") {
                ui.weak("Source unavailable");
            }
        });
        ui.add_space(3.);
    }
    section(ui, "Observed uses");
    let uses = consumers(graph, feed, id, node);
    if uses.is_empty() {
        ui.weak("No output consumer observed.");
    }
    for (to, b) in uses {
        ui.label(
            RichText::new(format!("{} : {}", b.port, b.ty))
                .monospace()
                .color(p.relation),
        );
        ui.horizontal_wrapped(|ui| {
            ui.weak(format!("→ {}", b.input));
            link(ui, feed, to, jump);
        });
    }
    section(ui, "Execution flow");
    if let Some(edge) = feed.incoming(id) {
        let (label, from) = match edge {
            Link::Control(prev) => ("From", prev),
            Link::Call(parent) => ("Called by", parent),
        };
        ui.horizontal_wrapped(|ui| {
            ui.weak(label);
            link(ui, feed, from, jump);
        });
    }
    for next in feed.visits.values() {
        let label = match feed.incoming(next.id) {
            Some(Link::Call(parent)) if parent == id => "Called",
            Some(Link::Control(prev)) if prev == id => {
                let mut routes = graph.links.iter().filter(|e| {
                    !e.data
                        && graph.sites[e.from].name == node.name
                        && graph.sites[e.to].name == feed.name(next.site)
                });
                // Multiple outcomes can reach the same site. Don't guess one.
                match (routes.next(), routes.next()) {
                    (Some(route), None) => &route.label,
                    _ => "Next",
                }
            }
            _ => continue,
        };
        ui.horizontal_wrapped(|ui| {
            ui.weak(label);
            link(ui, feed, next.id, jump);
        });
    }
    ui.add_space(10.);
    ui.weak("Only retained links are shown. Artifact contents and per-visit costs are not sent.");
}

fn replay(ui: &mut Ui, scope: &Scope, id: u64) {
    let Some(v) = scope
        .replay
        .as_ref()
        .filter(|r| r.revision == scope.defs.revision)
        .and_then(|r| {
            r.visible(scope.cursor)
                .find(|v| u64::from(v.id) == id && v.site == scope.selected)
        })
    else {
        ui.weak("Visit not visible at this time.");
        return;
    };
    let (label, color) = diagram::style(Palette::of(ui), v.at(scope.cursor));
    ui.colored_label(color, label);
    ui.label(format!(
        "Lane {} · {} ms",
        v.lane,
        scope.cursor.min(v.end) - v.start
    ));
    if let Some(retry) = v.retry_of {
        ui.label(format!("Retry of #{retry}"));
    }
    ui.label(format!("Parents {:?}", v.parents));
    if scope.cursor >= v.end {
        section(ui, "Synthetic usage");
        for (name, n) in [
            ("Input", v.input),
            ("Cached", v.cached),
            ("Output", v.output),
        ] {
            ui.label(format!("{name} · {}", diagram::number(n)));
        }
        ui.label(format!(
            "Cost · {}",
            v.cost_nano
                .map_or_else(|| "unknown".into(), |n| format!("{n} nUSD"))
        ));
    }
}

fn body(ui: &mut Ui, scope: &Scope, jump: &mut Option<Jump>) {
    let p = Palette::of(ui);
    let graph = &scope.defs.graphs[&scope.agent];
    let Some(node) = graph.sites.iter().find(|n| n.name == scope.selected) else {
        return;
    };
    ui.horizontal_wrapped(|ui| {
        ui.strong("Inspector");
        ui.weak(
            scope
                .visit
                .map_or_else(|| "Definition".into(), |id| format!("Visit #{id}")),
        );
    });
    ui.add_space(8.);
    ui.label(
        RichText::new(&node.name)
            .monospace()
            .color(p.accent)
            .size(15.),
    );
    ui.weak(&node.kind);
    if let Some(id) = scope.visit {
        if ui.link("Show Sigil source").clicked() {
            *jump = Some(Jump::Source);
        }
        if let Some(feed) = &scope.feed {
            execution(ui, graph, node, feed, id, jump);
        } else {
            replay(ui, scope, id);
        }
        return;
    }
    definition(ui, scope, node);
    if let Some(feed) = &scope.feed {
        section(ui, "Retained visits");
        for v in feed
            .visits
            .values()
            .rev()
            .filter(|v| feed.name(v.site) == node.name)
        {
            if ui.link(format!("#{} · {:?}", v.id, v.phase)).clicked() {
                *jump = Some(Jump::Visit(v.id));
            }
        }
    } else if let Some(r) = &scope.replay {
        section(ui, "Replay visits");
        for v in r.visible(scope.cursor).filter(|v| v.site == node.name) {
            if ui.link(format!("#{} · lane {}", v.id, v.lane)).clicked() {
                *jump = Some(Jump::Visit(u64::from(v.id)));
            }
        }
    }
}

pub(super) fn draw(ui: &mut Ui, scope: &mut Scope, slot: usize) {
    let id = Id::unique("scope-inspector");
    let p = Palette::of(ui);
    let mut jump = None;
    let limit = (ui.available_width() - 420.).clamp(180., 560.);
    egui::Panel::right(id)
        .resizable(true)
        .default_size(284.)
        .size_range(180. ..=limit)
        .show_separator_line(false)
        .frame(Frame::NONE.fill(p.surface).inner_margin(Margin {
            left: 4,
            ..Margin::ZERO
        }))
        .show(ui, |ui| {
            let rect = ui.max_rect();
            egui::ScrollArea::vertical()
                .auto_shrink([false, false])
                .id_salt(("inspector", slot, &scope.selected, scope.visit))
                .show(ui, |ui| {
                    Frame::NONE.inner_margin(12).show(ui, |ui| {
                        ui.set_width(ui.available_width());
                        body(ui, scope, &mut jump);
                    });
                });
            let sash =
                egui::Rect::from_min_size(rect.left_top() - vec2(4., 0.), vec2(4., rect.height()));
            browser::splitter(ui, id, sash, p);
        });
    match jump {
        None => return,
        Some(Jump::Source) => scope.visit = None,
        Some(Jump::Visit(id)) => {
            if let Some(feed) = &scope.feed {
                let name = feed.name(feed.visits[&id].site).to_owned();
                scope.right.focus = diagram::layout(feed).get(&id).copied();
                scope.locate(name, id);
            } else if let Ok(id) = u32::try_from(id) {
                scope.select_visit(id);
            }
        }
    }
    ui.ctx().request_repaint();
}

#[cfg(test)]
mod tests;
