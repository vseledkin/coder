//! Draw linked definition and replay cards in independent, clipped viewports.

// Rust guideline compliant 2026-08-12

use crate::{camera::Camera, definition::Graph};
use coder_observe::{Phase, Replay};
use eframe::egui::{
    self, Align2, Color32, FontId, Painter, Pos2, Rect, Sense, Stroke, StrokeKind, Ui, pos2, vec2,
};

pub(crate) const LILAC: Color32 = Color32::from_rgb(196, 166, 255);
pub(crate) const MINT: Color32 = Color32::from_rgb(119, 225, 195);
const MUTED: Color32 = Color32::from_rgb(164, 187, 205);
const AMBER: Color32 = Color32::from_rgb(255, 201, 126);
const RED: Color32 = Color32::from_rgb(255, 135, 142);
const SLATE: Color32 = Color32::from_rgb(81, 107, 129);
const INK: Color32 = Color32::from_rgb(20, 31, 42);

pub(crate) fn style(phase: Phase) -> (&'static str, Color32) {
    match phase {
        Phase::Running => ("» Running", AMBER),
        Phase::Waiting => ("… Waiting", AMBER),
        Phase::Failed => ("× Failed", RED),
        Phase::Verified => ("✓ Verified", MINT),
        Phase::Cancelled => ("– Canceled", MUTED),
        Phase::Denied => ("! Denied", RED),
        Phase::Returned => ("↩ Returned", MINT),
    }
}

#[derive(Debug, Default)]
pub(crate) struct Pane {
    camera: Camera,
    framed: bool,
    pub follow: bool,
    pub focus: Option<Pos2>,
}

impl Pane {
    pub fn reset(&mut self) {
        self.framed = false;
        self.focus = None;
    }
    fn canvas(&mut self, ui: &mut Ui, bounds: Rect, latest: Option<Pos2>) -> Canvas {
        let mut scale = 1.;
        let mut home = false;
        ui.horizontal(|ui| {
            if ui.small_button("Fit").clicked() {
                self.reset();
                self.follow = false;
            }
            if ui.small_button("Home").clicked() {
                home = true;
            }
            if ui.small_button("−").clicked() {
                scale = 0.8;
            }
            ui.monospace(format!("{:.0}%", self.camera.zoom * 100.));
            if ui.small_button("+").clicked() {
                scale = 1.25;
            }
            if latest.is_some() {
                ui.checkbox(&mut self.follow, "Follow");
            }
        });
        let (response, paint) = ui.allocate_painter(ui.available_size(), Sense::click_and_drag());
        let area = response.rect;
        if !self.framed {
            self.camera.fit(area, bounds);
            self.framed = true;
        }
        if self.camera.navigate(ui, &response, bounds) || scale != 1. || home {
            self.follow = false;
        }
        if home {
            self.camera = Camera::default();
        }
        if scale != 1. {
            self.camera.zoom_at(area, area.center(), scale);
        }
        if let Some(p) = self.focus.take() {
            self.camera.center(p);
            self.camera.zoom = self.camera.zoom.max(0.8);
            self.follow = false;
        }
        if self.follow
            && let Some(p) = latest
        {
            self.camera.center(p);
        }
        paint.rect_filled(area, 8, INK);
        let origin = self.camera.project(area, Pos2::ZERO);
        let step = (24. * self.camera.zoom).clamp(15., 42.);
        let dots = |min: f32, max: f32, at: f32| {
            let start = min + (at - min).rem_euclid(step);
            (0..((max - start) / step).ceil() as usize).map(move |i| start + i as f32 * step)
        };
        for x in dots(area.left(), area.right(), origin.x) {
            for y in dots(area.top(), area.bottom(), origin.y) {
                paint.circle_filled(pos2(x, y), 1., Color32::from_rgb(45, 64, 79));
            }
        }
        Canvas {
            response,
            paint,
            origin,
            zoom: self.camera.zoom,
        }
    }
}

struct Canvas {
    response: egui::Response,
    paint: Painter,
    origin: Pos2,
    zoom: f32,
}
impl Canvas {
    fn at(&self, p: Pos2) -> Pos2 {
        self.origin + p.to_vec2() * self.zoom
    }
    fn label(&self, p: Pos2, text: &str, size: f32, color: Color32) {
        self.paint.text(
            self.at(p),
            Align2::CENTER_CENTER,
            text,
            FontId::proportional((size * self.zoom).clamp(9., 28.)),
            color,
        );
    }
    fn path(&self, points: &[Pos2], color: Color32, label: &str, highlight: bool) {
        let stroke = Stroke::new(if highlight { 2. } else { 1.2 }, color);
        let n = points.len();
        if !self.response.rect.intersects(
            Rect::from_points(&points.iter().map(|p| self.at(*p)).collect::<Vec<_>>()).expand(15.),
        ) {
            return;
        }
        for pair in points.windows(2).take(n - 2) {
            self.paint
                .line_segment([self.at(pair[0]), self.at(pair[1])], stroke);
        }
        let start = self.at(points[n - 2]);
        self.paint
            .arrow(start, self.at(points[n - 1]) - start, stroke);
        if !label.is_empty() && (self.zoom > 0.55 || highlight) {
            let mid = points[1].lerp(points[2], 0.5);
            let at = self.at(mid);
            let font = FontId::monospace((11.5 * self.zoom).clamp(9., 17.));
            let galley = self.paint.layout_no_wrap(label.into(), font, color);
            let rect = Rect::from_center_size(at, galley.size());
            self.paint.rect_filled(rect.expand(3.), 3, INK);
            self.paint.galley(rect.min, galley, color);
        }
    }
    fn card(&self, pos: Pos2, title: &str, detail: &str, color: Color32, selected: bool) -> bool {
        let rect = Rect::from_center_size(self.at(pos), vec2(220., 70.) * self.zoom);
        if !self.response.rect.intersects(rect) {
            return false;
        }
        let hover = self.response.hover_pos().is_some_and(|p| rect.contains(p));
        self.paint.rect_filled(
            rect,
            8,
            if selected {
                Color32::from_rgb(53, 43, 83)
            } else if hover {
                Color32::from_rgb(42, 65, 80)
            } else {
                Color32::from_rgb(31, 48, 63)
            },
        );
        self.paint.rect_stroke(
            rect,
            8,
            Stroke::new(
                if selected || hover { 2.5 } else { 1.2 },
                if selected { LILAC } else { color },
            ),
            StrokeKind::Inside,
        );
        if self.zoom >= 0.34 {
            let short = |s: &str| {
                if s.chars().count() > 25 {
                    format!("{}…", s.chars().take(24).collect::<String>())
                } else {
                    s.to_owned()
                }
            };
            let paint = self
                .paint
                .with_clip_rect(self.paint.clip_rect().intersect(rect));
            let font = FontId::proportional((16. * self.zoom).clamp(8., 34.));
            paint.text(
                self.at(pos - vec2(0., 11.)),
                Align2::CENTER_CENTER,
                short(title),
                font,
                Color32::WHITE,
            );
            paint.text(
                self.at(pos + vec2(0., 13.)),
                Align2::CENTER_CENTER,
                short(detail),
                FontId::monospace((12. * self.zoom).clamp(7., 27.)),
                if selected { LILAC } else { color },
            );
        }
        if hover {
            self.response
                .clone()
                .on_hover_text(format!("{title}\n{detail}"));
        }
        hover && (self.response.clicked() || self.response.double_clicked())
    }
}

#[derive(Debug, Default)]
pub(crate) struct DefinitionPane {
    pub pane: Pane,
    pub data: bool,
    pub fold: bool,
}

impl DefinitionPane {
    pub fn draw(
        &mut self,
        ui: &mut Ui,
        graph: &Graph,
        replay: Option<&Replay>,
        cursor: u64,
        selected: &str,
    ) -> Option<(usize, bool)> {
        let shown = |i: usize| !self.fold || !graph.sites[i].exit;
        let bounds = Rect::from_points(
            &graph
                .sites
                .iter()
                .enumerate()
                .filter(|(i, _)| shown(*i))
                .map(|(_, n)| n.pos)
                .collect::<Vec<_>>(),
        )
        .expand2(vec2(145., 56.));
        let c = self.pane.canvas(ui, bounds, None);
        for e in &graph.links {
            if (!self.data && e.data) || !shown(e.from) || !shown(e.to) {
                continue;
            }
            let a = &graph.sites[e.from];
            let b = &graph.sites[e.to];
            let active = selected == a.name || selected == b.name;
            let color = if e.data {
                MINT
            } else if active {
                LILAC
            } else if b.kind.starts_with("Fail:") {
                RED
            } else {
                SLATE
            };
            let (p, q) = (a.pos, b.pos);
            if q.y > p.y && q.y - p.y < 145. {
                let mid = (p.y + q.y) * 0.5;
                c.path(
                    &[
                        p + vec2(0., 35.),
                        pos2(p.x, mid),
                        pos2(q.x, mid),
                        q - vec2(0., 35.),
                    ],
                    color,
                    &e.label,
                    active,
                );
            } else {
                let side = if e.data { -1. } else { 1. };
                let x = if e.data {
                    p.x.min(q.x) - 157.
                } else {
                    p.x.max(q.x) + 157.
                };
                c.path(
                    &[
                        p + vec2(110. * side, 14.),
                        pos2(x, p.y + 14.),
                        pos2(x, q.y - 14.),
                        q + vec2(110. * side, -14.),
                    ],
                    color,
                    &e.label,
                    active,
                );
            }
        }
        for (i, n) in graph.sites.iter().enumerate().filter(|(i, _)| shown(*i)) {
            let visits = replay.map_or(0, |r| {
                r.visible(cursor).filter(|v| v.site == n.name).count()
            });
            let detail = if replay.is_some() {
                format!("{} · {visits} visits", n.name)
            } else {
                format!("{} · L{}", n.name, n.line.unwrap_or(0))
            };
            let title = if n.child.is_some() {
                format!("▸ {}", n.kind)
            } else {
                n.kind.clone()
            };
            let color = if n.kind.starts_with("Fail:") {
                RED
            } else if visits > 0 {
                MINT
            } else {
                MUTED
            };
            if c.card(n.pos, &title, &detail, color, n.name == selected) {
                return Some((i, c.response.double_clicked()));
            }
        }
        None
    }
}

// Equal starts share a column. Space distinct starts by card width rather
// than milliseconds so short adjacent steps never hide one another.
fn positions(r: &Replay) -> std::collections::BTreeMap<u32, Pos2> {
    let mut last = None;
    let mut x = 0.;
    r.visits
        .iter()
        .map(|v| {
            if last.is_some_and(|t| t != v.start) {
                x += 294.;
            }
            last = Some(v.start);
            (v.id, pos2(x, v.lane as f32 * 178.))
        })
        .collect()
}

pub(crate) fn activity(
    ui: &mut Ui,
    pane: &mut Pane,
    r: &Replay,
    cursor: u64,
    selected: &str,
) -> Option<u32> {
    let coords = positions(r);
    let latest = r.visible(cursor).last().map(|v| coords[&v.id]);
    let bounds =
        Rect::from_points(&coords.values().copied().collect::<Vec<_>>()).expand2(vec2(156., 114.));
    let c = pane.canvas(ui, bounds, latest);
    for (lane, name) in ["COORDINATOR", "ANALYST 01", "ANALYST 02"]
        .iter()
        .enumerate()
    {
        let y = lane as f32 * 178.;
        c.label(pos2(-18., y - 66.), name, 16., MUTED);
        c.paint.line_segment(
            [c.at(pos2(-120., y)), c.at(pos2(bounds.right() - 32., y))],
            Stroke::new(1., SLATE),
        );
    }
    for v in r.visible(cursor) {
        let sources = if v.retry_of.is_some() {
            &[][..]
        } else {
            &v.parents[..]
        };
        for (slot, id) in sources.iter().chain(&v.retry_of).enumerate() {
            let a = coords[id] + vec2(110., 0.);
            let b = coords[&v.id] - vec2(110., 0.);
            let x = a.x
                + (b.x - a.x)
                    * if sources.len() > 1 {
                        0.35 + slot as f32 * 0.3
                    } else {
                        0.5
                    };
            let label = if v.retry_of.is_some() {
                "Retry".into()
            } else if sources.len() > 1 {
                format!("in {}", slot + 1)
            } else {
                String::new()
            };
            c.path(
                &[a, pos2(x, a.y), pos2(x, b.y), b],
                if v.retry_of.is_some() { AMBER } else { MUTED },
                &label,
                true,
            );
        }
    }
    for v in r.visible(cursor) {
        let p = coords[&v.id];
        let (state, color) = style(v.at(cursor));
        let detail = format!("{state} · {} ms", cursor.min(v.end) - v.start);
        let title = format!("#{}  {}", v.id, v.site);
        if c.card(p, &title, &detail, color, selected == v.site) {
            return Some(v.id);
        }
        if c.zoom > 0.45
            && cursor >= v.end
            && let Some(input) = v.input
        {
            c.label(
                p + vec2(0., 57.),
                &format!(
                    "{input} in · {} cached · {} out",
                    number(v.cached),
                    number(v.output)
                ),
                14.,
                MUTED,
            );
        }
    }
    None
}

pub(crate) fn number(n: Option<u64>) -> String {
    n.map_or_else(|| "unknown".into(), |n| n.to_string())
}

// Admission order is not a causal edge. Each page has fixed coordinates,
// independent of phase changes or of how many later visits have arrived.
pub(crate) const PAGE: usize = 24;

pub(crate) fn live(
    ui: &mut Ui,
    pane: &mut Pane,
    feed: &mut crate::live::Feed,
    selected: &str,
) -> Option<String> {
    let last = feed.visits.len().saturating_sub(1) / PAGE;
    let mut page = feed.page.unwrap_or(last).min(last);
    ui.horizontal(|ui| {
        if ui
            .add_enabled(page > 0, egui::Button::new("Previous"))
            .clicked()
        {
            page = page.saturating_sub(1);
            feed.page = Some(page);
            pane.reset();
            pane.follow = false;
        }
        ui.label(format!("Page {} / {}", page + 1, last + 1));
        if ui
            .add_enabled(page < last, egui::Button::new("Next"))
            .clicked()
        {
            page += 1;
            feed.page = Some(page);
            pane.reset();
        }
        if ui
            .selectable_label(feed.page.is_none(), "Latest page")
            .clicked()
        {
            feed.page = None;
            page = last;
            pane.reset();
        }
    });
    let at = |i: usize| pos2((i % 3) as f32 * 248., (i / 3) as f32 * 102.);
    let count = (feed.visits.len() - page * PAGE).min(PAGE);
    let bounds = Rect::from_min_max(Pos2::ZERO, at(PAGE - 1)).expand2(vec2(128., 52.));
    let c = pane.canvas(ui, bounds, count.checked_sub(1).map(at));
    for (i, v) in feed
        .visits
        .values()
        .skip(page * PAGE)
        .take(PAGE)
        .enumerate()
    {
        let pos = at(i);
        if !c
            .response
            .rect
            .intersects(Rect::from_center_size(c.at(pos), vec2(220., 70.) * c.zoom))
        {
            continue;
        }
        use coder_observe::stream::State;
        let phase = match v.phase {
            State::Running => Phase::Running,
            State::Waiting => Phase::Waiting,
            State::Failed => Phase::Failed,
            State::Returned => Phase::Returned,
            State::Denied => Phase::Denied,
            State::Verified => Phase::Verified,
            State::Cancelled => Phase::Cancelled,
        };
        let (state, color) = style(phase);
        let name = feed.name(v.site);
        if c.card(
            pos,
            name,
            &format!("#{}  {state}", v.id),
            color,
            name == selected,
        ) {
            return Some(name.to_owned());
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn visible_cards_do_not_overlap_and_parent_edges_point_forward() {
        for r in [
            Replay::demo(false),
            Replay::demo(true),
            Replay::interrupted(),
        ] {
            let layout = positions(&r);
            for (i, v) in r.visits.iter().enumerate() {
                let rect = |id: &u32| Rect::from_center_size(layout[id], vec2(220., 70.));
                assert!(
                    r.visits[..i]
                        .iter()
                        .all(|prior| !rect(&prior.id).intersects(rect(&v.id)))
                );
                assert!(
                    v.parents
                        .iter()
                        .chain(&v.retry_of)
                        .all(|id| rect(id).right() < rect(&v.id).left())
                );
            }
        }
    }
}
