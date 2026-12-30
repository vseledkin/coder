//! Draw linked definition and replay cards in independent, clipped viewports.

// Rust guideline compliant 2026-08-12

use crate::{camera::Camera, definition::Graph};
use coder_observe::{Phase, Replay};
use eframe::egui::{
    self, Align2, Color32, FontId, Painter, Pos2, Rect, Sense, Stroke, StrokeKind, Ui, pos2, vec2,
};

use crate::theme::Palette;

pub(crate) fn style(palette: Palette, phase: Phase) -> (&'static str, Color32) {
    match phase {
        Phase::Running => ("Running", palette.warning),
        Phase::Waiting => ("Waiting", palette.warning),
        Phase::Failed => ("Failed", palette.danger),
        Phase::Verified => ("Verified", palette.relation),
        Phase::Cancelled => ("Canceled", palette.muted),
        Phase::Denied => ("Denied", palette.danger),
        Phase::Returned => ("Returned", palette.relation),
    }
}

#[derive(Debug, Default)]
pub(crate) struct Pane {
    camera: Camera,
    framed: bool,
    full: Option<Camera>,
    pub follow: bool,
    pub focus: Option<Pos2>,
}

impl Pane {
    pub fn reset(&mut self) {
        self.framed = false;
        if self.expanded() {
            self.full = Some(Camera::default());
        }
        self.focus = None;
    }
    pub fn expanded(&self) -> bool {
        self.full.is_some()
    }
    pub fn close(&mut self) {
        self.full = None;
    }
    fn canvas(&mut self, ui: &mut Ui, bounds: Rect, latest: Option<Pos2>) -> Canvas {
        use crate::hud::{self, Action};
        let (response, paint) = ui.allocate_painter(ui.available_size(), Sense::click_and_drag());
        let area = response.rect;
        let expanded = self.expanded();
        let cam = if let Some(full) = &mut self.full {
            full.cover(area, bounds);
            full
        } else {
            if !self.framed {
                self.camera.fit(area, bounds);
                self.framed = true;
            }
            if let Some(p) = self.focus.take() {
                self.camera.center(p);
                self.camera.zoom = self.camera.zoom.max(0.94);
                self.camera.remember();
                self.follow = false;
            }
            &mut self.camera
        };
        let action = hud::toolbar(ui, response.id, area, cam.ratio(), expanded);
        let escape =
            expanded && ui.input_mut(|i| i.consume_key(egui::Modifiers::NONE, egui::Key::Escape));
        if expanded && !response.has_focus() {
            response.request_focus();
        }
        let manual = cam.navigate(ui, &response, bounds);
        if let Some(a) = action {
            cam.apply(a, area);
            response.request_focus();
            ui.ctx().request_repaint();
        }
        if !expanded {
            if manual || action.is_some_and(|a| a != Action::Expand) {
                self.follow = false;
            }
            if self.follow
                && let Some(p) = latest
            {
                cam.center(p);
            }
        }
        cam.constrain(area, bounds);
        let origin = cam.project(area, Pos2::ZERO);
        let zoom = cam.zoom;
        if escape || action == Some(Action::Close) {
            self.close();
            ui.ctx().request_repaint();
        } else if action == Some(Action::Expand) {
            self.full = Some(Camera::default());
            ui.ctx().request_repaint();
        }
        let palette = Palette::of(ui);
        paint.rect_filled(area, if expanded { 0 } else { 8 }, palette.canvas);
        let step = (24. * zoom).clamp(15., 42.);
        let dots = |min: f32, max: f32, at: f32| {
            let start = min + (at - min).rem_euclid(step);
            (0..((max - start) / step).ceil() as usize).map(move |i| start + i as f32 * step)
        };
        for x in dots(area.left(), area.right(), origin.x) {
            for y in dots(area.top(), area.bottom(), origin.y) {
                paint.circle_filled(pos2(x, y), 1., palette.line);
            }
        }
        Canvas {
            palette,
            response,
            paint,
            origin,
            zoom,
        }
    }
}

struct Canvas {
    palette: Palette,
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
            FontId::proportional((size * self.zoom).clamp(11., 28.)),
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
        let end = self.at(points[n - 1]);
        // egui derives the arrowhead size from the segment length. Cap the
        // arrow portion so long loopbacks don't sprout canvas-wide chevrons.
        let delta = end - start;
        let tip = delta.normalized() * delta.length().min(28.);
        self.paint.line_segment([start, end - tip], stroke);
        self.paint.arrow(end - tip, tip, stroke);
        if !label.is_empty() && (self.zoom > 0.65 || (highlight && self.zoom >= 0.4)) {
            let mid = points[1].lerp(points[2], 0.5);
            let at = self.at(mid);
            let font = FontId::monospace((11.5 * self.zoom).clamp(10., 17.));
            let galley = self.paint.layout_no_wrap(label.into(), font, color);
            let rect = Rect::from_center_size(at, galley.size());
            self.paint
                .rect_filled(rect.expand(3.), 3, self.palette.canvas);
            self.paint.galley(rect.min, galley, color);
        }
    }
    // Keep the indicator legible at overview zoom without covering the title.
    fn spinner(&self, ui: &Ui, pos: Pos2) -> bool {
        let area = self.response.rect.intersect(ui.clip_rect());
        let card = Rect::from_center_size(self.at(pos), vec2(220., 70.) * self.zoom);
        if !area.intersects(card) || area.width().min(area.height()) < 22. {
            return false;
        }
        let center = area.shrink(11.).clamp(card.right_top());
        self.paint.circle_filled(center, 10., self.palette.raised);
        egui::Spinner::new()
            .color(self.palette.warning)
            .paint_at(ui, Rect::from_center_size(center, vec2(18., 18.)));
        true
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
                self.palette.selected
            } else if hover {
                self.palette.soft
            } else {
                self.palette.raised
            },
        );
        self.paint.rect_stroke(
            rect,
            8,
            Stroke::new(
                if selected || hover { 2.5 } else { 1.2 },
                if selected { self.palette.accent } else { color },
            ),
            StrokeKind::Inside,
        );
        if self.zoom >= 0.34 {
            let paint = self
                .paint
                .with_clip_rect(self.paint.clip_rect().intersect(rect));
            // Fit measured glyph advances rather than guessing by character count.
            // At overview scale keep one readable title instead of two tiny lines.
            let lines = rect.height() >= 32.;
            let line = |text: &str, font: FontId, y: f32, ink: Color32| {
                let mut job = egui::text::LayoutJob::simple_singleline(text.to_owned(), font, ink);
                job.wrap = egui::text::TextWrapping::truncate_at_width(rect.width() - 10.);
                let text = paint.layout_job(job);
                let origin = rect.center() + vec2(0., y) - text.size() * 0.5;
                paint.galley(origin, text, ink);
            };
            let dy = (12. * self.zoom).max(8.);
            line(
                title,
                FontId::proportional((16. * self.zoom).clamp(12., 34.)),
                if lines { -dy } else { 0. },
                self.palette.ink,
            );
            if lines {
                let font = if self.zoom < 0.8 {
                    FontId::proportional(11.)
                } else {
                    FontId::monospace((12. * self.zoom).clamp(11., 27.))
                };
                line(
                    detail,
                    font,
                    dy,
                    if selected && color == self.palette.muted {
                        self.palette.accent
                    } else {
                        color
                    },
                );
            }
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
        active: Option<&str>,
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
        // Reserve Home for the overview. Dense programs should open with a
        // legible neighborhood instead of an entire wall of unlabeled nodes.
        if !self.pane.expanded()
            && !self.pane.framed
            && self.pane.focus.is_none()
            && graph.sites.len() > 8
            && let Some(site) = graph.sites.iter().find(|s| s.name == selected)
        {
            let room = ui.available_height().max(0.);
            self.pane.focus = Some(site.pos + vec2(0., (room * 0.28).min(180.)));
        }
        let c = self.pane.canvas(ui, bounds, None);
        for e in &graph.links {
            if (!self.data && e.data) || !shown(e.from) || !shown(e.to) {
                continue;
            }
            let a = &graph.sites[e.from];
            let b = &graph.sites[e.to];
            let active = selected == a.name || selected == b.name;
            let color = if e.data {
                c.palette.relation
            } else if active {
                c.palette.call
            } else if b.kind.starts_with("Fail:") {
                c.palette.danger
            } else {
                c.palette.faint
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
                format!(
                    "{} · {visits} visit{}",
                    n.name,
                    if visits == 1 { "" } else { "s" }
                )
            } else {
                format!("{} · L{}", n.name, n.line.unwrap_or(0))
            };
            let title = if n.child.is_some() {
                format!("+ {}", n.kind)
            } else {
                n.kind.clone()
            };
            let color = if n.kind.starts_with("Fail:") {
                c.palette.danger
            } else if visits > 0 {
                c.palette.relation
            } else {
                c.palette.muted
            };
            let clicked = c.card(n.pos, &title, &detail, color, n.name == selected);
            if active == Some(n.name.as_str()) {
                c.spinner(ui, n.pos);
            }
            if clicked {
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
                x += 266.;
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
    visit: Option<u64>,
) -> Option<u32> {
    let coords = positions(r);
    let latest = r.visible(cursor).last().map(|v| coords[&v.id]);
    let bounds =
        Rect::from_points(&coords.values().copied().collect::<Vec<_>>()).expand2(vec2(130., 114.));
    let c = pane.canvas(ui, bounds, latest);
    for (lane, name) in ["COORDINATOR", "ANALYST 01", "ANALYST 02"]
        .iter()
        .enumerate()
    {
        let y = lane as f32 * 178.;
        c.label(pos2(-18., y - 66.), name, 16., c.palette.muted);
        c.paint.line_segment(
            [c.at(pos2(-120., y)), c.at(pos2(bounds.right() - 32., y))],
            Stroke::new(1., c.palette.faint),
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
                (slot + 1).to_string()
            } else {
                String::new()
            };
            c.path(
                &[a, pos2(x, a.y), pos2(x, b.y), b],
                if v.retry_of.is_some() {
                    c.palette.warning
                } else {
                    c.palette.muted
                },
                &label,
                true,
            );
        }
    }
    for v in r.visible(cursor) {
        let p = coords[&v.id];
        let (state, color) = style(c.palette, v.at(cursor));
        let detail = format!("{state} · {} ms", cursor.min(v.end) - v.start);
        let title = format!(
            "#{}  {}",
            v.id,
            v.site.strip_prefix("Brief.").unwrap_or(&v.site)
        );
        if c.card(
            p,
            &title,
            &detail,
            color,
            visit.map_or(selected == v.site, |id| id == u64::from(v.id)),
        ) {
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
                c.palette.muted,
            );
        }
    }
    None
}

pub(crate) fn number(n: Option<u64>) -> String {
    n.map_or_else(|| "unknown".into(), |n| n.to_string())
}

pub(crate) fn live_style(
    palette: Palette,
    state: coder_observe::stream::State,
) -> (&'static str, Color32) {
    use coder_observe::stream::State;
    let phase = match state {
        State::Running => Phase::Running,
        State::Waiting => Phase::Waiting,
        State::Failed => Phase::Failed,
        State::Returned => Phase::Returned,
        State::Denied => Phase::Denied,
        State::Verified => Phase::Verified,
        State::Cancelled => Phase::Cancelled,
    };
    style(palette, phase)
}

// Wrap the Coder spine at three columns. The child of a composite occupies
// a separate band, never a step on the caller's route. This layout is for the
// single child depth of the pinned graph; it does not schedule execution.
const STEP: f32 = 296.;
const ROW: f32 = 122.;

pub(crate) fn layout(feed: &crate::live::Feed) -> std::collections::BTreeMap<u64, Pos2> {
    use crate::live::Link;
    let mut positions = std::collections::BTreeMap::new();
    let mut roots = 0;
    let mut y = 0.;
    let mut child_row = false;
    for &id in feed.visits.keys() {
        if let Some(Link::Call(parent)) = feed.incoming(id)
            && let Some(&p) = positions.get(&parent)
        {
            positions.insert(id, p + vec2(0., ROW));
            child_row = true;
        } else {
            let col = roots % 3;
            if roots > 0 && col == 0 {
                y += if child_row { 2. * ROW } else { ROW };
                child_row = false;
            }
            let col = if (roots / 3) % 2 == 0 { col } else { 2 - col };
            positions.insert(id, pos2(col as f32 * STEP, y));
            roots += 1;
        }
    }
    positions
}

pub(crate) fn live(
    ui: &mut Ui,
    pane: &mut Pane,
    feed: &crate::live::Feed,
    selected: &str,
    visit: Option<u64>,
) -> Option<u64> {
    use crate::live::Link;
    if feed.visits.is_empty() {
        ui.weak(if feed.ended && !feed.incomplete {
            "Feed closed before the first visit."
        } else if feed.incomplete {
            "History unavailable. No active visits in the snapshot."
        } else {
            "Waiting for the first visit…"
        });
        return None;
    }
    let coords = layout(feed);
    let bottom = coords.values().map(|p| p.y).fold(0., f32::max);
    let bounds = Rect::from_min_max(Pos2::ZERO, pos2(STEP * 2., bottom)).expand2(vec2(148., 62.));
    // Frame the first rows once. New visits change navigable bounds only,
    // never the camera, even when expanded or starting another prompt.
    if !pane.framed {
        let view = ui.available_size();
        let zoom = ((view.x - 20.) / bounds.width()).clamp(0.1, 1.);
        pane.camera.zoom = zoom;
        pane.camera
            .center(pos2(STEP, (view.y * 0.5 / zoom - 72.).max(0.)));
        pane.camera.remember();
        pane.framed = true;
    }
    if let Some(p) = pane.focus.take() {
        pane.full.as_mut().unwrap_or(&mut pane.camera).center(p);
    }
    let c = pane.canvas(ui, bounds, None);
    for visit in feed.visits.values() {
        let Some(edge) = feed.incoming(visit.id) else {
            continue;
        };
        let (from, call) = match edge {
            Link::Call(from) => (from, true),
            Link::Control(from) => (from, false),
        };
        let p = coords[&from];
        let q = coords[&visit.id];
        let color = match visit.phase {
            coder_observe::stream::State::Failed => c.palette.danger,
            coder_observe::stream::State::Running => c.palette.warning,
            _ if call => c.palette.call,
            _ => c.palette.relation,
        };
        let label = if call { "call" } else { "" };
        if q.y == p.y {
            let offset = vec2((q.x - p.x).signum() * 110., 0.);
            let mid = p.lerp(q, 0.5);
            c.path(&[p + offset, mid, mid, q - offset], color, label, true);
        } else if q.y - p.y > ROW && coords.values().any(|&v| v == p + vec2(0., ROW)) {
            // An outer-row composite has a child directly below it. Route
            // around the child, not through it or from the child's output.
            let side = if p.x < STEP { -1. } else { 1. };
            let x = p.x + side * 134.;
            c.path(
                &[
                    p + vec2(side * 110., 0.),
                    pos2(x, p.y),
                    pos2(x, q.y),
                    q + vec2(side * 110., 0.),
                ],
                color,
                label,
                true,
            );
        } else {
            let mid = p.lerp(q, 0.5);
            c.path(
                &[p + vec2(0., 35.), mid, mid, q - vec2(0., 35.)],
                color,
                label,
                true,
            );
        }
    }
    for v in feed.visits.values() {
        let pos = coords[&v.id];
        let (state, color) = live_style(c.palette, v.phase);
        let name = feed.name(v.site);
        if c.card(
            pos,
            name,
            &feed.duration(v.id).map_or_else(
                || format!("#{}  {state}", v.id),
                |us| {
                    if us < 1000 {
                        format!("#{} {state} · {us} µs", v.id)
                    } else {
                        format!("#{} {state} · {:.2} ms", v.id, us as f64 / 1000.)
                    }
                },
            ),
            color,
            visit.map_or(name == selected, |id| id == v.id),
        ) {
            return Some(v.id);
        }
    }
    if let Some(active) = feed.active() {
        let pos = coords[&active.id];
        if !c.spinner(ui, pos) && crate::hud::jump(ui, c.response.rect) {
            pane.full.as_mut().unwrap_or(&mut pane.camera).center(pos);
            ui.ctx().request_repaint();
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn live_navigation_only_moves_on_explicit_jump() {
        use coder_observe::stream::State;
        use egui::{Event, Id, Modifiers, PointerButton};
        let mut rows = vec![];
        for expanded in [false, true] {
            let ctx = egui::Context::default();
            let (mut writer, mut feed) = crate::live::channel(17, 512).unwrap();
            let mut pane = Pane::default();
            if expanded {
                pane.full = Some(Camera::default());
            }
            let view = Rect::from_min_size(Pos2::ZERO, vec2(800., 500.));
            let paint = |events, pane: &mut Pane, feed: &crate::live::Feed| {
                ctx.run_ui(
                    egui::RawInput {
                        events,
                        screen_rect: Some(view),
                        ..Default::default()
                    },
                    |ui| {
                        live(ui, pane, feed, "", None);
                    },
                )
                .drop_without_applying_deltas();
            };
            let jump = Id::unique("scope-jump-button");
            writer.record("Coder", "open", 1, State::Running);
            feed.poll();
            paint(vec![], &mut pane, &feed);
            let camera = pane.full.as_mut().unwrap_or(&mut pane.camera);
            camera.zoom_at(view, view.center(), 0.7);
            camera.center(pos2(100., 20.));
            let sample = |pane: &Pane| {
                let c = pane.full.as_ref().unwrap_or(&pane.camera);
                (c.unproject(view, view.center()), c.zoom, c.ratio())
            };
            paint(vec![], &mut pane, &feed);
            let initial = sample(&pane);
            assert!(ctx.read_response(jump).is_none());
            writer.record("Coder", "open", 1, State::Returned);
            for i in 2..=32 {
                writer.record("Coder", "turn", i, State::Running);
                writer.record("Coder", "turn", i, State::Returned);
            }
            writer.record("Coder", "open", 33, State::Running);
            feed.poll();
            let target = layout(&feed)[&33];
            for _ in 0..3 {
                paint(vec![], &mut pane, &feed);
            }
            assert_eq!(sample(&pane), initial);
            let mut observe = |pane: &Pane, feed: &crate::live::Feed| {
                let (center, zoom, ratio) = sample(pane);
                assert_eq!(zoom, initial.1);
                rows.push([
                    u64::from(expanded),
                    feed.active().map_or(0, |v| v.id),
                    u64::from(ctx.read_response(jump).is_some()),
                    u64::from(center == target),
                    (ratio * 100.).round() as u64,
                ]);
            };
            observe(&pane, &feed);
            let pos = ctx.read_response(jump).unwrap().rect.center();
            for pressed in [true, false] {
                paint(
                    vec![
                        Event::PointerMoved(pos),
                        Event::PointerButton {
                            pos,
                            button: PointerButton::Primary,
                            pressed,
                            modifiers: Modifiers::NONE,
                        },
                    ],
                    &mut pane,
                    &feed,
                );
            }
            for _ in 0..2 {
                paint(vec![], &mut pane, &feed);
            }
            assert_eq!(sample(&pane).0, target);
            assert!(ctx.read_response(jump).is_none());
            observe(&pane, &feed);
            writer.record("Coder", "open", 33, State::Returned);
            feed.poll();
            paint(vec![], &mut pane, &feed);
            observe(&pane, &feed);
        }
        if let Some(dir) = std::env::var_os("SCOPE_TEST_RECEIPTS") {
            let file =
                std::fs::File::create_new(std::path::Path::new(&dir).join("scopeActivity.json"))
                    .unwrap();
            serde_json::to_writer(file, &rows).unwrap();
        }
    }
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
    #[test]
    fn hud_expand_zoom_escape_restores_the_inline_camera() {
        use egui::{Event, Key, Modifiers, PointerButton};
        let ctx = egui::Context::default();
        let mut pane = Pane::default();
        let bounds = Rect::from_min_size(pos2(-60., -110.), vec2(400., 400.));
        let frame = |events, pane: &mut Pane| {
            let input = egui::RawInput {
                events,
                screen_rect: Some(Rect::from_min_size(Pos2::ZERO, vec2(800., 500.))),
                ..Default::default()
            };
            let mut area = Rect::NOTHING;
            ctx.run_ui(input, |ui| {
                area = pane.canvas(ui, bounds, None).response.rect;
            })
            .drop_without_applying_deltas();
            area
        };
        let area = frame(vec![], &mut pane);
        let click = |pos, pane: &mut Pane| {
            frame(vec![Event::PointerMoved(pos)], pane);
            for pressed in [true, false] {
                frame(
                    vec![
                        Event::PointerMoved(pos),
                        Event::PointerButton {
                            pos,
                            button: PointerButton::Primary,
                            pressed,
                            modifiers: Modifiers::NONE,
                        },
                    ],
                    pane,
                );
            }
            frame(vec![], pane);
        };
        let last = area.right_bottom() - vec2(35., 34.);
        // Use the actual minus button past the floor, then reset via the percentage.
        let zoom_out = |pane: &mut Pane| {
            for _ in 0..20 {
                click(last - vec2(142., 0.), pane);
            }
            let camera = pane.full.as_ref().unwrap_or(&pane.camera);
            assert!((camera.ratio() - 0.1).abs() < 0.00001);
            click(last - vec2(101., 0.), pane);
            let camera = pane.full.as_ref().unwrap_or(&pane.camera);
            assert!((camera.ratio() - 1.).abs() < 0.00001);
        };
        zoom_out(&mut pane);
        click(last - vec2(60., 0.), &mut pane);
        assert!((pane.camera.ratio() - 1.15).abs() < 0.001);
        let before = pane.camera.project(area, bounds.min);
        click(last, &mut pane);
        assert!(pane.expanded());
        zoom_out(&mut pane);
        click(last - vec2(60., 0.), &mut pane);
        assert!((pane.full.as_ref().unwrap().ratio() - 1.15).abs() < 0.001);
        let key = |key| Event::Key {
            key,
            physical_key: None,
            pressed: true,
            repeat: false,
            modifiers: Modifiers::NONE,
        };
        frame(vec![key(Key::Num0)], &mut pane);
        let full = pane.full.as_ref().unwrap();
        assert!((full.ratio() - 1.).abs() < 0.001);
        assert!(full.project(area, bounds.min).distance(area.min) < 0.001);
        frame(vec![key(Key::Escape)], &mut pane);
        assert!(!pane.expanded());
        frame(vec![], &mut pane);
        assert_eq!(before, pane.camera.project(area, bounds.min));
    }
}
