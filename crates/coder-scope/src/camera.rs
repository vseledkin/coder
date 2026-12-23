//! Independent world-to-screen navigation for one Scope canvas.

// Rust guideline compliant 2026-08-12

use eframe::egui;

// Magnification relative to the starting fit, as in D3 Premise.
const MIN_ZOOM: f32 = 0.1;
const MAX_ZOOM: f32 = 10.0;
// Leave a small border on both axes for strokes and selection outlines.
const FIT_FILL: f32 = 0.9;
// Arrow keys move the view by the same screen distance at every scale.
const KEY_STEP: f32 = 64.0;
const STEP: f32 = 1.15;
const EDGE: f32 = 32.;

#[derive(Debug)]
pub(crate) struct Camera {
    /// World position at the viewport midpoint, independent of pane layout.
    focus: egui::Pos2,
    pub(crate) zoom: f32,
    base: f32,
    start: egui::Pos2,
    // Expanded charts use upper-left-aligned cover, not centered containment.
    cover: Option<(egui::Rect, egui::Rect)>,
}

impl Default for Camera {
    fn default() -> Self {
        Self {
            focus: egui::Pos2::ZERO,
            zoom: 1.0,
            base: 1.,
            start: egui::Pos2::ZERO,
            cover: None,
        }
    }
}

fn usable(rect: egui::Rect) -> bool {
    rect.is_positive() && rect.size().is_finite() && rect.center().is_finite()
}

impl Camera {
    pub(crate) fn project(&self, viewport: egui::Rect, world: egui::Pos2) -> egui::Pos2 {
        if !usable(viewport) {
            return egui::Pos2::ZERO;
        }
        viewport.center() + (world - self.focus) * self.zoom
    }

    pub(crate) fn unproject(&self, viewport: egui::Rect, screen: egui::Pos2) -> egui::Pos2 {
        if !usable(viewport) {
            return self.focus;
        }
        self.focus + (screen - viewport.center()) / self.zoom
    }

    /// Frame the graph or selected bounds without stretching either axis.
    pub(crate) fn fit(&mut self, viewport: egui::Rect, bounds: egui::Rect) {
        if !usable(viewport) || !usable(bounds) {
            return;
        }
        let scale = (viewport.width() / bounds.width()).min(viewport.height() / bounds.height());
        self.zoom = (scale * FIT_FILL).clamp(1. / 1024., MAX_ZOOM);
        self.focus = bounds.center();
        self.remember();
    }

    pub(crate) fn remember(&mut self) {
        self.base = self.zoom;
        self.start = self.focus;
    }

    pub(crate) fn ratio(&self) -> f32 {
        self.zoom / self.base
    }

    pub(crate) fn cover(&mut self, rect: egui::Rect, bounds: egui::Rect) {
        if !usable(rect) || !usable(bounds) {
            return;
        }
        // Growing activity must not refit the expanded camera on every visit.
        if self.cover.is_some_and(|(prior, b)| {
            prior == rect && b.min == bounds.min && b.width() == bounds.width()
        }) {
            return;
        }
        let pan = self.cover.map_or(egui::Vec2::ZERO, |(prior, b)| {
            self.project(prior, b.min) - prior.min
        });
        let ratio = self.ratio();
        self.base = (rect.width() / bounds.width()).max(rect.height() / bounds.height());
        self.zoom = self.base * ratio;
        self.cover = Some((rect, bounds));
        self.focus = bounds.min + (rect.size() * 0.5 - pan) / self.zoom;
    }

    pub(crate) fn constrain(&mut self, rect: egui::Rect, bounds: egui::Rect) {
        if !usable(rect) || !usable(bounds) {
            return;
        }
        let size = bounds.size() * self.zoom;
        let visible = rect.size().min(size).min(egui::Vec2::splat(EDGE));
        let pan = self.project(rect, bounds.min) - rect.min;
        let clamped = pan.clamp(visible - size, rect.size() - visible);
        if pan != clamped {
            // Reconstruct directly; subtracting a distant pan loses precision.
            self.center(bounds.min + (rect.size() * 0.5 - clamped) / self.zoom);
        }
    }

    pub(crate) fn apply(&mut self, action: crate::hud::Action, viewport: egui::Rect) {
        use crate::hud::Action;
        let factor = match action {
            Action::In => STEP,
            Action::Out => STEP.recip(),
            Action::Reset => self.ratio().recip(),
            Action::Recenter => {
                self.focus = self.cover.map_or(self.start, |(rect, bounds)| {
                    bounds.min + rect.size() * 0.5 / self.zoom
                });
                return;
            }
            Action::Close | Action::Expand => return,
        };
        self.zoom_at(viewport, viewport.center(), factor);
    }

    /// Focus a selection without changing the current magnification.
    pub(crate) fn center(&mut self, world: egui::Pos2) {
        if world.is_finite() {
            self.focus = world;
        }
    }

    pub(crate) fn zoom_at(&mut self, viewport: egui::Rect, pointer: egui::Pos2, factor: f32) {
        if !usable(viewport) || !pointer.is_finite() || !factor.is_finite() || factor <= 0.0 {
            return;
        }
        let zoom = (self.zoom * factor).clamp(self.base * MIN_ZOOM, self.base * MAX_ZOOM);
        if zoom == self.zoom {
            return;
        }
        // Solve for the new focus using the actual (possibly clamped) scale.
        let anchor = self.unproject(viewport, pointer);
        let focus = anchor - (pointer - viewport.center()) / zoom;
        if focus.is_finite() {
            self.focus = focus;
            self.zoom = zoom;
        }
    }

    /// Return whether manual navigation should suspend automatic following.
    pub(crate) fn navigate(
        &mut self,
        ui: &egui::Ui,
        response: &egui::Response,
        bounds: egui::Rect,
    ) -> bool {
        let viewport = response.rect;
        if !response.enabled() || !usable(viewport) {
            return false;
        }
        if response.clicked() || response.drag_started() {
            response.request_focus();
        }

        let before = (self.focus, self.zoom);
        if let Some(gesture) = ui.input(|input| input.multi_touch()) {
            // The first finger's synthetic drag must not also pan the graph.
            if viewport.contains(gesture.start_pos) {
                self.zoom_at(
                    viewport,
                    gesture.center_pos - gesture.translation_delta,
                    gesture.zoom_delta,
                );
                self.center(self.focus - gesture.translation_delta / self.zoom);
            }
        } else {
            if response.dragged_by(egui::PointerButton::Primary) {
                ui.ctx().set_cursor_icon(egui::CursorIcon::Grabbing);
                self.center(self.focus - response.drag_delta() / self.zoom);
            }
            if let Some(pointer) = response.hover_pos() {
                let (scroll, zoom) = movement(ui, response.id);
                self.zoom_at(viewport, pointer, zoom);
                self.center(self.focus - scroll / self.zoom);
            }
        }

        if response.has_focus() {
            ui.ctx().memory_mut(|memory| {
                memory.set_focus_lock_filter(
                    response.id,
                    egui::EventFilter {
                        horizontal_arrows: true,
                        vertical_arrows: true,
                        ..Default::default()
                    },
                );
            });
            if ui.input(|input| self.keyboard(input, viewport, bounds)) {
                return true;
            }
        }
        before != (self.focus, self.zoom)
    }

    fn keyboard(
        &mut self,
        input: &egui::InputState,
        viewport: egui::Rect,
        bounds: egui::Rect,
    ) -> bool {
        let mut manual = false;
        for event in &input.events {
            let egui::Event::Key {
                key,
                pressed: true,
                modifiers: egui::Modifiers::NONE,
                ..
            } = event
            else {
                continue;
            };
            use crate::hud::Action;
            let step = KEY_STEP / self.zoom;
            match key {
                egui::Key::ArrowLeft => self.center(self.focus - egui::Vec2::X * step),
                egui::Key::ArrowRight => self.center(self.focus + egui::Vec2::X * step),
                egui::Key::ArrowUp => self.center(self.focus - egui::Vec2::Y * step),
                egui::Key::ArrowDown => self.center(self.focus + egui::Vec2::Y * step),
                egui::Key::Plus | egui::Key::Equals => self.apply(Action::In, viewport),
                egui::Key::Minus => self.apply(Action::Out, viewport),
                egui::Key::Num0 => {
                    self.apply(Action::Reset, viewport);
                    self.apply(Action::Recenter, viewport);
                }
                egui::Key::Home if self.cover.is_none() && usable(bounds) => {
                    self.fit(viewport, bounds)
                }
                _ => continue,
            }
            manual = true;
        }
        manual
    }
}

// Keep smoothed scroll tails with the pane that received the original gesture.
fn movement(ui: &egui::Ui, id: egui::Id) -> (egui::Vec2, f32) {
    let key = egui::Id::unique("scope-wheel-owner");
    if ui.input(|i| {
        i.events
            .iter()
            .any(|e| matches!(e, egui::Event::MouseWheel { .. } | egui::Event::Zoom(_)))
    }) {
        ui.ctx().data_mut(|d| d.insert_temp(key, id));
    }
    if ui.ctx().data(|d| d.get_temp::<egui::Id>(key)) != Some(id) {
        return (egui::Vec2::ZERO, 1.);
    }
    ui.input_mut(|i| (std::mem::take(&mut i.smooth_scroll_delta), i.zoom_delta()))
}

#[cfg(test)]
mod tests {
    use super::{Camera, MAX_ZOOM, egui};
    use egui::{Event, Pos2, Rect, pos2, vec2};

    fn close(a: Pos2, b: Pos2) {
        assert!(a.distance(b) < 0.001, "{a:?} differs from {b:?}");
    }

    #[test]
    fn fit_and_focus_round_trip_in_offset_panes() {
        let mut camera = Camera::default();
        let bounds = Rect::from_min_max(pos2(-600.0, 90.0), pos2(200.0, 350.0));
        for size in [vec2(300.0, 500.0), vec2(800.0, 120.0)] {
            let pane = Rect::from_min_size(pos2(450.0, 110.0), size);
            camera.fit(pane, bounds);
            close(camera.project(pane, bounds.center()), pane.center());
            for point in [bounds.min, bounds.max] {
                let screen = camera.project(pane, point);
                assert!(pane.contains(screen));
                close(camera.unproject(pane, screen), point);
            }
            let zoom = camera.zoom;
            camera.center(bounds.max);
            close(camera.unproject(pane, pane.center()), bounds.max);
            assert_eq!(camera.zoom, zoom);
        }
    }

    #[test]
    fn pointer_anchor_survives_zoom_limits() {
        let pane = Rect::from_min_size(pos2(490.0, 30.0), vec2(600.0, 360.0));
        let pointer = pos2(568.0, 312.0);
        let mut camera = Camera::default();
        camera.center(pos2(110.0, -80.0));
        let anchor = camera.unproject(pane, pointer);
        for (factor, expected) in [(1.5, 1.5), (100.0, MAX_ZOOM), (0.00001, 0.1)] {
            camera.zoom_at(pane, pointer, factor);
            assert_eq!(camera.zoom, expected);
            close(camera.project(pane, anchor), pointer);
        }
    }

    #[test]
    fn invalid_inputs_leave_the_camera_usable() {
        let mut camera = Camera::default();
        let pane = Rect::from_min_size(Pos2::ZERO, vec2(200.0, 100.0));
        for invalid in [Rect::ZERO, Rect::NOTHING, Rect::EVERYTHING] {
            camera.fit(invalid, pane);
            camera.fit(pane, invalid);
            camera.zoom_at(invalid, pane.min, 2.0);
            assert!(camera.project(invalid, pane.min).is_finite());
            assert!(camera.unproject(invalid, pane.min).is_finite());
        }
        for factor in [0.0, -1.0, f32::NAN, f32::INFINITY] {
            camera.zoom_at(pane, pane.min, factor);
        }
        camera.center(pos2(f32::NAN, 0.0));
        assert_eq!(camera.zoom, 1.0);
        close(camera.project(pane, Pos2::ZERO), pane.center());
    }

    fn frame(
        ctx: &egui::Context,
        cameras: &mut [Camera; 2],
        events: Vec<Event>,
    ) -> ([Rect; 2], [bool; 2]) {
        let mut panes = [Rect::ZERO; 2];
        let mut manual = [false; 2];
        let input = egui::RawInput {
            events,
            ..Default::default()
        };
        ctx.run_ui(input, |ui| {
            for (index, camera) in cameras.iter_mut().enumerate() {
                let (response, _) =
                    ui.allocate_painter(vec2(200.0, 120.0), egui::Sense::click_and_drag());
                panes[index] = response.rect;
                manual[index] = camera.navigate(ui, &response, response.rect);
            }
        })
        .drop_without_applying_deltas();
        (panes, manual)
    }

    #[test]
    fn wheel_and_pinch_stay_in_the_hovered_pane() {
        let ctx = egui::Context::default();
        let mut cameras = [Camera::default(), Camera::default()];
        let mut frame = |events| frame(&ctx, &mut cameras, events);
        let ([first, second], _) = frame(vec![]);
        let wheel = Event::MouseWheel {
            unit: egui::MouseWheelUnit::Line,
            delta: vec2(0.0, 1.0),
            phase: egui::TouchPhase::Move,
            source: egui::MouseWheelSource::Wheel,
            modifiers: egui::Modifiers::NONE,
        };
        let moved = Event::PointerMoved(first.center());
        assert_eq!(frame(vec![moved, wheel]).1, [true, false]);
        let moved = Event::PointerMoved(second.center());
        assert_eq!(frame(vec![moved]).1, [false, false]);
        assert_eq!(frame(vec![Event::Zoom(1.5)]).1, [false, true]);
        assert_eq!(cameras[0].zoom, 1.0);
        assert!(cameras[0].focus.y < 0.);
        assert_eq!(cameras[1].zoom, 1.5);
    }

    #[test]
    fn drag_focus_routes_arrows_and_home_independently_of_hover() {
        let ctx = egui::Context::default();
        let mut cameras = [Camera::default(), Camera::default()];
        let ([first, second], _) = frame(&ctx, &mut cameras, vec![]);
        let button = |pos, pressed| Event::PointerButton {
            pos,
            button: egui::PointerButton::Primary,
            pressed,
            modifiers: egui::Modifiers::NONE,
        };
        let key = |key| Event::Key {
            key,
            physical_key: None,
            pressed: true,
            repeat: false,
            modifiers: egui::Modifiers::NONE,
        };
        let start = first.center();
        let end = start + vec2(40.0, 12.0);
        let press = vec![Event::PointerMoved(start), button(start, true)];
        frame(&ctx, &mut cameras, press);
        let drag = frame(&ctx, &mut cameras, vec![Event::PointerMoved(end)]);
        assert_eq!(drag.1, [true, false]);
        close(cameras[0].project(first, Pos2::ZERO), end);
        frame(&ctx, &mut cameras, vec![button(end, false)]);

        let arrow = vec![
            Event::PointerMoved(second.center()),
            key(egui::Key::ArrowRight),
        ];
        assert_eq!(frame(&ctx, &mut cameras, arrow).1, [true, false]);
        assert!(cameras[0].project(first, Pos2::ZERO).x < end.x);
        let home = frame(&ctx, &mut cameras, vec![key(egui::Key::Home)]);
        assert_eq!(home.1, [true, false]);
        close(cameras[0].project(first, first.center()), first.center());
        close(cameras[1].project(second, Pos2::ZERO), second.center());
    }
    #[test]
    fn expanded_navigation_matches_cover_and_independent_resets() {
        use crate::hud::Action;
        let view = Rect::from_min_size(pos2(100., 80.), vec2(800., 400.));
        let bounds = Rect::from_min_size(pos2(-40., -30.), vec2(400., 400.));
        let mut camera = Camera::default();
        camera.cover(view, bounds);
        close(camera.project(view, bounds.min), view.min);
        assert_eq!(camera.zoom, 2.);
        // The observation gate only accepts unsigned digits. Zigzag preserves
        // the sign of the origin displacement even after a scale-only reset.
        let signed = |d: f32| {
            let v = d.round() as i32;
            (v << 1) ^ (v >> 31)
        };
        let sample = |cam: &Camera| {
            let pos = cam.project(view, bounds.min) - view.min;
            [
                (cam.ratio() * 100.).round() as i32,
                (cam.zoom * 100.).round() as i32,
                signed(-pos.x),
                signed(-pos.y),
            ]
        };
        let mut rows = vec![sample(&camera)];
        for action in [
            Action::In,
            Action::Recenter,
            Action::In,
            Action::Reset,
            Action::Recenter,
        ] {
            camera.apply(action, view);
            rows.push(sample(&camera));
        }
        for action in [Action::Out, Action::In] {
            for _ in 0..48 {
                camera.apply(action, view);
            }
            camera.apply(Action::Recenter, view);
            rows.push(sample(&camera));
        }
        assert_eq!(camera.ratio(), 10.);
        camera.center(pos2(1e4, 1e4));
        camera.constrain(view, bounds);
        close(camera.project(view, bounds.max), view.min + vec2(32., 32.));
        camera.center(pos2(-1e4, -1e4));
        camera.constrain(view, bounds);
        close(camera.project(view, bounds.min), view.max - vec2(32., 32.));
        if let Some(dir) = std::env::var_os("SCOPE_TEST_RECEIPTS") {
            let file =
                std::fs::File::create_new(std::path::Path::new(&dir).join("scopeNavigation.json"))
                    .unwrap();
            serde_json::to_writer(file, &rows).unwrap();
        }
    }
}
