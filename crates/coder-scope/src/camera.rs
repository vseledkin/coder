//! Independent world-to-screen navigation for one Scope canvas.

// Rust guideline compliant 2026-08-12

use eframe::egui;

// Cover a wide overview through close inspection without singular transforms.
const MIN_ZOOM: f32 = 1.0 / 1024.0;
const MAX_ZOOM: f32 = 8.0;
// Leave a small border on both axes for strokes and selection outlines.
const FIT_FILL: f32 = 0.9;
// Arrow keys move the view by the same screen distance at every scale.
const KEY_STEP: f32 = 32.0;

#[derive(Debug)]
pub(crate) struct Camera {
    /// World position at the viewport midpoint, independent of pane layout.
    focus: egui::Pos2,
    pub(crate) zoom: f32,
}

impl Default for Camera {
    fn default() -> Self {
        Self {
            focus: egui::Pos2::ZERO,
            zoom: 1.0,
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
        self.zoom = (scale * FIT_FILL).clamp(MIN_ZOOM, MAX_ZOOM);
        self.focus = bounds.center();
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
        let zoom = (self.zoom * factor).clamp(MIN_ZOOM, MAX_ZOOM);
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
            if response.hovered() && viewport.contains(gesture.center_pos) {
                self.zoom_at(viewport, gesture.center_pos, gesture.zoom_delta);
            }
        } else {
            // egui captures the drag for its original pane, even past its edge.
            let drag = response.drag_delta();
            if drag != egui::Vec2::ZERO {
                self.center(self.focus - drag / self.zoom);
            }
            if let Some(pointer) = response.hover_pos() {
                self.zoom_at(viewport, pointer, pointer_zoom(ui, viewport));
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
            let step = KEY_STEP / self.zoom;
            match key {
                egui::Key::ArrowLeft => self.center(self.focus - egui::Vec2::X * step),
                egui::Key::ArrowRight => self.center(self.focus + egui::Vec2::X * step),
                egui::Key::ArrowUp => self.center(self.focus - egui::Vec2::Y * step),
                egui::Key::ArrowDown => self.center(self.focus + egui::Vec2::Y * step),
                egui::Key::Home if usable(bounds) => self.fit(viewport, bounds),
                _ => continue,
            }
            manual = true;
        }
        manual
    }
}

// Read only current events: a smoothed wheel tail can otherwise zoom a sibling
// pane when the pointer crosses the divider. Native trackpad pinch emits Zoom.
fn pointer_zoom(ui: &egui::Ui, viewport: egui::Rect) -> f32 {
    let options = ui.ctx().options(|options| options.input_options);
    ui.input(|input| {
        let mut factor = 1.0;
        for event in &input.events {
            match event {
                egui::Event::Zoom(delta) => factor *= *delta,
                egui::Event::MouseWheel {
                    unit,
                    delta,
                    phase: egui::TouchPhase::Move,
                    ..
                } => {
                    let points = match unit {
                        egui::MouseWheelUnit::Point => 1.0,
                        egui::MouseWheelUnit::Line => options.line_scroll_speed,
                        egui::MouseWheelUnit::Page => viewport.height(),
                    };
                    factor *= (delta.y * points * options.scroll_zoom_speed).exp();
                }
                _ => {}
            }
        }
        factor
    })
}

#[cfg(test)]
mod tests {
    use super::{Camera, MAX_ZOOM, MIN_ZOOM, egui};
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
        for (factor, expected) in [(1.5, 1.5), (100.0, MAX_ZOOM), (0.00001, MIN_ZOOM)] {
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
        assert!(cameras[0].zoom > 1.0);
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
}
