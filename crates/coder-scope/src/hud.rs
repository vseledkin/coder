//! Floating controls following Semanteka's expanded D3 Premise viewport.

// Rust guideline compliant 2026-08-12

use eframe::egui::{
    self, Align2, Color32, FontId, Id, Order, Painter, Rect, Sense, Stroke, StrokeKind, Ui, pos2,
    vec2,
};

use crate::theme::Palette;

const STEP: f32 = 26.;
const GAP: f32 = 4.;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Action {
    Out,
    Reset,
    In,
    Recenter,
    Expand,
    Close,
}
impl Action {
    fn label(self) -> &'static str {
        match self {
            Self::Out => "Zoom out",
            Self::In => "Zoom in",
            Self::Reset => "Reset zoom to 100%",
            Self::Recenter => "Recenter view",
            Self::Expand => "Expand chart",
            Self::Close => "Close expanded chart (Esc)",
        }
    }
}

fn shadow(p: &Painter, r: Rect, radius: u8, y: i8, blur: u8, alpha: u8) {
    let shade = egui::epaint::Shadow {
        offset: [0, y],
        blur,
        spread: 0,
        color: Color32::from_black_alpha(alpha),
    };
    p.add(shade.as_shape(r, egui::CornerRadius::same(radius)));
}

// Use a single rounded gradient mesh for the soft bevel, with inset edges.
pub(crate) fn surface(p: &Painter, palette: Palette, r: Rect, hover: bool, down: bool) {
    if down {
        p.rect_filled(r, 6, palette.soft);
        p.hline(
            r.shrink(3.).x_range(),
            r.top() + 1.,
            Stroke::new(1., palette.rim),
        );
        return;
    }
    let (a, b) = if hover {
        shadow(p, r, 6, 3, 8, 76);
        (
            palette.soft.lerp_to_gamma(palette.ink, 0.06),
            palette.raised,
        )
    } else {
        shadow(p, r, 6, 2, 5, 56);
        (
            palette.raised.lerp_to_gamma(Color32::WHITE, 0.06),
            palette.soft,
        )
    };
    let mut mesh = egui::Mesh::default();
    let offsets = [0., 0.46, 1.76, 3.70, 6.];
    for (row, (y, dx)) in offsets
        .iter()
        .zip(offsets.iter().rev())
        .map(|(&y, &dx)| (y, dx))
        .chain(
            offsets
                .iter()
                .rev()
                .zip(offsets.iter())
                .map(|(&y, &dx)| (r.height() - y, dx)),
        )
        .enumerate()
    {
        let color = a.lerp_to_gamma(b, y / r.height());
        for x in [r.left() + dx, r.right() - dx] {
            mesh.colored_vertex(pos2(x, r.top() + y), color);
        }
        if row > 0 {
            let i = row as u32 * 2;
            mesh.add_triangle(i - 2, i - 1, i);
            mesh.add_triangle(i, i - 1, i + 1);
        }
    }
    p.add(mesh);
    let edge = r.shrink(5.).x_range();
    p.hline(
        edge,
        r.top() + 0.5,
        Stroke::new(1., Color32::from_white_alpha(if hover { 18 } else { 8 })),
    );
    p.hline(
        edge,
        r.bottom() - 0.5,
        Stroke::new(1., Color32::from_black_alpha(if hover { 64 } else { 76 })),
    );
}

fn button(ui: &mut Ui, id: Id, r: Rect, action: Action, zoom: f32) -> bool {
    let response = ui
        .interact(r, id.with(action.label()), Sense::click())
        .on_hover_cursor(egui::CursorIcon::PointingHand)
        .on_hover_text(action.label());
    response.widget_info(|| egui::WidgetInfo::labeled(egui::Role::Button, true, action.label()));
    let p = ui.painter();
    let palette = Palette::of(ui);
    surface(
        p,
        palette,
        r,
        response.hovered(),
        response.is_pointer_button_down_on(),
    );
    let color = if response.hovered() {
        palette.ink
    } else {
        palette.muted
    };
    let c = r.center();
    let stroke = Stroke::new(1.2, color);
    match action {
        Action::Out | Action::In => {
            let s = Stroke::new(1.5, color);
            p.line_segment([c - vec2(4.5, 0.), c + vec2(4.5, 0.)], s);
            if action == Action::In {
                p.line_segment([c - vec2(0., 4.5), c + vec2(0., 4.5)], s);
            }
        }
        Action::Reset => {
            p.text(
                c,
                Align2::CENTER_CENTER,
                format!("{:.0}%", zoom * 100.),
                FontId::proportional(12.),
                color,
            );
        }
        Action::Recenter => {
            p.circle_stroke(c, 5.5, Stroke::new(1.4, palette.accent));
            p.circle_filled(c, 1.8, palette.accent);
        }
        Action::Close => {
            for v in [vec2(3.5, 3.5), vec2(3.5, -3.5)] {
                p.line_segment([c - v, c + v], stroke);
            }
        }
        Action::Expand => {
            for x in [-1., 1.] {
                for y in [-1., 1.] {
                    let tip = c + vec2(x, y) * 5.;
                    p.line_segment([tip, tip - vec2(3. * x, 0.)], stroke);
                    p.line_segment([tip, tip - vec2(0., 3. * y)], stroke);
                }
            }
        }
    }
    response.clicked()
}

pub(crate) fn toolbar(ui: &Ui, id: Id, bounds: Rect, zoom: f32, expanded: bool) -> Option<Action> {
    use Action::*;
    let pad = vec2(6., 5.);
    let inner = bounds.shrink(16.).shrink2(pad);
    let mut end = inner.right_bottom();
    let mut pill = Rect::NOTHING;
    let controls = [
        if expanded { Close } else { Expand },
        Recenter,
        In,
        Reset,
        Out,
    ]
    .map(|a| {
        let w = if a == Reset { 48. } else { STEP };
        if end.x - w < inner.left() && end.x < inner.right() {
            end.x = inner.right();
            end.y -= STEP + GAP;
        }
        let r = Rect::from_min_max(end - vec2(w, STEP), end);
        pill = pill.union(r);
        end.x -= w + GAP;
        (a, r)
    });
    pill = pill.expand2(pad);
    if !bounds.contains_rect(pill) {
        return None;
    }
    egui::Area::new(id.with("hud"))
        .order(Order::Foreground)
        .fixed_pos(pill.min)
        .default_size(pill.size())
        .movable(false)
        .sense(Sense::hover())
        .constrain(false)
        .fade_in(false)
        .show(ui.ctx(), |ui| {
            ui.set_min_size(pill.size());
            let p = ui.painter();
            let palette = Palette::of(ui);
            shadow(p, pill, 9, 2, 8, 64);
            p.rect(
                pill,
                9,
                palette.surface,
                Stroke::new(1., palette.line),
                StrokeKind::Inside,
            );
            let mut clicked = None;
            for (action, rect) in controls.into_iter().rev() {
                if button(ui, id, rect, action, zoom) {
                    clicked = Some(action);
                }
            }
            clicked
        })
        .inner
}

// One Activity pane is visible at a time. The target is resolved on click,
// not cached from a prior frame when a different visit may have been active.
pub(crate) fn jump(ui: &Ui, area: Rect) -> bool {
    let size = vec2(156., 32.);
    let rect = Rect::from_min_size(area.right_top() + vec2(-size.x - 12., 12.), size);
    if !area.contains_rect(rect) {
        return false;
    }
    egui::Area::new(Id::unique("scope-jump"))
        .order(Order::Foreground)
        .fixed_pos(rect.min)
        .default_size(size)
        .movable(false)
        .fade_in(false)
        .show(ui.ctx(), |ui| {
            let label = "Go to active node";
            let r = ui
                .interact(rect, Id::unique("scope-jump-button"), Sense::click())
                .on_hover_cursor(egui::CursorIcon::PointingHand);
            r.widget_info(|| egui::WidgetInfo::labeled(egui::Role::Button, true, label));
            let palette = Palette::of(ui);
            surface(
                ui.painter(),
                palette,
                rect,
                r.hovered(),
                r.is_pointer_button_down_on(),
            );
            ui.painter().text(
                rect.center(),
                Align2::CENTER_CENTER,
                label,
                FontId::proportional(14.),
                palette.accent,
            );
            r.clicked()
        })
        .inner
}
