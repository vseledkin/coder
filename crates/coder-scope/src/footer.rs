//! A full-width status bar for the selected view, independent of its camera.

// Rust guideline compliant 2026-08-12

use crate::{Scope, hud, theme::Palette};
use eframe::egui::{self, Color32, Id, Rect, Sense, Stroke, Ui, pos2, vec2};

// Semanteka desktop dimensions in logical points.
const HEIGHT: f32 = 31.5;
const BUTTON: f32 = 25.5;

fn surface(ui: &Ui, p: Palette) {
    let rect = ui.max_rect();
    let rgb = Color32::from_rgb;
    let [top, mid, bottom] = if ui.visuals().dark_mode {
        [rgb(22, 35, 38), rgb(15, 24, 27), rgb(9, 15, 17)]
    } else {
        [rgb(255, 255, 255), rgb(245, 249, 249), rgb(232, 238, 239)]
    };
    let mut mesh = egui::Mesh::default();
    for (t, color) in [(0., top), (0.45, mid), (1., bottom)] {
        for x in [rect.left(), rect.right()] {
            mesh.colored_vertex(pos2(x, rect.top() + t * rect.height()), color);
        }
    }
    for i in [0, 2] {
        mesh.add_triangle(i, i + 1, i + 2);
        mesh.add_triangle(i + 2, i + 1, i + 3);
    }
    ui.painter().add(mesh);
    ui.painter()
        .hline(rect.x_range(), rect.top() + 0.5, Stroke::new(1., p.line));
}

fn toggle(ui: &mut Ui, p: Palette, open: bool, right: bool) -> bool {
    let (_, rect) = ui.allocate_space(vec2(BUTTON, BUTTON));
    let (id, label) = if right {
        (
            "scope-inspector-toggle",
            if open {
                "Close Inspector"
            } else {
                "Open Inspector"
            },
        )
    } else {
        (
            "scope-sessions-toggle",
            if open {
                "Close Sessions"
            } else {
                "Open Sessions"
            },
        )
    };
    let response = ui
        .interact(rect, Id::unique(id), Sense::click())
        .on_hover_cursor(egui::CursorIcon::PointingHand)
        .on_hover_text(if right {
            label.to_owned()
        } else {
            format!("{label} (Cmd/Ctrl+B)")
        });
    response.widget_info(|| egui::WidgetInfo::selected(egui::Role::Button, true, open, label));
    let paint = ui.painter();
    hud::surface(
        paint,
        p,
        rect,
        response.hovered(),
        response.is_pointer_button_down_on(),
    );
    if response.has_focus() {
        paint.rect_stroke(rect, 6, Stroke::new(1., p.accent), egui::StrokeKind::Inside);
    }
    // Panel icon: 18 units inside a 24-unit view box at 15 points.
    let scale = 15. / 24.;
    let icon = Rect::from_center_size(rect.center(), vec2(18., 18.) * scale);
    let stroke = Stroke::new(1.25, if open { p.accent } else { p.muted });
    paint.rect_stroke(icon, 1.25, stroke, egui::StrokeKind::Inside);
    let x = if right {
        icon.right() - 6. * scale
    } else {
        icon.left() + 6. * scale
    };
    paint.vline(x, icon.y_range(), stroke);
    response.clicked()
}

fn privacy(ui: &mut Ui, color: Color32) {
    ui.label(
        egui::RichText::new("Local only · Read-only")
            .size(10.)
            .color(color),
    );
    let (rect, _) = ui.allocate_exact_size(vec2(13., 13.), Sense::hover());
    let stroke = Stroke::new(1.1, color);
    let p = ui.painter();
    let c = rect.center();
    let shackle = (0..=12).map(|i| {
        c + vec2(0., -2.) + egui::Vec2::angled(i as f32 * std::f32::consts::PI / 12.) * 2.8
    });
    p.add(egui::Shape::line(shackle.collect(), stroke));
    p.rect_stroke(
        Rect::from_center_size(c + vec2(0., 1.5), vec2(9., 6.)),
        1.5,
        stroke,
        egui::StrokeKind::Middle,
    );
    p.circle_filled(c + vec2(0., 1.5), 0.9, color);
}

// Connection and graph state are different: an idle or paused terminal is
// still connected, while inspecting saved metadata never implies a feed.
fn status(scope: Option<&Scope>, saved: bool, p: Palette) -> (&'static str, Color32) {
    if saved {
        return ("Saved session · Offline", p.muted);
    }
    let Some(scope) = scope else {
        return ("Not connected", p.muted);
    };
    let Some(feed) = &scope.feed else {
        return (
            if scope.replay.is_some() {
                "Synthetic replay · Offline"
            } else {
                "Definition only · Offline"
            },
            p.muted,
        );
    };
    if feed.reconnecting() {
        ("Reconnecting…", p.warning)
    } else if feed.disconnected {
        ("Disconnected", p.danger)
    } else if feed.ended {
        ("Feed closed", p.muted)
    } else if feed.alias.is_none() {
        (
            if feed.paused {
                "Live fixture · Paused view"
            } else {
                "Live fixture"
            },
            p.call,
        )
    } else if feed.paused {
        ("Connected · Paused view", p.warning)
    } else if feed.active().is_some() {
        ("Connected · Running", p.relation)
    } else {
        ("Connected", p.relation)
    }
}

#[derive(Default)]
pub(super) struct Actions {
    pub toggle: bool,
    pub inspect: bool,
    pub reconnect: bool,
}

pub(super) fn draw(
    ui: &mut Ui,
    scope: Option<&Scope>,
    sidebar: Option<bool>,
    saved: bool,
    inspector: bool,
) -> Actions {
    let mut actions = Actions::default();
    let terminal = scope
        .and_then(|s| s.feed.as_ref())
        .filter(|f| f.alias.is_some() && !saved);
    let p = Palette::of(ui);
    egui::Panel::bottom("scope-footer")
        .exact_size(HEIGHT)
        .show_separator_line(false)
        .frame(egui::Frame::NONE)
        .show(ui, |ui| {
            surface(ui, p);
            ui.horizontal_centered(|ui| {
                ui.spacing_mut().item_spacing.x = 0.;
                ui.add_space(8.);
                if let Some(open) = sidebar {
                    actions.toggle = toggle(ui, p, open, false)
                        || ui.input_mut(|i| i.consume_key(egui::Modifiers::COMMAND, egui::Key::B));
                    ui.add_space(6.);
                    let (line, _) = ui.allocate_exact_size(vec2(1., 16.), Sense::hover());
                    ui.painter().rect_filled(line, 0, p.line);
                    ui.add_space(6.);
                    ui.label(egui::RichText::new("Sessions").size(10.).color(p.ink));
                    if let Some(feed) = terminal {
                        ui.add_space(6.);
                        ui.label(egui::RichText::new(feed.label()).size(10.).color(p.muted));
                    }
                }
                ui.with_layout(egui::Layout::right_to_left(egui::Align::Center), |ui| {
                    ui.spacing_mut().item_spacing.x = 6.;
                    ui.add_space(8.);
                    if scope.is_some() && !saved {
                        actions.inspect = toggle(ui, p, inspector, true);
                        ui.separator();
                    }
                    privacy(ui, p.faint);
                    ui.add_space(6.);
                    let (label, color) = status(scope, saved, p);
                    if sidebar.is_some()
                        && terminal.is_some_and(|f| f.disconnected && !f.reconnecting())
                    {
                        actions.reconnect = ui
                            .small_button("Reconnect")
                            .on_hover_text("Reopen the local listener for this terminal's relay")
                            .clicked();
                    }
                    ui.label(egui::RichText::new(label).size(10.).color(p.muted));
                    if terminal.is_some_and(|f| f.reconnecting()) {
                        ui.add(egui::Spinner::new().size(14.).color(color));
                    } else {
                        let (dot, _) = ui.allocate_exact_size(vec2(10., 10.), Sense::hover());
                        ui.painter().circle_filled(dot.center(), 3.5, color);
                    }
                });
            });
        });
    actions
}
