//! Native window and Semanteka-style title strip shared by every Scope view.

// Rust guideline compliant 2026-08-12

use crate::{
    Desktop,
    theme::{self, Palette},
};
use eframe::egui::{self, Color32, Id, Rect, Sense, Ui, pos2, vec2};

const HEIGHT: f32 = 48.;
const MARK: f32 = 28.6;

// eframe accepts one RGBA image. Use the ICNS's embedded 512px PNG (ic09)
// as supplied: its Dock inset must not be applied to the header or doubled.
fn dock_png() -> Option<&'static [u8]> {
    let mut chunks = include_bytes!("../assets/icons/app/c.icns").get(8..)?;
    loop {
        let size = u32::from_be_bytes(chunks.get(4..8)?.try_into().ok()?) as usize;
        let (chunk, rest) = chunks.split_at_checked(size)?;
        let (kind, payload) = chunk.split_at_checked(8)?;
        if &kind[..4] == b"ic09" {
            return Some(payload);
        }
        chunks = rest;
    }
}

pub(super) fn viewport(mac: bool) -> egui::ViewportBuilder {
    let png: &[u8] = if mac {
        dock_png().expect("Scope's embedded ICNS must contain a 512px Dock icon")
    } else {
        include_bytes!("../assets/icons/app/c-256.png")
    };
    let icon = eframe::icon_data::from_png_bytes(png).expect("invalid embedded Scope app icon");
    let viewport = egui::ViewportBuilder::default()
        .with_title("Coder Scope")
        .with_app_id("coder-scope")
        .with_icon(icon);
    if mac {
        viewport
            .with_fullsize_content_view(true)
            .with_titlebar_shown(false)
            .with_title_shown(false)
    } else {
        viewport
    }
}

fn brand(ui: &mut Ui) {
    let id = Id::unique("scope-brand");
    let texture = ui
        .ctx()
        .data_mut(|d| d.get_temp::<egui::TextureHandle>(id))
        .unwrap_or_else(|| {
            let icon =
                eframe::icon_data::from_png_bytes(include_bytes!("../assets/icons/app/c-64.png"))
                    .expect("invalid embedded Scope brand icon");
            let pixels = egui::ColorImage::from_rgba_unmultiplied(
                [icon.width as usize, icon.height as usize],
                &icon.rgba,
            );
            let handle = ui
                .ctx()
                .load_texture("scope-brand", pixels, egui::TextureOptions::LINEAR);
            ui.ctx().data_mut(|d| d.insert_temp(id, handle.clone()));
            handle
        });
    let ink = Palette::of(ui).ink;
    let text =
        ui.painter()
            .layout_no_wrap("oder Scope".into(), egui::FontId::proportional(25.5), ink);
    let (rect, _) = ui.allocate_exact_size(
        vec2(MARK + 2. + text.size().x, MARK.max(text.size().y)),
        Sense::hover(),
    );
    let tile = Rect::from_center_size(
        rect.left_center() + vec2(MARK / 2., 0.),
        egui::Vec2::splat(MARK),
    );
    ui.painter().image(
        texture.id(),
        tile,
        Rect::from_min_max(pos2(0., 0.), pos2(1., 1.)),
        Color32::WHITE,
    );
    ui.painter().galley(
        pos2(tile.right() + 2., rect.center().y - text.size().y / 2.),
        text,
        ink,
    );
    ui.interact(rect, id, Sense::hover())
        .widget_info(|| egui::WidgetInfo::labeled(egui::Role::Label, true, "Coder Scope"));
}

fn background(ui: &Ui, rect: Rect) {
    let rgb = Color32::from_rgb;
    let colors = if ui.visuals().dark_mode {
        [rgb(22, 35, 38), rgb(15, 24, 27), rgb(9, 15, 17)]
    } else {
        [Color32::WHITE, rgb(245, 249, 249), rgb(232, 238, 239)]
    };
    let mut mesh = egui::Mesh::default();
    for (fraction, color) in [0., 0.45, 1.].into_iter().zip(colors) {
        let y = rect.top() + rect.height() * fraction;
        mesh.colored_vertex(pos2(rect.left(), y), color);
        mesh.colored_vertex(pos2(rect.right(), y), color);
    }
    for start in [0, 2] {
        mesh.add_triangle(start, start + 1, start + 2);
        mesh.add_triangle(start + 2, start + 1, start + 3);
    }
    ui.painter().add(mesh);
    ui.painter().hline(
        rect.x_range(),
        rect.bottom() - 0.5,
        egui::Stroke::new(1., Palette::of(ui).line),
    );
}

// Convert between AppKit points and egui points when the user zooms the UI.
#[cfg(target_os = "macos")]
fn traffic_lights(zoom: f32) -> Option<f32> {
    use objc2::MainThreadMarker;
    use objc2_app_kit::{NSApplication, NSWindowButton, NSWindowStyleMask};
    let app = NSApplication::sharedApplication(MainThreadMarker::new()?);
    let window = app.mainWindow()?;
    if !window.isVisible() || window.styleMask().contains(NSWindowStyleMask::FullScreen) {
        return None;
    }
    let mut right = 0_f64;
    for kind in [
        NSWindowButton::CloseButton,
        NSWindowButton::MiniaturizeButton,
        NSWindowButton::ZoomButton,
    ] {
        let Some(button) = window.standardWindowButton(kind) else {
            continue;
        };
        if button.isHiddenOrHasHiddenAncestor() {
            continue;
        }
        // SAFETY: the visible window retains its standard button hierarchy.
        // We hold the window and button on the main thread throughout this call.
        let Some(parent) = (unsafe { button.superview() }) else {
            continue;
        };
        let frame = button.frame();
        let mut center = window.frame().origin;
        center.x = 0.;
        center.y = window.frame().size.height - f64::from(HEIGHT * zoom / 2.);
        let y = parent.convertPoint_fromView(center, None).y - frame.size.height / 2.;
        if (frame.origin.y - y).abs() > 0.25 {
            let mut origin = frame.origin;
            origin.y = y;
            button.setFrameOrigin(origin);
            objc2_app_kit::NSView::setNeedsDisplay(&button, true);
        }
        let bounds = button.convertRect_toView(button.bounds(), None);
        right = right.max(bounds.origin.x + bounds.size.width);
    }
    (right > 0.).then_some(right as f32 / zoom)
}

fn brand_offset(buttons: Option<f32>) -> f32 {
    buttons.map_or(6., |edge| (edge + 12.).max(78.))
}

pub(super) fn draw(ui: &mut Ui, desktop: &mut Desktop, saved: bool, expanded: bool) {
    let fullscreen = ui.input(|i| i.viewport().fullscreen.unwrap_or(false));
    #[cfg(target_os = "macos")]
    let buttons = if fullscreen {
        None
    } else {
        traffic_lights(ui.ctx().zoom_factor())
    };
    #[cfg(not(target_os = "macos"))]
    let buttons = None;
    egui::Panel::top("workspace")
        .exact_size(HEIGHT)
        .show_separator_line(false)
        .frame(egui::Frame::NONE)
        .show(ui, |ui| {
            let rect = ui.max_rect();
            background(ui, rect);
            ui.horizontal_centered(|ui| {
                ui.spacing_mut().item_spacing.x = 7.;
                ui.add_space(brand_offset(buttons));
                brand(ui);
                if !expanded && desktop.browser.is_none() && desktop.runs.len() > 1 {
                    for i in 0..desktop.runs.len() {
                        ui.selectable_value(&mut desktop.current, i, format!("Run {}", i + 1));
                    }
                    ui.weak("Independent feeds   ·   Return is not verification");
                }
                ui.with_layout(egui::Layout::right_to_left(egui::Align::Center), |ui| {
                    ui.add_space(12.);
                    theme::switch(
                        ui,
                        desktop.browser.as_ref().map(crate::browser::Browser::home),
                    );
                    if !saved
                        && !expanded
                        && let Some(scope) = desktop.runs.get_mut(desktop.current)
                        && theme::pane_layout(ui, scope.stacked)
                    {
                        scope.stacked = !scope.stacked;
                        scope.left.pane.reset();
                        scope.right.reset();
                        ui.ctx().request_repaint();
                    }
                    let gap = ui.available_rect_before_wrap();
                    if !fullscreen && gap.is_positive() {
                        let response = ui.interact(
                            gap,
                            Id::unique("scope-title-drag"),
                            Sense::click_and_drag(),
                        );
                        if response.drag_started_by(egui::PointerButton::Primary) {
                            ui.ctx().send_viewport_cmd(egui::ViewportCommand::StartDrag);
                        } else if response.double_clicked() {
                            let maximized = ui.input(|i| i.viewport().maximized.unwrap_or(false));
                            ui.ctx()
                                .send_viewport_cmd(egui::ViewportCommand::Maximized(!maximized));
                        }
                    }
                });
            });
        });
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn supplied_icons_and_header_geometry() {
        let mut rows = vec![];
        for mac in [false, true] {
            let view = viewport(mac);
            assert_eq!(view.title.as_deref(), Some("Coder Scope"));
            assert_eq!(view.fullsize_content_view, mac.then_some(true));
            assert_eq!(view.titlebar_shown, mac.then_some(false));
            let icon = view.icon.unwrap();
            assert_eq!(icon.width, icon.height);
            assert_eq!(icon.rgba.len(), (4 * icon.width * icon.height) as usize);
            let top = icon
                .rgba
                .chunks_exact(4 * icon.width as usize)
                .position(|row| row.as_chunks::<4>().0.iter().any(|p| p[3] != 0))
                .unwrap();
            rows.push([usize::from(mac), icon.width as usize, top]);
        }
        for edge in [None, Some(58.), Some(82.)] {
            rows.push([
                2,
                edge.unwrap_or_default() as usize,
                brand_offset(edge) as usize,
            ]);
        }
        for (width, fullscreen) in [(880., false), (1400., true)] {
            let ctx = egui::Context::default();
            theme::install(&ctx, None);
            let mut desktop = Desktop::examples();
            let mut input = egui::RawInput {
                screen_rect: Some(Rect::from_min_size(egui::Pos2::ZERO, vec2(width, 600.))),
                ..Default::default()
            };
            input
                .viewports
                .get_mut(&egui::ViewportId::ROOT)
                .unwrap()
                .fullscreen = Some(fullscreen);
            let mut output = ctx.run_ui(input, |ui| desktop.draw(ui));
            output.textures_delta.clear();
            assert!(
                output.shapes.iter().any(
                    |s| matches!(&s.shape,egui::Shape::Text(t) if t.galley.text()=="oder Scope")
                )
            );
            let brand = ctx.read_response(Id::unique("scope-brand")).unwrap().rect;
            let layout = ctx
                .read_response(Id::unique("scope-pane-layout"))
                .unwrap()
                .rect;
            let mode = |i: usize| {
                ctx.read_response(Id::unique("scope-appearance").with(i))
                    .unwrap()
                    .rect
            };
            let drag = ctx.read_response(Id::unique("scope-title-drag"));
            assert_eq!(drag.is_some(), !fullscreen);
            if let Some(drag) = drag {
                assert!(brand.right() <= drag.rect.left() && drag.rect.right() <= layout.left());
            }
            assert_eq!(brand.center().y, layout.center().y);
            assert_eq!(mode(0).center().y, layout.center().y);
            assert_eq!(mode(1).left() - mode(0).right(), 1.);
            assert_eq!(mode(2).right(), width - 14.);
            rows.push([
                width as usize,
                layout.center().y as usize,
                mode(0).width() as usize,
            ]);
        }
        assert_eq!(
            rows,
            [
                [0, 256, 0],
                [1, 512, 50],
                [2, 0, 6],
                [2, 58, 78],
                [2, 82, 94],
                [880, 24, 34],
                [1400, 24, 34]
            ]
        );
        if let Some(dir) = std::env::var_os("SCOPE_TEST_RECEIPTS") {
            let file =
                std::fs::File::create_new(std::path::Path::new(&dir).join("scopeHeader.json"))
                    .unwrap();
            serde_json::to_writer(file, &rows).unwrap();
        }
    }
}
