//! Shared Semanteka-style appearance for the native workspace and both graphs.

// Rust guideline compliant 2026-08-12

use eframe::egui::{self, Color32 as Color, Stroke, Theme, ThemePreference as Choice, Ui, vec2};
use rustix::fs::{Mode, OFlags, open, openat};
use std::{
    fs::File,
    io,
    os::unix::fs::{FileExt, MetadataExt},
    path::Path,
};

#[derive(Clone, Copy)]
pub(crate) struct Palette {
    pub canvas: Color,
    pub surface: Color,
    pub raised: Color,
    pub soft: Color,
    pub line: Color,
    pub rim: Color,
    pub ink: Color,
    pub muted: Color,
    pub faint: Color,
    pub accent: Color,
    pub selected: Color,
    pub relation: Color,
    pub warning: Color,
    pub danger: Color,
    pub call: Color,
}

impl Palette {
    pub fn of(ui: &Ui) -> Self {
        Self::new(ui.visuals().dark_mode)
    }
    fn new(dark: bool) -> Self {
        let rgb = Color::from_rgb;
        if dark {
            Self {
                canvas: rgb(7, 13, 14),
                surface: rgb(13, 21, 24),
                raised: rgb(18, 30, 34),
                soft: rgb(24, 40, 44),
                line: rgb(28, 45, 50),
                rim: rgb(45, 72, 80),
                ink: rgb(238, 244, 244),
                muted: rgb(155, 176, 181),
                faint: rgb(122, 144, 150),
                accent: rgb(212, 175, 102),
                selected: rgb(40, 35, 21),
                relation: rgb(66, 207, 190),
                warning: rgb(251, 191, 36),
                danger: rgb(248, 113, 113),
                call: rgb(196, 166, 255),
            }
        } else {
            Self {
                canvas: rgb(241, 245, 245),
                surface: rgb(248, 250, 251),
                raised: rgb(255, 255, 255),
                soft: rgb(228, 236, 236),
                line: rgb(208, 222, 222),
                rim: rgb(155, 178, 178),
                ink: rgb(13, 23, 25),
                muted: rgb(56, 76, 80),
                faint: rgb(85, 106, 110),
                accent: rgb(130, 93, 25),
                selected: rgb(245, 235, 214),
                relation: rgb(12, 112, 104),
                warning: rgb(130, 80, 12),
                danger: rgb(171, 35, 68),
                call: rgb(100, 64, 156),
            }
        }
    }
}

// Install both styles, not just the currently active one. System changes
// also affect popups, floating layers, and a window opened by a relay.
pub(crate) fn install(ctx: &egui::Context, home: Option<&Path>) {
    for mode in [Theme::Light, Theme::Dark] {
        let p = Palette::new(mode == Theme::Dark);
        ctx.style_mut_of(mode, |style| {
            let v = &mut style.visuals;
            v.panel_fill = p.surface;
            v.window_fill = p.canvas;
            v.window_stroke = Stroke::new(1., p.rim);
            v.faint_bg_color = p.soft;
            v.extreme_bg_color = p.canvas;
            v.hyperlink_color = p.relation;
            v.warn_fg_color = p.warning;
            v.error_fg_color = p.danger;
            v.weak_text_color = Some(p.faint);
            v.interact_cursor = Some(egui::CursorIcon::PointingHand);
            v.selection.bg_fill = p.selected;
            v.selection.stroke = Stroke::new(1., p.accent);
            let w = &mut v.widgets;
            for (state, bg, line, ink) in [
                (&mut w.noninteractive, p.surface, p.line, p.ink),
                (&mut w.inactive, p.raised, p.line, p.muted),
                (&mut w.hovered, p.soft, p.rim, p.ink),
                (&mut w.active, p.canvas, p.accent, p.accent),
                (&mut w.open, p.selected, p.accent, p.ink),
            ] {
                state.bg_fill = bg;
                state.weak_bg_fill = bg;
                state.bg_stroke = Stroke::new(1., line);
                state.fg_stroke = Stroke::new(1., ink);
                state.corner_radius = 8.into();
            }
            style.spacing.button_padding = vec2(9., 5.);
            style.spacing.item_spacing = vec2(8., 6.);
            style.spacing.scroll.bar_width = 6.;
            style.spacing.scroll.floating_width = 6.;
        });
    }
    ctx.set_theme(home.and_then(load).unwrap_or(Choice::System));
}

const MODES: [(Choice, &str); 3] = [
    (Choice::Light, "Light"),
    (Choice::Dark, "Dark"),
    (Choice::System, "System"),
];

// Only use the browser's leased private home, never project preferences or
// Coder settings. One byte is enough; never truncate or follow an existing link.
fn preference(home: &Path, create: bool) -> io::Result<File> {
    let flags = OFlags::CLOEXEC | OFlags::NOFOLLOW | OFlags::NONBLOCK;
    let dir = File::from(open(
        home.components().as_path(),
        flags | OFlags::DIRECTORY | OFlags::RDONLY,
        Mode::empty(),
    )?);
    let parent = dir.metadata()?;
    if parent.uid() != rustix::process::geteuid().as_raw() || parent.mode() & 0o077 != 0 {
        return Err(io::ErrorKind::PermissionDenied.into());
    }
    let access = if create {
        OFlags::RDWR | OFlags::CREATE
    } else {
        OFlags::RDONLY
    };
    let file = File::from(openat(
        &dir,
        ".scope-theme",
        flags | access,
        Mode::RUSR | Mode::WUSR,
    )?);
    let meta = file.metadata()?;
    if !meta.is_file()
        || meta.nlink() != 1
        || meta.uid() != parent.uid()
        || meta.mode() & 0o077 != 0
        || meta.len() > 1
    {
        return Err(io::ErrorKind::PermissionDenied.into());
    }
    Ok(file)
}
fn load(home: &Path) -> Option<Choice> {
    let mut byte = [0];
    preference(home, false)
        .ok()?
        .read_exact_at(&mut byte, 0)
        .ok()?;
    MODES
        .iter()
        .find(|(_, label)| label.as_bytes()[0] == byte[0])
        .map(|m| m.0)
}

fn icon(p: &egui::Painter, c: egui::Pos2, mode: Choice, color: Color) {
    let s = Stroke::new(1.6, color);
    match mode {
        Choice::Light => {
            p.circle_stroke(c, 3.5, s);
            for i in 0..8 {
                let dir = egui::Vec2::angled(i as f32 * std::f32::consts::FRAC_PI_4);
                p.line_segment([c + dir * 6., c + dir * 8.5], s);
            }
        }
        Choice::Dark => {
            // Two arcs meeting at the tips of the crescent.
            let arc = |offset, start: f32, end: f32| {
                (0..=24).map(move |i| {
                    c + offset
                        + egui::Vec2::angled((start + (end - start) * i as f32 / 24.).to_radians())
                            * 7.5
                })
            };
            p.add(egui::Shape::line(
                arc(vec2(0., 0.), 0., 270.)
                    .chain(arc(vec2(7.5, -7.5), 180., 90.))
                    .collect(),
                s,
            ));
        }
        Choice::System => {
            p.rect_stroke(
                egui::Rect::from_center_size(c - vec2(0., 2.), vec2(17., 12.)),
                2,
                s,
                egui::StrokeKind::Middle,
            );
            p.line_segment([c + vec2(0., 4.), c + vec2(0., 8.)], s);
            p.line_segment([c + vec2(-4., 8.), c + vec2(4., 8.)], s);
        }
    }
}

// A pointer click should not capture arrow keys or leave a focus ring.
// Keep Tab navigation and surface feedback for keyboard users.
fn toolbar_button(ui: &Ui, id: egui::Id, rect: egui::Rect, tip: &str) -> egui::Response {
    let response = ui
        .interact(rect, id, egui::Sense::click())
        .on_hover_text(tip);
    if response.clicked_by(egui::PointerButton::Primary) {
        response.surrender_focus();
    }
    crate::hud::surface(
        ui.painter(),
        Palette::of(ui),
        rect,
        response.hovered() || response.has_focus(),
        response.is_pointer_button_down_on(),
    );
    response
}

/// Show the current arrangement; the tooltip describes the opposite layout.
pub(crate) fn pane_layout(ui: &mut Ui, stacked: bool) -> bool {
    let palette = Palette::of(ui);
    let (rect, _) = ui.allocate_exact_size(egui::Vec2::splat(34.), egui::Sense::hover());
    let tip = if stacked {
        "Show panes side by side"
    } else {
        "Stack panes vertically"
    };
    let response = toolbar_button(ui, egui::Id::unique("scope-pane-layout"), rect, tip);
    response.widget_info(|| {
        egui::WidgetInfo::selected(egui::Role::Button, true, stacked, "Stack panes")
    });
    let stroke = Stroke::new(
        1.5,
        if stacked {
            palette.accent
        } else {
            palette.muted
        },
    );
    let (offset, size) = if stacked {
        (vec2(0., 4.5), vec2(17., 6.))
    } else {
        (vec2(5., 0.), vec2(7., 15.))
    };
    for center in [rect.center() - offset, rect.center() + offset] {
        ui.painter().rect_stroke(
            egui::Rect::from_center_size(center, size),
            1.5,
            stroke,
            egui::StrokeKind::Middle,
        );
    }
    response.clicked()
}

pub(crate) fn switch(ui: &mut Ui, home: Option<&Path>) {
    let palette = Palette::of(ui);
    let current = ui.ctx().options(|o| o.theme_preference);
    let group = egui::Id::unique("scope-appearance");
    let mut choice = None;
    let (rect, _) = ui.allocate_exact_size(vec2(108., 38.), egui::Sense::hover());
    ui.painter().add(
        egui::epaint::Shadow {
            offset: [0, 2],
            blur: 3,
            spread: 0,
            color: Color::from_black_alpha(if ui.visuals().dark_mode { 128 } else { 51 }),
        }
        .as_shape(rect, egui::CornerRadius::same(10)),
    );
    ui.painter().rect_filled(rect, 10, palette.raised);
    ui.painter().rect_filled(rect.shrink(1.), 9, palette.line);
    for (i, (mode, label)) in MODES.into_iter().enumerate() {
        let area = egui::Rect::from_min_size(
            rect.min + vec2(2. + i as f32 * 35., 2.),
            egui::Vec2::splat(34.),
        );
        let id = group.with(i);
        let response = toolbar_button(ui, id, area, &format!("{label} theme"));
        response.widget_info(|| {
            egui::WidgetInfo::selected(egui::Role::RadioButton, true, current == mode, label)
        });
        if response.clicked() {
            choice = Some(i);
        }
        if response.has_focus() {
            ui.memory_mut(|m| {
                m.set_focus_lock_filter(
                    id,
                    egui::EventFilter {
                        horizontal_arrows: true,
                        vertical_arrows: true,
                        ..Default::default()
                    },
                )
            });
            use egui::Key::{ArrowDown, ArrowLeft, ArrowRight, ArrowUp};
            for (key, step) in [
                (ArrowRight, 1),
                (ArrowDown, 1),
                (ArrowLeft, 2),
                (ArrowUp, 2),
            ] {
                if ui.input_mut(|input| input.consume_key(egui::Modifiers::NONE, key)) {
                    let next = (i + step) % MODES.len();
                    choice = Some(next);
                    ui.memory_mut(|m| m.request_focus(group.with(next)));
                }
            }
        }
        icon(
            ui.painter(),
            area.center(),
            mode,
            if current == mode {
                palette.accent
            } else {
                palette.muted
            },
        );
    }
    if let Some(index) = choice
        && MODES[index].0 != current
    {
        let (next, label) = MODES[index];
        ui.ctx().set_theme(next);
        if let Some(home) = home
            && preference(home, true)
                .and_then(|f| f.write_all_at(&label.as_bytes()[..1], 0))
                .is_err()
        {
            ui.ctx().data_mut(|d| d.insert_temp(group, true));
        } else {
            ui.ctx().data_mut(|d| d.remove::<bool>(group));
        }
        ui.ctx().request_discard("appearance changed");
    }
    if ui
        .ctx()
        .data(|d| d.get_temp::<bool>(group))
        .unwrap_or_default()
    {
        ui.weak("Not saved");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{
        fs,
        os::unix::fs::{PermissionsExt, symlink},
    };

    #[test]
    fn preferences_reject_redirects_and_shared_files() {
        let tmp = tempfile::tempdir().unwrap();
        let home = tmp.path();
        fs::set_permissions(home, fs::Permissions::from_mode(0o700)).unwrap();
        let path = home.join(".scope-theme");
        let outside = home.join("other");
        fs::write(&outside, b"D").unwrap();
        fs::set_permissions(&outside, fs::Permissions::from_mode(0o600)).unwrap();
        for linked in [true, false] {
            if linked {
                symlink(&outside, &path).unwrap();
            } else {
                fs::hard_link(&outside, &path).unwrap();
            }
            assert_eq!(load(home), None);
            assert!(preference(home, true).is_err());
            fs::remove_file(&path).unwrap();
        }
        assert_eq!(fs::read(outside).unwrap(), b"D");
        fs::write(&path, b"Dark").unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o600)).unwrap();
        assert!(preference(home, true).is_err());
        fs::write(&path, b"L").unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o644)).unwrap();
        assert_eq!(load(home), None);
        assert!(preference(home, true).is_err());
    }
}
