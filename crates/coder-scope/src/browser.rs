//! A per-home window lease and an on-demand, read-only session list.

// Rust guideline compliant 2026-08-12

use crate::{
    catalog::{self, Entry},
    theme::{self, Palette},
};
use eframe::egui::{self, Ui, ViewportCommand};
use scope_window::Lease;
use std::{
    env, fs, io,
    os::unix::fs::DirBuilderExt,
    path::PathBuf,
    sync::mpsc::{self, Receiver, TryRecvError},
    time::Duration,
};

type Scan = io::Result<Vec<Entry>>;
pub(crate) struct Browser {
    inbox: Option<crate::live::Inbox>,
    home: PathBuf,
    lease: Lease,
    visible: bool,
    entries: Vec<Entry>,
    pending: Option<Receiver<Scan>>,
    again: bool,
    failed: bool,
    query: String,
    terminal_only: bool,
    saved: Option<String>,
}

impl Browser {
    pub(crate) fn launch(show: bool) -> io::Result<Option<Self>> {
        let home = env::var_os("CODER_HOME")
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
            .or_else(|| env::home_dir().map(|h| h.join(".coder")))
            .ok_or(io::ErrorKind::NotFound)?;
        Self::at(home, show)
    }

    fn at(home: PathBuf, show: bool) -> io::Result<Option<Self>> {
        if show && !home.try_exists()? {
            fs::DirBuilder::new()
                .recursive(true)
                .mode(0o700)
                .create(&home)?;
        }
        let Some(lease) = Lease::acquire(&home)? else {
            return Ok(None);
        };
        let inbox = show
            .then(|| crate::live::listen(&home, &lease).ok())
            .flatten();
        let mut browser = Self {
            inbox,
            home,
            lease,
            visible: show,
            entries: vec![],
            pending: None,
            again: false,
            failed: false,
            query: String::new(),
            terminal_only: false,
            saved: None,
        };
        if show {
            browser.refresh();
        }
        Ok(Some(browser))
    }

    pub(crate) fn home(&self) -> &std::path::Path {
        &self.home
    }
    pub(crate) fn incoming(&mut self) -> Option<crate::live::Incoming> {
        match self.inbox.as_ref()?.rx.try_recv() {
            Ok(incoming) => Some(incoming),
            Err(TryRecvError::Empty) => None,
            Err(TryRecvError::Disconnected) => {
                self.reconnect();
                None
            }
        }
    }
    // Rebind only the leased listener. Established feeds have their own
    // sockets and continue uninterrupted. No command is sent to an agent.
    pub(crate) fn reconnect(&mut self) {
        self.inbox = crate::live::listen(&self.home, &self.lease).ok();
    }
    pub(crate) fn reveal(&mut self) {
        self.saved = None;
        self.visible = true;
    }
    fn refresh(&mut self) {
        if self.pending.is_some() {
            self.again = true;
            return;
        }
        let home = self.home.clone();
        let (tx, rx) = mpsc::sync_channel(1);
        self.pending = Some(rx);
        let _ = std::thread::Builder::new()
            .name("scope-list".into())
            .spawn(move || {
                let _ = tx.send(catalog::scan(&home));
            });
    }

    pub(crate) fn poll(&mut self, ui: &mut Ui) -> bool {
        ui.ctx().request_repaint_after(Duration::from_millis(350));
        let requested = self.lease.requested();
        if requested {
            if self.inbox.is_none() {
                self.inbox = crate::live::listen(&self.home, &self.lease).ok();
            }
            self.visible = true;
            self.query.clear();
            self.terminal_only = false;
            self.refresh();
            ui.ctx()
                .send_viewport_cmd(ViewportCommand::Minimized(false));
            ui.ctx().send_viewport_cmd(ViewportCommand::Focus);
        }
        if let Some(rx) = &self.pending {
            match rx.try_recv() {
                Err(TryRecvError::Empty) => {
                    ui.ctx().request_repaint_after(Duration::from_millis(50))
                }
                result => {
                    self.failed = !matches!(result, Ok(Ok(_)));
                    self.entries = result.ok().and_then(Result::ok).unwrap_or_default();
                    if self.selected().is_none() {
                        self.saved = None;
                    }
                    self.pending = None;
                    if std::mem::take(&mut self.again) {
                        self.refresh();
                    }
                }
            }
        }
        requested
    }

    pub(crate) fn draw(&mut self, ui: &mut Ui, runs: &[crate::Scope], current: &mut usize) {
        let palette = Palette::of(ui);
        use egui::{Frame, Id, Margin, Panel, Rect, Stroke, vec2};
        let shortcut = ui.input_mut(|i| i.consume_key(egui::Modifiers::COMMAND, egui::Key::B));
        let mut toggle = false;
        Panel::top("workspace")
            .frame(
                Frame::NONE
                    .fill(palette.surface)
                    .inner_margin(Margin::symmetric(8, 4)),
            )
            .show(ui, |ui| {
                ui.horizontal(|ui| {
                    let button = ui
                        .selectable_label(self.visible, "Sessions")
                        .on_hover_text("Toggle Sessions (Cmd/Ctrl+B)");
                    toggle = button.clicked();
                    ui.separator();
                    ui.weak("Local only  /  Read-only");
                    if self.saved.is_some() {
                        ui.separator();
                        ui.label("Saved session");
                    } else if let Some(feed) = &runs[*current].feed {
                        ui.separator();
                        ui.monospace(feed.label());
                        ui.label(feed.status());
                    }
                    ui.with_layout(egui::Layout::right_to_left(egui::Align::Center), |ui| {
                        theme::switch(ui, Some(&self.home))
                    });
                });
            });
        if shortcut || toggle {
            self.visible = !self.visible;
            if self.visible {
                if self.inbox.is_none() {
                    self.inbox = crate::live::listen(&self.home, &self.lease).ok();
                }
                self.refresh();
            }
            ui.ctx().request_repaint();
        }
        if !self.visible {
            return;
        }
        let id = Id::unique("session-sidebar");
        let limit = (ui.available_width() - 560.).clamp(200., 500.);
        Panel::left(id)
            .resizable(true)
            .show_separator_line(false)
            .frame(Frame::NONE.fill(palette.surface).inner_margin(Margin {
                left: 1,
                right: 4,
                top: 0,
                bottom: 1,
            }))
            .default_size(280.)
            .size_range(200. ..=limit)
            .show(ui, |ui| {
                let rect = ui.max_rect();
                Frame::NONE
                    .inner_margin(Margin::symmetric(9, 8))
                    .show(ui, |ui| {
                        if self.inbox.is_none() {
                            ui.weak("Live connections unavailable");
                            if ui.button("Reconnect").clicked() {
                                self.reconnect();
                            }
                        }
                        if runs.len() > 1 {
                            ui.strong("Terminal sessions");
                            egui::ScrollArea::vertical()
                                .id_salt("live")
                                .max_height(ui.available_height() * 0.42)
                                .show(ui, |ui| {
                                    for (index, scope) in runs.iter().enumerate().rev() {
                                        let label = scope.feed.as_ref().map_or_else(
                                            || "Offline examples".into(),
                                            |f| format!("{}  ·  {}", f.label(), f.status()),
                                        );
                                        let selected = self.saved.is_none() && *current == index;
                                        if row(
                                            ui,
                                            egui::Id::unique(("scope-terminal", index)),
                                            &label,
                                            None,
                                            selected,
                                        )
                                        .clicked()
                                        {
                                            *current = index;
                                            self.saved = None;
                                        }
                                    }
                                });
                            ui.separator();
                        }
                        self.list(ui);
                    });
                let sash = Rect::from_min_size(rect.right_top(), vec2(4., rect.height() + 1.));
                let painter = ui
                    .ctx()
                    .layer_painter(egui::LayerId::new(egui::Order::Foreground, id.with("sash")));
                if ui.ctx().is_being_dragged(id.with("__resize"))
                    || ui.input(|i| {
                        i.pointer
                            .hover_pos()
                            .is_some_and(|p| sash.expand2(vec2(2., 0.)).contains(p))
                    })
                {
                    painter.rect_filled(sash, 0, palette.accent);
                } else {
                    let ink = palette.ink;
                    for x in [sash.left() + 0.5, sash.right() - 0.5] {
                        painter.vline(x, sash.y_range(), Stroke::new(1., ink.gamma_multiply(0.08)));
                    }
                    for y in [-5., 0., 5.] {
                        painter.circle_filled(
                            sash.center() + vec2(0., y),
                            1.,
                            ink.gamma_multiply(0.35),
                        );
                    }
                }
            });
    }

    fn list(&mut self, ui: &mut Ui) {
        ui.horizontal_wrapped(|ui| {
            ui.strong("Saved sessions");
            if ui.small_button("Refresh").clicked() {
                self.refresh();
            }
            if self.pending.is_some() {
                ui.spinner();
            }
        });
        ui.add_space(6.);
        ui.add(
            egui::TextEdit::singleline(&mut self.query)
                .hint_text("Filter by session ID")
                .desired_width(ui.available_width()),
        );
        ui.checkbox(&mut self.terminal_only, "Interactive only");
        ui.weak("Latest 100 · Select for details");
        ui.separator();
        if self.failed {
            ui.colored_label(Palette::of(ui).danger, "Cannot read session metadata.");
            return;
        }
        if self.entries.is_empty() {
            if self.pending.is_none() {
                ui.label("No saved sessions yet.");
            }
            return;
        }
        let filter = self.query.trim().to_ascii_lowercase();
        egui::ScrollArea::vertical()
            .auto_shrink([false, false])
            .show(ui, |ui| {
                let mut count = 0;
                for e in &self.entries {
                    if (self.terminal_only && !e.interactive) || !e.id.contains(&filter) {
                        continue;
                    }
                    count += 1;
                    let meta = format!("{}\n{}", timestamp(e), kind(e));
                    let selected = self.saved.as_ref() == Some(&e.id);
                    if row(
                        ui,
                        egui::Id::unique(("scope-saved", &e.id)),
                        &e.id,
                        Some(&meta),
                        selected,
                    )
                    .clicked()
                    {
                        self.saved = Some(e.id.clone());
                    }
                }
                if count == 0 {
                    ui.weak("No matches.");
                }
            });
    }
    fn selected(&self) -> Option<&Entry> {
        let id = self.saved.as_ref()?;
        self.entries.iter().find(|entry| &entry.id == id)
    }

    // A catalog ID is not a live alias. Never infer a feed from timestamps
    // or show the previous graph under another session's name.
    pub(crate) fn details(&mut self, ui: &mut Ui) -> bool {
        let Some(entry) = self.selected() else {
            return false;
        };
        let palette = Palette::of(ui);
        let mut back = ui.input_mut(|i| i.consume_key(egui::Modifiers::NONE, egui::Key::Escape));
        let frame = egui::Frame::NONE.fill(palette.canvas).inner_margin(24);
        egui::CentralPanel::default().frame(frame).show(ui, |ui| {
            egui::ScrollArea::vertical()
                .id_salt("saved-details")
                .show(ui, |ui| {
                    ui.set_max_width(ui.available_width().min(580.));
                    back |= ui.button("Back to graph").clicked();
                    ui.add_space(14.);
                    ui.heading("Saved session");
                    ui.add_space(8.);
                    let card = egui::Frame::NONE
                        .fill(palette.raised)
                        .corner_radius(10)
                        .stroke(egui::Stroke::new(1., palette.line))
                        .inner_margin(18);
                    card.show(ui, |ui| session_card(ui, entry));
                    ui.add_space(12.);
                    ui.strong("No recorded activity graph");
                    ui.label(concat!(
                        "Scope keeps live activity in memory only. To watch a connected ",
                        "chat, select its Live label under Terminal sessions."
                    ));
                });
        });
        if back {
            self.saved = None;
            ui.ctx().request_repaint();
        }
        true
    }
}

fn session_card(ui: &mut Ui, entry: &Entry) {
    ui.set_min_width(ui.available_width());
    ui.horizontal_wrapped(|ui| {
        ui.label(
            egui::RichText::new(&entry.id)
                .monospace()
                .size(17.)
                .color(Palette::of(ui).accent),
        );
        if ui.button("Copy ID").clicked() {
            ui.ctx().copy_text(entry.id.clone());
        }
    });
    ui.add_space(6.);
    ui.label(format!("Updated  ·  {}", timestamp(entry)));
    ui.label(kind(entry));
    ui.separator();
    ui.label("Resume in a terminal");
    let cmd = format!("coder --resume {}", entry.id);
    ui.horizontal_wrapped(|ui| {
        ui.code(&cmd);
        if ui.button("Copy command").clicked() {
            ui.ctx().copy_text(cmd);
        }
    });
}

fn kind(entry: &Entry) -> &'static str {
    match (entry.interactive, entry.agent) {
        (true, true) => "Interactive · Agent on",
        (true, false) => "Interactive · Agent off",
        (false, true) => "Non-interactive · Agent on",
        (false, false) => "Non-interactive · Agent off",
    }
}
fn timestamp(entry: &Entry) -> String {
    chrono::DateTime::from_timestamp_millis(entry.updated)
        .map(|t| {
            t.with_timezone(&chrono::Local)
                .format("%Y-%m-%d  %H:%M")
                .to_string()
        })
        .unwrap_or_else(|| "Unknown time".into())
}

// One focus target for the entire row. IDs survive filtering and resorting.
fn row(
    ui: &mut Ui,
    id: egui::Id,
    title: &str,
    meta: Option<&str>,
    selected: bool,
) -> egui::Response {
    use egui::{Align2, FontId, Sense, Stroke, StrokeKind, vec2};
    let palette = Palette::of(ui);
    let height = if meta.is_some() { 68. } else { 34. };
    let (_, rect) = ui.allocate_space(vec2(ui.available_width(), height));
    let response = ui.interact(rect, id, Sense::click());
    response.widget_info(|| egui::WidgetInfo::selected(egui::Role::Button, true, selected, title));
    if ui.is_rect_visible(rect) {
        let active = response.hovered() || response.has_focus();
        let bg = if selected {
            palette.selected
        } else if active {
            palette.soft
        } else {
            palette.raised
        };
        let border = if selected || response.has_focus() {
            palette.accent
        } else if active {
            palette.rim
        } else {
            palette.line
        };
        let p = ui.painter_at(rect);
        p.rect(rect, 8, bg, Stroke::new(1., border), StrokeKind::Inside);
        let font = if meta.is_some() {
            FontId::monospace(12.)
        } else {
            FontId::proportional(13.)
        };
        let color = if selected {
            palette.accent
        } else {
            palette.ink
        };
        let mut job = egui::text::LayoutJob::simple_singleline(title.into(), font, color);
        job.wrap = egui::text::TextWrapping::truncate_at_width((rect.width() - 18.).max(1.));
        p.galley(rect.min + vec2(9., 9.), p.layout_job(job), color);
        if let Some(text) = meta {
            p.text(
                rect.min + vec2(9., 27.),
                Align2::LEFT_TOP,
                text,
                FontId::proportional(12.),
                palette.muted,
            );
        }
    }
    response.on_hover_text(title)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    use std::os::unix::fs::{PermissionsExt, symlink};
    use std::{fs::File, path::Path};

    #[test]
    fn catalog_and_activation_receipt() {
        let root = tempfile::tempdir().unwrap();
        let home = root.path();
        fs::set_permissions(home, fs::Permissions::from_mode(0o700)).unwrap();
        let mut rows = vec![];
        let mut lease = None;
        for i in 1..=3 {
            if i == 3 {
                assert!(lease.as_mut().is_some_and(Lease::requested));
                assert!(!lease.as_mut().is_some_and(Lease::requested));
                drop(lease.take());
                assert!(Lease::acquire(home).unwrap().is_some());
                let path = home.join(".scope-window");
                let outside = home.join("outside");
                fs::rename(&path, &outside).unwrap();
                symlink(&outside, &path).unwrap();
            }
            let code = match Lease::acquire(home) {
                Ok(Some(owner)) => {
                    lease = Some(owner);
                    1
                }
                Ok(None) => 2,
                Err(_) => 0,
            };
            rows.push(vec![i, code]);
        }
        assert_eq!(rows, [vec![1, 1], vec![2, 2], vec![3, 0]]);
        let make = |n: usize, updated: i64, large: bool| {
            let mut id = format!("20261220-131028-{n:06}");
            if n == 7 && !large {
                id.replace_range(21.., "z");
            }
            let dir = home.join("sessions").join(&id);
            fs::create_dir_all(&dir).unwrap();
            let path = dir.join("session.json");
            let mut info =
                json!({"id":id,"updated":updated,"title":"never display","cwd":"never display"});
            if !large {
                match n {
                    1..=3 => {
                        info["interactive"] = json!(n != 2);
                        info["agent"] = json!(n != 1);
                    }
                    5 => info["id"] = json!("20261220-131028-000001"),
                    6 => {
                        let source = home.join("other");
                        fs::write(&source, info.to_string()).unwrap();
                        symlink(source, path).unwrap();
                        return;
                    }
                    8 => info["title"] = json!("x".repeat(65_536)),
                    _ => (),
                }
            }
            fs::write(path, info.to_string()).unwrap();
        };
        for (i, ms) in [9, 6, 9, -1, 5, 6, 7, 8, 0].into_iter().enumerate() {
            make(i + 1, ms, false);
        }
        for e in catalog::scan(home).unwrap() {
            rows.push(vec![
                4,
                e.id[16..].parse().unwrap(),
                e.updated,
                e.interactive.into(),
                e.agent.into(),
            ]);
        }
        fs::rename(home.join("sessions"), home.join("previous")).unwrap();
        for i in 0..101 {
            make(i + 1, i as i64, true);
        }
        rows.push(vec![5, catalog::scan(home).unwrap().len() as i64]);
        if let Some(dir) = env::var_os("SCOPE_TEST_RECEIPTS") {
            let file = File::create_new(Path::new(&dir).join("scopeCatalog.json")).unwrap();
            serde_json::to_writer(file, &rows).unwrap();
        }
    }
}

#[cfg(test)]
mod interaction;
