//! Click the actual widgets in a headless desktop with private fixture metadata.

// Rust guideline compliant 2026-08-12

use super::*;
use crate::{Desktop, Example, Scope, live};
use egui::{Context, Event, Id, Theme, ThemePreference as Choice};
use std::{fs::File, os::unix::fs::PermissionsExt, path::Path};

fn paint(ctx: &Context, desktop: &mut Desktop, events: Vec<Event>, os: Option<Theme>) {
    let input = egui::RawInput {
        screen_rect: Some(egui::Rect::from_min_size(
            egui::Pos2::ZERO,
            egui::vec2(1280., 800.),
        )),
        events,
        system_theme: os,
        ..Default::default()
    };
    ctx.run_ui(input, |ui| desktop.draw(ui))
        .textures_delta
        .clear();
}

fn click(ctx: &Context, desktop: &mut Desktop, id: Id) {
    let rect = ctx.read_response(id).unwrap().rect;
    // Aim at the right margin, not just the label.
    let pos = rect.right_center() - egui::vec2(8., 0.);
    for pressed in [true, false] {
        paint(
            ctx,
            desktop,
            vec![
                Event::PointerMoved(pos),
                Event::PointerButton {
                    pos,
                    button: egui::PointerButton::Primary,
                    pressed,
                    modifiers: egui::Modifiers::NONE,
                },
            ],
            None,
        );
    }
    paint(ctx, desktop, vec![], None);
}

fn receipt(name: &str, rows: &[[usize; 3]]) {
    if let Some(dir) = env::var_os("SCOPE_TEST_RECEIPTS") {
        let file = File::create_new(Path::new(&dir).join(name)).unwrap();
        serde_json::to_writer(file, rows).unwrap();
    }
}

#[test]
fn saved_rows_switch_details_and_live_rows_restore_graphs() {
    let tmp = tempfile::tempdir().unwrap();
    fs::set_permissions(tmp.path(), fs::Permissions::from_mode(0o700)).unwrap();
    let mut browser = Browser::at(tmp.path().into(), false).unwrap().unwrap();
    browser.visible = true;
    let mut desktop = Desktop::new(vec![]);
    let mut writers = Vec::new();
    for i in 1..=2 {
        let (writer, mut feed) = live::channel(i, 64).unwrap();
        feed.alias = Some(i);
        writers.push(writer);
        let mut run = Scope::new(Example::Coder);
        run.feed = Some(feed);
        desktop.runs.push(run);
        browser.entries.push(Entry {
            id: format!("20261220-131028-{i:06}"),
            updated: i as i64,
            interactive: true,
            agent: false,
        });
    }
    desktop.browser = Some(browser);
    let ctx = Context::default();
    theme::install(&ctx, None);
    for _ in 0..3 {
        paint(&ctx, &mut desktop, vec![], None);
    }
    let mut rows = vec![];
    let mut observe = |desktop: &Desktop| {
        let saved = desktop
            .browser
            .as_ref()
            .unwrap()
            .selected()
            .map_or(0, |entry| entry.id[16..].parse().unwrap());
        rows.push([rows.len() + 1, desktop.current, saved]);
    };
    let terminal = |index: usize| Id::unique(("scope-terminal", index));
    let saved = |index: usize| Id::unique(("scope-saved", format!("20261220-131028-{index:06}")));
    for id in [terminal(1), saved(1), saved(2), terminal(2), saved(1)] {
        assert!(ctx.read_response(id).unwrap().rect.width() > 225.);
        click(&ctx, &mut desktop, id);
        observe(&desktop);
    }
    let browser = desktop.browser.as_mut().unwrap();
    browser.entries.reverse();
    observe(&desktop);
    let (send, recv) = mpsc::sync_channel(1);
    desktop.browser.as_mut().unwrap().pending = Some(recv);
    send.send(Ok(vec![])).unwrap();
    paint(&ctx, &mut desktop, vec![], None);
    observe(&desktop);
    click(&ctx, &mut desktop, terminal(0));
    observe(&desktop);
    assert_eq!(
        rows,
        [
            [1, 1, 0],
            [2, 1, 1],
            [3, 1, 2],
            [4, 2, 0],
            [5, 2, 1],
            [6, 2, 1],
            [7, 2, 0],
            [8, 0, 0]
        ]
    );
    receipt("scopeSelection.json", &rows);
}

#[test]
fn appearance_switch_controls_both_styles_and_survives_restart() {
    let tmp = tempfile::tempdir().unwrap();
    fs::set_permissions(tmp.path(), fs::Permissions::from_mode(0o700)).unwrap();
    let mut desktop = Desktop::new(vec![]);
    desktop.browser = Browser::at(tmp.path().into(), false).unwrap();
    let ctx = Context::default();
    theme::install(&ctx, Some(tmp.path()));
    assert_eq!(ctx.options(|o| o.theme_preference), Choice::System);
    let mut rows = vec![];
    for _ in 0..3 {
        paint(&ctx, &mut desktop, vec![], None);
    }
    for (index, choice) in [Choice::Light, Choice::Dark, Choice::System]
        .into_iter()
        .enumerate()
    {
        click(
            &ctx,
            &mut desktop,
            Id::unique("scope-appearance").with(index),
        );
        assert_eq!(ctx.options(|o| o.theme_preference), choice);
        let fresh = Context::default();
        theme::install(&fresh, Some(tmp.path()));
        assert_eq!(fresh.options(|o| o.theme_preference), choice);
        for (os, mode) in [None, Some(Theme::Light), Some(Theme::Dark)]
            .into_iter()
            .enumerate()
        {
            paint(&ctx, &mut desktop, vec![], mode);
            let style = ctx.global_style();
            let v = &style.visuals;
            assert_eq!(ctx.theme() == Theme::Dark, v.dark_mode);
            let tone = |color: egui::Color32| if color.g() > 128 { 1 } else { 2 };
            let panel = tone(v.panel_fill);
            assert_eq!(tone(v.extreme_bg_color), panel);
            assert_eq!(tone(v.widgets.inactive.bg_fill), panel);
            assert_ne!(tone(v.text_color()), panel);
            rows.push([index + 1, os, panel]);
        }
    }
    receipt("scopeAppearance.json", &rows);
}

#[test]
fn reconnect_button_rebinds_a_lost_listener_and_keeps_the_graph() {
    use coder_observe::stream::State;
    use scope_window::{
        dispatch::{Phase, Visit},
        hub::Address,
        packet::Packet,
    };
    use std::{io::Write, time::Instant};
    let tmp = tempfile::tempdir().unwrap();
    fs::set_permissions(tmp.path(), fs::Permissions::from_mode(0o700)).unwrap();
    let mut desktop = Desktop::new(vec![]);
    let browser = Browser::at(tmp.path().into(), false).unwrap().unwrap();
    assert!(browser.inbox.is_none());
    desktop.browser = Some(browser);
    let (mut writer, mut feed) = live::channel(21, 1024).unwrap();
    feed.alias = Some(21);
    writer.record("Coder", "open", 1, State::Running);
    drop(writer);
    feed.poll();
    assert!(feed.reconnecting());
    feed.retry_since = Some(Instant::now() - Duration::from_secs(5));
    let mut scope = Scope::new(Example::Coder);
    scope.feed = Some(feed);
    desktop.runs.push(scope);
    desktop.current = 1;
    let ctx = Context::default();
    for _ in 0..3 {
        paint(&ctx, &mut desktop, vec![], None);
    }
    // Hit the rendered label, not a hard-coded desktop coordinate.
    let mut output = ctx.run_ui(egui::RawInput::default(), |ui| desktop.draw(ui));
    output.textures_delta.clear();
    let pos = output
        .shapes
        .iter()
        .find_map(|s| match &s.shape {
            egui::Shape::Text(t) if t.galley.text() == "Reconnect" => {
                Some(t.pos + t.galley.size() * 0.5)
            }
            _ => None,
        })
        .expect("repair button");
    for pressed in [true, false] {
        paint(
            &ctx,
            &mut desktop,
            vec![
                Event::PointerMoved(pos),
                Event::PointerButton {
                    pos,
                    button: egui::PointerButton::Primary,
                    pressed,
                    modifiers: egui::Modifiers::NONE,
                },
            ],
            None,
        );
    }
    assert!(desktop.browser.as_ref().unwrap().inbox.is_some());
    assert!(desktop.runs[1].feed.as_ref().unwrap().reconnecting());
    let mut stream = Address::new(tmp.path())
        .unwrap()
        .send_to(&desktop.runs[1].defs.revision, 21, 0)
        .unwrap();
    for (phase, time) in [(Phase::Running, 2), (Phase::Returned, 9)] {
        stream
            .write_all(
                &Packet::Visit(
                    Visit {
                        site: 1,
                        id: 1,
                        frame: 0,
                        phase,
                    },
                    time,
                )
                .encode()
                .unwrap(),
            )
            .unwrap();
    }
    let limit = Instant::now() + Duration::from_secs(3);
    loop {
        paint(&ctx, &mut desktop, vec![], None);
        let feed = desktop.runs[1].feed.as_ref().unwrap();
        if feed.cursor() == 2 {
            assert!(!feed.disconnected && !feed.reconnecting());
            assert_eq!(feed.visits.len(), 1);
            assert_eq!(feed.visits[&1].phase, State::Returned);
            break;
        }
        assert!(Instant::now() < limit, "missing resumed feed");
        std::thread::sleep(Duration::from_millis(5));
    }
}
