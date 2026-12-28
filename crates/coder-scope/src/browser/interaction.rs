//! Click the actual widgets in a headless desktop with private fixture metadata.

// Rust guideline compliant 2026-08-12

use super::*;
use crate::{Desktop, Example, Scope, live, theme};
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
        rows.push([rows.len() + 1, desktop.current + 1, saved]);
    };
    let terminal = |index: usize| Id::unique(("scope-terminal", index - 1));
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
    click(&ctx, &mut desktop, terminal(1));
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
            [8, 1, 0]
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
    assert!(desktop.runs[0].feed.as_ref().unwrap().reconnecting());
    let mut stream = Address::new(tmp.path())
        .unwrap()
        .send_to(&desktop.runs[0].defs.revision, 21, 0)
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
        let feed = desktop.runs[0].feed.as_ref().unwrap();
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

#[test]
fn footer_controls_the_sidebar_and_reports_only_the_visible_feed() {
    use coder_observe::stream::State;
    use std::time::Instant;
    let tmp = tempfile::tempdir().unwrap();
    fs::set_permissions(tmp.path(), fs::Permissions::from_mode(0o700)).unwrap();
    let mut desktop = Desktop::new(vec![]);
    desktop.browser = Browser::at(tmp.path().into(), true).unwrap();
    let ctx = Context::default();
    theme::install(&ctx, None);
    let toggle = Id::unique("scope-sessions-toggle");
    let mut rows = vec![];
    let mut observe = |desktop: &mut Desktop| {
        // Inspect the actual painted labels, not the status helper's inputs.
        let input = egui::RawInput {
            screen_rect: Some(egui::Rect::from_min_size(
                egui::Pos2::ZERO,
                egui::vec2(880., 540.),
            )),
            ..Default::default()
        };
        ctx.run_ui(input.clone(), |ui| desktop.draw(ui))
            .drop_without_applying_deltas();
        let mut output = ctx.run_ui(input, |ui| desktop.draw(ui));
        output.textures_delta.clear();
        let rect = ctx.read_response(toggle).unwrap().rect;
        assert!(
            rect.left() < 10. && rect.top() >= 508. && rect.bottom() <= 540.,
            "{rect:?}"
        );
        assert!(
            (rect.width() - 25.5).abs() <= 0.5 && (rect.height() - 25.5).abs() <= 0.5,
            "{rect:?}"
        );
        let labels: Vec<_> = output
            .shapes
            .iter()
            .filter_map(|s| match &s.shape {
                egui::Shape::Text(t) if t.pos.y >= 508. => Some(t.galley.text()),
                _ => None,
            })
            .collect();
        let states = [
            "Not connected",
            "Connected",
            "Connected · Running",
            "Connected · Paused view",
            "Reconnecting…",
            "Disconnected",
            "Saved session · Offline",
            "Feed closed",
        ];
        let found: Vec<_> = states
            .iter()
            .enumerate()
            .filter(|(_, s)| labels.contains(s))
            .collect();
        assert_eq!(found.len(), 1, "{labels:?}");
        rows.push([
            usize::from(desktop.browser.as_ref().unwrap().visible()),
            found[0].0,
            usize::from(labels.contains(&"Reconnect")),
        ]);
    };
    for _ in 0..2 {
        paint(&ctx, &mut desktop, vec![], None);
    }
    observe(&mut desktop);
    // The click helper uses the larger desktop, so settle its geometry first.
    for _ in 0..2 {
        paint(&ctx, &mut desktop, vec![], None);
    }
    click(&ctx, &mut desktop, toggle);
    assert!(!desktop.browser.as_ref().unwrap().visible());
    observe(&mut desktop);
    paint(
        &ctx,
        &mut desktop,
        vec![Event::Key {
            key: egui::Key::B,
            physical_key: None,
            pressed: true,
            repeat: false,
            modifiers: egui::Modifiers::COMMAND,
        }],
        None,
    );
    assert!(desktop.browser.as_ref().unwrap().visible());
    let (mut writer, mut feed) = live::channel(42, 128).unwrap();
    feed.alias = Some(42);
    let mut scope = Scope::new(Example::Coder);
    scope.feed = Some(feed);
    desktop.runs.push(scope);
    observe(&mut desktop);
    writer.record("Coder", "ask", 1, State::Running);
    observe(&mut desktop);
    desktop.runs[0].feed.as_mut().unwrap().paused = true;
    observe(&mut desktop);
    drop(writer);
    observe(&mut desktop);
    desktop.runs[0].feed.as_mut().unwrap().retry_since =
        Some(Instant::now() - Duration::from_secs(6));
    observe(&mut desktop);
    let browser = desktop.browser.as_mut().unwrap();
    browser.pending = None;
    browser.saved = Some("20261220-131028-000001".into());
    browser.entries.push(Entry {
        id: browser.saved.clone().unwrap(),
        updated: 0,
        interactive: true,
        agent: false,
    });
    observe(&mut desktop);
    desktop.browser.as_mut().unwrap().saved = None;
    let (writer, mut feed) = live::channel(43, 128).unwrap();
    feed.alias = Some(43);
    writer.finish();
    desktop.runs[0].feed = Some(feed);
    observe(&mut desktop);
    receipt("scopeFooter.json", &rows);
}

#[test]
fn layout_button_switches_the_visible_panes_independently_of_theme() {
    let ctx = Context::default();
    theme::install(&ctx, None);
    let mut desktop = Desktop::examples();
    for _ in 0..2 {
        paint(&ctx, &mut desktop, vec![], None);
    }
    let layout = Id::unique("scope-pane-layout");
    let theme_id = |i: usize| Id::unique("scope-appearance").with(i);
    let button = ctx.read_response(layout).unwrap().rect;
    let light = ctx.read_response(theme_id(0)).unwrap().rect;
    assert!((0.0..=16.).contains(&(light.left() - button.right())));
    assert!((light.center().y - button.center().y).abs() < 1.);
    let mut rows = vec![];
    for action in [
        None,
        Some(layout),
        Some(theme_id(1)),
        Some(layout),
        Some(theme_id(0)),
        Some(theme_id(2)),
    ] {
        if let Some(id) = action {
            click(&ctx, &mut desktop, id);
        }
        let mut out = ctx.run_ui(egui::RawInput::default(), |ui| desktop.draw(ui));
        out.textures_delta.clear();
        let position = |label: &str| {
            out.shapes.iter().find_map(|s| match &s.shape {
                egui::Shape::Text(text) if text.galley.text() == label => Some(text.pos),
                _ => None,
            })
        };
        assert!(position("Stack panes").is_none());
        let delta = position("Activity").unwrap() - position("Program").unwrap();
        assert!(delta.x.max(delta.y) > 100.);
        let stacked = delta.y > delta.x;
        assert_eq!(stacked, desktop.runs[0].stacked);
        let mode = match ctx.options(|o| o.theme_preference) {
            Choice::Light => 1,
            Choice::Dark => 2,
            Choice::System => 3,
        };
        let focused = ctx.memory(|m| (0..3).any(|i| m.has_focus(theme_id(i))));
        rows.push([mode, usize::from(stacked), usize::from(focused)]);
    }
    receipt("scopeLayout.json", &rows);
    ctx.memory_mut(|m| m.request_focus(theme_id(2)));
    paint(
        &ctx,
        &mut desktop,
        vec![Event::Key {
            key: egui::Key::ArrowRight,
            physical_key: None,
            pressed: true,
            repeat: false,
            modifiers: egui::Modifiers::NONE,
        }],
        None,
    );
    assert_eq!(ctx.options(|o| o.theme_preference), Choice::Light);
}

#[test]
fn sessions_only_show_graphs_from_terminals() {
    use scope_window::hub::Address;
    use std::time::Instant;
    let tmp = tempfile::tempdir().unwrap();
    fs::set_permissions(tmp.path(), fs::Permissions::from_mode(0o700)).unwrap();
    let mut desktop = Desktop::new(vec![]);
    let mut browser = Browser::at(tmp.path().into(), true).unwrap().unwrap();
    let id = "20261220-131028-000001";
    browser.pending = None;
    browser.entries.push(Entry {
        id: id.into(),
        updated: 0,
        interactive: true,
        agent: false,
    });
    desktop.browser = Some(browser);
    let ctx = Context::default();
    theme::install(&ctx, None);
    let mut rows = vec![];
    let mut observe = |desktop: &mut Desktop| {
        paint(&ctx, desktop, vec![], None);
        let mut output = ctx.run_ui(
            egui::RawInput {
                screen_rect: Some(egui::Rect::from_min_size(
                    egui::Pos2::ZERO,
                    egui::vec2(1280., 800.),
                )),
                ..Default::default()
            },
            |ui| desktop.draw(ui),
        );
        output.textures_delta.clear();
        let labels: Vec<_> = output
            .shapes
            .iter()
            .filter_map(|s| match &s.shape {
                egui::Shape::Text(t) => Some(t.galley.text()),
                _ => None,
            })
            .collect();
        let surfaces = ["No live session", "Saved session", "coder.sgl  /  TERMINAL"];
        let shown: Vec<_> = surfaces
            .iter()
            .enumerate()
            .filter(|(_, label)| labels.contains(label))
            .collect();
        assert_eq!(shown.len(), 1, "{labels:?}");
        assert_eq!(
            labels.contains(&"Live graphs require a local Sigil program."),
            shown[0].0 == 0
        );
        assert_eq!(labels.contains(&"Program"), shown[0].0 == 2);
        assert_eq!(labels.contains(&"Activity"), shown[0].0 == 2);
        assert_eq!(
            labels.contains(&"Back to sessions"),
            shown[0].0 == 1 && desktop.runs.is_empty()
        );
        let terminals = (0..16_usize)
            .filter(|&i| {
                ctx.read_response(Id::unique(("scope-terminal", i)))
                    .is_some()
            })
            .count();
        let demo = labels.iter().any(|label| {
            label.contains("Brief /")
                || label.contains("Synthetic replay")
                || *label == "Offline examples"
        });
        rows.push([shown[0].0, terminals, usize::from(demo)]);
    };
    observe(&mut desktop);
    let saved = Id::unique(("scope-saved", id));
    click(&ctx, &mut desktop, saved);
    observe(&mut desktop);
    let revision = Scope::new(Example::Coder).defs.revision;
    let _connection = Address::new(tmp.path())
        .unwrap()
        .send_to(&revision, 81, 0)
        .unwrap();
    let limit = Instant::now() + Duration::from_secs(3);
    while desktop.runs.is_empty() {
        assert!(Instant::now() < limit, "missing terminal");
        paint(&ctx, &mut desktop, vec![], None);
        std::thread::sleep(Duration::from_millis(5));
    }
    observe(&mut desktop);
    click(&ctx, &mut desktop, saved);
    observe(&mut desktop);
    click(&ctx, &mut desktop, Id::unique(("scope-terminal", 0_usize)));
    observe(&mut desktop);
    assert_eq!(
        rows,
        [[0, 0, 0], [1, 0, 0], [2, 1, 0], [1, 1, 0], [2, 1, 0]]
    );
    receipt("scopeSessions.json", &rows);
}
