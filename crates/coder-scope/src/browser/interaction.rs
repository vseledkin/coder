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

#[test]
fn live_selection_during_replay() {
    let rows = background_selection();
    assert_eq!(rows.len(), 39);
    receipt("scopeBackground.json", &rows);
}

fn background_selection() -> Vec<[usize; 3]> {
    use coder_observe::stream::State;
    use scope_window::{
        dispatch::{Phase, Visit},
        packet::{Packet, Totals},
    };
    use std::{io::Write, time::Instant};

    fn feed(d: &Desktop, i: usize) -> &live::Feed {
        d.runs[i].feed.as_ref().unwrap()
    }
    fn update(site: u32, id: u64, phase: Phase, time: u64) -> [u8; 64] {
        Packet::Visit(
            Visit {
                site,
                id,
                frame: 0,
                phase,
            },
            time,
        )
        .encode()
        .unwrap()
    }
    fn snapshot(f: &live::Feed) -> [usize; 3] {
        assert!(f.visits.values().all(|v| v.phase != State::Verified));
        let last = f.visits.values().next_back().unwrap();
        let state = if f.disconnected {
            assert!(f.ended && f.active().is_none());
            assert!(matches!(f.status(), "Reconnecting…" | "Disconnected"));
            2
        } else if f.ended {
            assert!(f.active().is_none() && last.phase == State::Failed);
            assert_eq!(f.status(), "Closed");
            if f.incomplete { 6 } else { 4 }
        } else if f.active().is_some() {
            assert_eq!(f.active(), Some(last));
            assert_eq!(f.status(), "Running");
            if f.incomplete { 5 } else { 1 }
        } else {
            assert_eq!(last.phase, State::Failed);
            assert_eq!(f.status(), "Dispatch failed");
            3
        };
        [f.cursor() as usize, f.iterations as usize, state]
    }

    let tmp = tempfile::tempdir().unwrap();
    let home = tmp.path();
    fs::set_permissions(home, fs::Permissions::from_mode(0o700)).unwrap();
    let ids = ["20261220-131028-000001", "20261220-131028-000002"];
    let files = ids.map(|id| home.join("sessions").join(id).join("session.json"));
    for (i, path) in files.iter().enumerate() {
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        let record = serde_json::json!({"id":ids[i],"updated":i+1,"interactive":i==0,"agent":i==1});
        fs::write(path, record.to_string()).unwrap();
    }
    let saved_files = || {
        files.each_ref().map(|path| {
            use std::os::unix::fs::MetadataExt;
            let m = fs::symlink_metadata(path).unwrap();
            assert!(m.is_file());
            (
                m.dev(),
                m.ino(),
                m.modified().unwrap(),
                fs::read(path).unwrap(),
            )
        })
    };
    let original = saved_files();
    let entries = catalog::scan(home).unwrap();
    assert_eq!(entries.len(), 2);
    let (inbox, attach) = live::Inbox::selection_pairs();
    let mut browser = Browser::at(home.into(), false).unwrap().unwrap();
    browser.entries = entries.clone();
    browser.inbox = Some(inbox);
    let mut d = Desktop::new(vec![]);
    d.browser = Some(browser);
    let ctx = Context::default();
    theme::install(&ctx, None);
    let terminal = |i: usize| Id::unique(("scope-terminal", i));
    let saved = |i: usize| Id::unique(("scope-saved", ids[i]));
    let wait = |d: &mut Desktop, slot: usize, cursor: u64, lost: bool, ended: bool| {
        let limit = Instant::now() + Duration::from_secs(5);
        loop {
            paint(&ctx, d, vec![], None);
            if d.runs.len() > slot {
                let f = feed(d, slot);
                if (f.cursor(), f.disconnected, f.ended) == (cursor, lost, ended) {
                    break;
                }
            }
            assert!(Instant::now() < limit, "missing desktop feed transition");
        }
    };
    // Navigation alone cannot advance or rewrite either feed. Do not compare
    // wall-clock retry labels: the same transport loss can outlast its grace period.
    let committed = |f: &live::Feed| {
        let visits = f
            .visits
            .values()
            .map(|v| (*v, f.duration(v.id), f.incoming(v.id)))
            .collect::<Vec<_>>();
        (
            f.alias,
            f.cursor(),
            f.iterations,
            f.totals,
            visits,
            f.paused,
            f.disconnected,
            f.ended,
            f.incomplete,
        )
    };
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Delivery {
        Neither,
        OnlyA,
        OnlyB,
    }
    let mut prior = None;
    let mut rows = Vec::new();
    let mut observe =
        |d: &mut Desktop, current: usize, card: usize, b_visit: u64, change: Delivery| {
            // Read the settled frame, not the click frame (footer draws before the sidebar).
            let input = egui::RawInput {
                screen_rect: Some(egui::Rect::from_min_size(
                    egui::Pos2::ZERO,
                    egui::vec2(1280., 800.),
                )),
                ..Default::default()
            };
            let mut out = ctx.run_ui(input, |ui| d.draw(ui));
            out.textures_delta.clear();
            let has = |label: &str| {
                out.shapes
                    .iter()
                    .any(|s| matches!(&s.shape, egui::Shape::Text(t) if t.galley.text() == label))
            };
            assert_eq!(d.runs.len(), 2);
            let browser = d.browser.as_ref().unwrap();
            assert!(browser.entries == entries && original == saved_files());
            let selected = browser
                .selected()
                .map_or(0, |e| ids.iter().position(|id| *id == e.id).unwrap() + 1);
            assert_eq!((d.current, selected), (current, card));
            assert_eq!(has("Saved session · Offline"), card != 0);
            assert_eq!(has("No recorded activity graph"), card != 0);
            assert_eq!(has("Activity"), card == 0);
            assert!(!has("Verified"));
            if card != 0 {
                assert!(has(&format!("coder --resume {}", ids[card - 1])));
            }
            let a = feed(d, 0);
            let b = feed(d, 1);
            assert!(a.alias == Some(41) && b.alias == Some(52));
            assert_eq!((a.iterations, b.iterations), (0, 1));
            let now = [committed(a), committed(b)];
            if let Some(old) = prior.replace(now) {
                let new = prior.as_ref().unwrap();
                assert_eq!(old[0] != new[0], change == Delivery::OnlyA);
                assert_eq!(old[1] != new[1], change == Delivery::OnlyB);
            }
            for (i, id, site) in [(0, 1, 1), (1, b_visit, if b_visit == 1 { 3 } else { 12 })] {
                let run = &d.runs[i];
                assert_eq!(run.stacked, i == 1);
                assert_eq!(run.visit, Some(id));
                assert_eq!(run.selected, feed(d, i).name(site));
                assert!(run.replay.is_none());
            }
            let expired = has("Visit no longer in retained history.");
            assert_eq!(expired, card == 0 && current == 1 && b.incomplete);
            assert_eq!(has("History incomplete"), expired);
            if expired {
                assert!(!has("Input artifacts"));
            }
            if card == 0 && current == 1 && b.status() == "Dispatch failed" {
                // A connected socket is not a successful dispatch.
                assert!(has("Connected") && has("Failed"));
            }
            assert_eq!(a.visits.len(), 1);
            assert_eq!(a.visits[&1].site, 1);
            assert!(a.totals.is_none() && !a.incomplete);
            assert_eq!(b.visits.len(), if b.cursor() >= 3 { 2 } else { 1 });
            if b.incomplete {
                assert!(b.visits.contains_key(&4) && b.incoming(4).is_none());
                assert!(b.totals.is_none() && b.duration(2).is_none());
                assert_eq!(b.visits[&4].site, 3);
            } else if b.cursor() >= 3 {
                assert_eq!(b.visits[&1].phase, State::Returned);
                assert_eq!(b.duration(1), Some(10));
                assert_eq!(b.visits[&2].site, 12);
                assert_eq!(
                    b.visits[&2].phase,
                    if b.cursor() == 3 {
                        State::Running
                    } else {
                        State::Failed
                    }
                );
            }
            rows.push([d.current + 1, selected, usize::from(expired)]);
            rows.push(snapshot(a));
            rows.push(snapshot(b));
        };

    let mut a = attach(41, 0);
    a.write_all(&update(1, 1, Phase::Running, 1)).unwrap();
    wait(&mut d, 0, 1, false, false);
    let name = feed(&d, 0).name(1).to_owned();
    d.runs[0].locate(name, 1);
    let mut b = attach(52, 0);
    let first = update(3, 1, Phase::Running, 10);
    b.write_all(&first).unwrap();
    wait(&mut d, 1, 1, false, false);
    let name = feed(&d, 1).name(3).to_owned();
    d.runs[1].locate(name, 1);
    paint(&ctx, &mut d, vec![], None);
    click(&ctx, &mut d, Id::unique("scope-pane-layout"));
    observe(&mut d, 1, 0, 1, Delivery::Neither);
    click(&ctx, &mut d, terminal(0));
    let totals = Totals {
        calls: 1,
        input: Some(40),
        output: Some(2),
        ..Default::default()
    };
    let progress = [
        update(3, 1, Phase::Returned, 20),
        Packet::Totals(totals).encode().unwrap(),
        update(12, 2, Phase::Running, 30),
    ]
    .concat();
    b.write_all(&progress).unwrap();
    wait(&mut d, 1, 3, false, false);
    assert_eq!(feed(&d, 1).totals, Some(totals));
    observe(&mut d, 0, 0, 1, Delivery::OnlyB);
    click(&ctx, &mut d, terminal(1));
    let name = feed(&d, 1).name(12).to_owned();
    d.runs[1].locate(name, 2);
    observe(&mut d, 1, 0, 2, Delivery::Neither);
    click(&ctx, &mut d, terminal(0));
    drop(b);
    wait(&mut d, 1, 3, true, true);
    assert_eq!(feed(&d, 1).visits[&2].phase, State::Running);
    assert_eq!(feed(&d, 1).duration(2), None);
    observe(&mut d, 0, 0, 2, Delivery::OnlyB);

    // Exact overlap while inspecting saved metadata: only the failed close is new.
    click(&ctx, &mut d, saved(0));
    let mut b = attach(52, 0);
    b.write_all(&first).unwrap();
    b.write_all(&progress).unwrap();
    b.write_all(&update(12, 2, Phase::Failed, 47)).unwrap();
    wait(&mut d, 1, 4, false, false);
    assert_eq!(feed(&d, 1).duration(2), Some(17));
    assert_eq!(feed(&d, 1).totals, Some(totals));
    observe(&mut d, 0, 1, 2, Delivery::OnlyB);
    click(&ctx, &mut d, saved(1));
    observe(&mut d, 0, 2, 2, Delivery::Neither);
    click(&ctx, &mut d, terminal(1));
    observe(&mut d, 1, 0, 2, Delivery::Neither);
    click(&ctx, &mut d, terminal(0));
    drop(b);
    wait(&mut d, 1, 4, true, true);
    assert_eq!(feed(&d, 1).visits[&2].phase, State::Failed);
    observe(&mut d, 0, 0, 2, Delivery::OnlyB);

    // The relay omitted a complete group: 2*base > 4. The new cursor is local.
    let mut b = attach(52, 3);
    b.write_all(&update(3, 4, Phase::Running, 80)).unwrap();
    wait(&mut d, 1, 1, false, false);
    assert!(feed(&d, 1).incomplete);
    observe(&mut d, 0, 0, 2, Delivery::OnlyB);
    click(&ctx, &mut d, terminal(1));
    observe(&mut d, 1, 0, 2, Delivery::Neither);
    a.write_all(&update(1, 1, Phase::Failed, 90)).unwrap();
    a.write_all(&Packet::End.encode().unwrap()).unwrap();
    wait(&mut d, 0, 2, false, true);
    observe(&mut d, 1, 0, 2, Delivery::OnlyA);
    click(&ctx, &mut d, terminal(0));
    b.write_all(&update(3, 4, Phase::Failed, 95)).unwrap();
    b.write_all(&Packet::End.encode().unwrap()).unwrap();
    wait(&mut d, 1, 2, false, true);
    observe(&mut d, 0, 0, 2, Delivery::OnlyB);
    click(&ctx, &mut d, terminal(1));
    observe(&mut d, 1, 0, 2, Delivery::Neither);
    assert_eq!(feed(&d, 0).duration(1), Some(89));
    assert_eq!(feed(&d, 1).duration(4), Some(15));
    assert!(original == saved_files());
    rows
}

#[test]
fn desktop_attach_order() {
    use scope_window::{hub::Address, packet::Packet};
    use std::{
        io::{Read, Write},
        time::Instant,
    };

    const A: u64 = 41;
    const B: u64 = 52;
    let mut rows = Vec::new();
    // 1,2: old A and selected B. 3,4: fresh desktop, A/B and B/A.
    for case in 1..=4 {
        let tmp = tempfile::tempdir().unwrap();
        fs::set_permissions(tmp.path(), fs::Permissions::from_mode(0o700)).unwrap();
        let mut browser = Browser::at(tmp.path().into(), false).unwrap().unwrap();
        let hub = live::listen(tmp.path(), &browser.lease).unwrap();
        let (gate, attach) = hub.staged(Address::new(tmp.path()).unwrap());
        browser.inbox = Some(gate);
        let mut d = Desktop::new(vec![]);
        d.browser = Some(browser);
        let ctx = Context::default();
        theme::install(&ctx, None);
        let draw = |d: &mut Desktop| paint(&ctx, d, vec![], None);
        let alias = |s: &Scope| s.feed.as_ref().unwrap().alias.unwrap();
        let selected = |d: &Desktop| d.runs.get(d.current).map_or(0, alias) as usize;
        let slot = |d: &Desktop| d.slot(A).map_or(0, |i| i + 1);
        let open = |d: &mut Desktop, id| {
            let (writer, _) = attach(id);
            draw(d);
            assert_eq!(selected(d), id as usize);
            writer
        };
        let old = (case <= 2).then(|| open(&mut d, A));
        let mut b = (case != 3).then(|| open(&mut d, B));
        if let Some(old) = old {
            d.runs[0].feed.as_ref().unwrap().wait_for_idle_loss(old);
            assert_eq!(slot(&d), 0);
            if case == 2 {
                draw(&mut d);
            }
        }
        let prior = [case, selected(&d), slot(&d)];
        assert_eq!(
            prior,
            [[1, 52, 0], [2, 52, 1], [3, 0, 1], [4, 52, 2]][case - 1]
        );
        let (mut writer, mut witness) = attach(A);
        // Darwin can reject timeout changes once the last writer closes.
        witness
            .set_read_timeout(Some(Duration::from_secs(5)))
            .unwrap();
        let end = Packet::End.encode().unwrap();
        writer.write_all(&end).unwrap();
        drop(writer);
        let a = usize::from(case == 4);
        let limit = Instant::now() + Duration::from_secs(5);
        loop {
            draw(&mut d);
            let feed = d.runs[a].feed.as_ref().unwrap();
            assert_eq!(feed.alias, Some(A));
            if feed.ended {
                break;
            }
            assert!(Instant::now() < limit, "missing terminal exit");
        }
        let inbox = d.browser.as_ref().unwrap().inbox.as_ref().unwrap();
        assert!(matches!(inbox.rx.try_recv(), Err(TryRecvError::Empty)));
        // The duplicate descriptor shares the receive queue. Only inspect it
        // after the old feed reported loss or the actual worker delivered End.
        let mut unread = Vec::new();
        witness.read_to_end(&mut unread).unwrap();
        if case == 1 {
            assert_eq!(unread, end);
        } else {
            assert!(unread.is_empty());
        }
        let exit = [selected(&d), slot(&d), unread.len()];
        assert_eq!(
            exit,
            [[52, 1, 64], [52, 0, 0], [41, 0, 0], [41, 0, 0]][case - 1]
        );
        if b.is_none() {
            b = Some(open(&mut d, B));
        }
        assert_eq!(d.runs.len(), 2);
        let order = [
            alias(&d.runs[0]) as usize,
            alias(&d.runs[1]) as usize,
            d.current + 1,
        ];
        assert_eq!(order, if a == 0 { [41, 52, 2] } else { [52, 41, 2] });
        let feed = d.runs[a].feed.as_ref().unwrap();
        let other = d.runs[1 - a].feed.as_ref().unwrap();
        assert!(feed.ended && !feed.incomplete && !feed.pending());
        assert_eq!(feed.disconnected, case == 1);
        assert_eq!(feed.retry_since.is_some(), feed.disconnected);
        assert!(!other.ended && !other.disconnected && other.pending());
        assert_eq!(other.published_visits(), 0);
        let progress = [
            feed.published_visits() as usize,
            feed.cursor() as usize,
            other.cursor() as usize,
        ];
        assert_eq!(progress, [0, 0, 0]);

        // Reconnecting and disconnected are the same loss either side of
        // the UI grace period. Never wait for or infer the age of a label.
        let visible = |d: &mut Desktop| {
            draw(d);
            let input = egui::RawInput {
                screen_rect: Some(egui::Rect::from_min_size(
                    egui::Pos2::ZERO,
                    egui::vec2(1280., 800.),
                )),
                ..Default::default()
            };
            let mut out = ctx.run_ui(input, |ui| d.draw(ui));
            out.textures_delta.clear();
            let has = |label: &str| {
                out.shapes
                    .iter()
                    .any(|s| matches!(&s.shape, egui::Shape::Text(t) if t.galley.text() == label))
            };
            assert!(has("coder.sgl  /  TERMINAL") && has("through 0"));
            assert!(has("Live 00000034  ·  Connected"));
            let lost =
                has("Live 00000029  ·  Reconnecting…") || has("Live 00000029  ·  Disconnected");
            let closed = has("Live 00000029  ·  Closed");
            assert_eq!((lost, closed), (case == 1, case != 1));
            let footer = |label: &str| {
                out.shapes.iter().any(|s| matches!(&s.shape, egui::Shape::Text(t) if t.pos.y >= 768. && t.galley.text() == label))
            };
            let shown = match (footer("Live 00000029"), footer("Live 00000034")) {
                (true, false) => 41,
                (false, true) => 52,
                _ => panic!("ambiguous terminal footer"),
            };
            assert_eq!(shown, selected(d));
            let status = match (
                footer("Connected"),
                footer("Reconnecting…") || footer("Disconnected"),
                footer("Feed closed"),
            ) {
                (true, false, false) => 1,
                (false, true, false) => 2,
                (false, false, true) => 3,
                _ => panic!("ambiguous feed status"),
            };
            [shown, status, usize::from(closed)]
        };
        let initial = visible(&mut d);
        assert_eq!(
            initial,
            [[52, 1, 0], [52, 1, 1], [52, 1, 1], [41, 3, 1]][case - 1]
        );
        click(&ctx, &mut d, Id::unique(("scope-terminal", a)));
        let picked = visible(&mut d);
        assert_eq!(picked, if case == 1 { [41, 2, 0] } else { [41, 3, 1] });
        rows.extend([prior, exit, order, progress, initial, picked]);
        d.runs[1 - a]
            .feed
            .as_ref()
            .unwrap()
            .wait_for_idle_loss(b.unwrap());
    }
    receipt("scopeAttachOrder.json", &rows);
}
