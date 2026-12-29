//! Direct goal commands share the driver's receiver, not the steering queue.

// Rust guideline compliant 2026-08-12

use super::{Guard, Input, Origin, Screen, Status, UPDATES, Update};
use crate::{
    agent,
    auth::Store,
    config::{RESPONSES, Route},
    console::Live,
    control::Control,
    goal::Goal,
    history::{Record, files},
    session::{Delivery, OpenMode, Refresh, Session},
};
use anyhow::Result;
use crossterm::event::{KeyCode, KeyEvent, KeyModifiers};
use serde_json::{Value, json};
use std::sync::mpsc;

#[derive(Clone, Copy, PartialEq)]
enum Cut {
    Fresh,
    RetiredBeforeBegin,
    RetiredBeforePaint,
    Busy,
    BeforeBegin,
    BeforePaint,
}

fn enter(screen: &mut Screen, command: &str, tx: &mpsc::Sender<Input>, control: &Control) {
    screen.set_input(command.into());
    screen.menu_closed = true;
    assert!(screen.key(
        KeyEvent::new(KeyCode::Enter, KeyModifiers::NONE),
        tx,
        &control.cancelled,
    ));
    assert!(screen.queued.lines().is_empty());
}

fn run(cut: Cut, command: &str, rows: &mut Vec<[u64; 8]>) -> Result<bool> {
    let home = tempfile::tempdir()?;
    let store = Store(home.path().to_owned());
    let route = Route {
        provider: RESPONSES.into(),
        model: "local".into(),
        base: "https://synthetic.invalid".into(),
        mode: "none".into(),
        key: None,
        effort: "medium".into(),
        gateway: Value::Null,
    };
    let mut record = Record::new(&route, true, store.0.clone(), "veto")?;
    record.cwd = store.0.clone();
    record.info["interactive"] = json!(true);
    record.info["project"] = Value::Null;
    // Supply the synthetic prompt verbatim, without host project context.
    record.config = json!({"benchmark":true,"status_line":false,"context_window":8192});
    let settings = json!({});
    let mut screen = Screen::default();
    let (tx, rx) = mpsc::channel();
    let (updates, paint) = mpsc::channel();
    assert!(!super::enabled());
    let guard = Guard(None, screen.queued.clone(), Default::default());
    let control = Control::prebusy_fixture(guard, rx);
    // Guard::drop clears this thread's sender. No worker, signal or TTY.
    UPDATES.with_borrow_mut(|slot| *slot = Some(updates));
    let mut s = Session::open(&store, &settings, record, OpenMode::New, false)?;
    let mut goal = Goal::new("check sum", Some(100))?;
    goal.start()?;
    let mut window = goal.cancel_window().unwrap();
    s.goal = Some(goal);
    s.save_meta("idle")?;
    // Same cloned run as terminal::status, without unrelated UI lookups.
    super::send(Update::Status(Status {
        live: Some(Box::new(Live::new(&s))),
        ..Status::default()
    }));
    let mut dirty = false;
    assert!(screen.apply_updates(&paint, &tx, &mut dirty));
    assert!(screen.busy.is_none());
    super::tests::draw(&mut screen, 96, 24);
    let mut retired = None;
    if matches!(cut, Cut::RetiredBeforeBegin | Cut::RetiredBeforePaint) {
        // Keep the old screen snapshot, restart the identical objective.
        drop(window);
        let g = s.goal.as_mut().unwrap();
        g.stop(false);
        retired = Some(g.clone());
        g.start()?;
        window = g.cancel_window().unwrap();
        s.save_meta("idle")?;
    }
    if matches!(cut, Cut::BeforeBegin | Cut::RetiredBeforeBegin) {
        enter(&mut screen, command, &tx, &control);
    }
    control.begin();
    if matches!(cut, Cut::BeforePaint | Cut::RetiredBeforePaint) {
        // Active(true) arrived after the last drain, before key dispatch.
        assert!(screen.busy.is_none());
        enter(&mut screen, command, &tx, &control);
    }
    assert!(screen.apply_updates(&paint, &tx, &mut dirty));
    assert!(screen.busy.is_some());

    // Inject the same settled, successful answer at the continuation boundary.
    let prompt = s.goal.as_ref().unwrap().prompt();
    s.user(
        &store,
        &settings,
        &route,
        &prompt,
        None,
        Delivery::Command("/goal --budget 100 check sum"),
    )?;
    let answer = json!({"type":"message","role":"assistant","content":[{"type":"output_text","text":"partial"}]});
    let usage = json!({"input_tokens":10,"input_tokens_details":{"cached_tokens":2},"output_tokens":1,"cost_usd":0.01});
    s.finish_turn(&route, vec![answer], &usage, true)?;
    if cut == Cut::Busy {
        enter(&mut screen, command, &tx, &control);
    }
    assert!(control.queue().unwrap().lines().is_empty());
    assert!(s.goal.as_ref().unwrap().active());
    agent::check_cost(&s, &control)?;
    let cancelled = control.cancelled.load(std::sync::atomic::Ordering::Relaxed);
    let used = s.meta("idle")["thread_goal"]["tokens_used"]
        .as_u64()
        .unwrap();
    let prefix = s.items.clone();
    let mut next = s.goal.clone().unwrap();
    // Never poll the direct channel or clear the cancellation flag here.
    let (continued, interrupted) = match agent::prebusy_continue(&mut s, &route, &control) {
        Ok(saved) => (saved, false),
        Err(e) if e.to_string() == "Interrupted" => (false, true),
        Err(e) => return Err(e),
    };
    assert_eq!(interrupted, cut == Cut::Busy);
    assert!(s.items.starts_with(&prefix));
    assert_eq!(s.items.len(), prefix.len() + usize::from(continued));
    if continued {
        let saved = &s.items[prefix.len()];
        assert_eq!(saved["role"], "developer");
        assert_eq!(saved["content"][0]["text"], next.continuation());
    }
    assert_eq!(s.goal.clone().unwrap().continuation(), next.continuation());
    let disk = s.dir.read("transcript.json", Value::Null)?;
    assert!(disk["items"] == json!(s.items));
    let file = files::reader(&s.dir, files::JOURNAL)?;
    let mut reminders = 0usize;
    for event in serde_json::Deserializer::from_reader(file).into_iter::<Value>() {
        reminders += usize::from(event?["type"] == "goal_continuation");
    }
    assert_eq!(reminders, usize::from(continued));

    // Authenticate the real direct packet only after the decision. Closing
    // the sole sender makes a missing packet fail instead of blocking.
    drop(window);
    s.goal.as_mut().unwrap().stop(false);
    s.save_meta("idle")?;
    let before = s.idle()?;
    drop(tx);
    let packet = control.line_with(|| {});
    assert!(s.reclaim()?);
    assert!(matches!(
        s.refresh(&store, &settings, Some(before))?,
        Refresh::Current
    ));
    let packets = u64::from(packet.is_some());
    let mut accepted = false;
    if cut == Cut::Fresh {
        assert!(packet.is_none());
    } else {
        let input = packet.expect("missing direct stop");
        let Origin::GoalStop(request) = &input.origin else {
            panic!("unbound stop")
        };
        assert_eq!(input.local_text(), Some(command));
        assert!(input.model_choice.is_none());
        let current = s.goal.as_mut().unwrap();
        accepted = current.accept_stop(request, input.local_text());
        assert_eq!(accepted, retired.is_none());
        if let Some(mut old) = retired {
            assert!(old.accept_stop(request, input.local_text()));
        }
        assert!(control.line_with(|| {}).is_none());
    }
    rows.push([
        u64::from(command == "/goal pause"),
        cut as u64,
        u64::from(cancelled),
        u64::from(continued),
        reminders as u64,
        used,
        packets,
        u64::from(accepted),
    ]);
    Ok(continued)
}

#[test]
fn direct_stop_vetoes_continuation_before_busy() -> Result<()> {
    use Cut::*;
    let mut rows = vec![];
    let mut probe = |command: &str| -> Result<[bool; 6]> {
        Ok([
            run(Fresh, command, &mut rows)?,
            run(RetiredBeforeBegin, command, &mut rows)?,
            run(RetiredBeforePaint, command, &mut rows)?,
            run(Busy, command, &mut rows)?,
            run(BeforeBegin, command, &mut rows)?,
            run(BeforePaint, command, &mut rows)?,
        ])
    };
    let clear = probe("/goal clear")?;
    let pause = probe("/goal pause")?;
    assert_eq!(
        [clear, pause],
        [[true, true, true, false, false, false]; 2],
        "continued for clear/pause: fresh, retired early/late, busy, live early/late"
    );
    crate::receipts::observe("prebusyGoal.json", &rows);
    Ok(())
}
