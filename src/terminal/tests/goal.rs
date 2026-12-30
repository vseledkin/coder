//! Check that a goal stays visible beside the input at every terminal width.

// Rust guideline compliant 2026-08-12

use super::{K, KeyEvent, M, Screen, Update, astra_budget, draw, lines};
use crate::{
    auth::Store,
    goal::{Goal, Status},
    session::Session,
    terminal::{Entry, Input, Origin, Status as ScreenStatus},
};
use std::sync::{
    atomic::{AtomicBool, Ordering},
    mpsc,
};

const OBJECTIVE: &str = "Check the parser\nand its tests";

/// The state and text columns used by a goal on the rule above the input.
fn observed(rule: &str) -> [usize; 3] {
    let chars: Vec<_> = rule.chars().collect();
    let text = rule.trim_matches('─').trim();
    let (title, detail) = match text.match_indices(" · ").nth(1) {
        Some((at, _)) => text.split_at(at),
        None => (text, ""),
    };
    [chars.len(), title.chars().count(), detail.chars().count()]
}

#[test]
fn goal_stays_above_the_input_at_every_width() {
    let home = tempfile::tempdir().unwrap();
    let store = Store(home.path().into());
    let (_, mut session) = super::attachments::new_session(&store);
    let mut screen = Screen::default();
    // Fill the footer: its optional hints used to hide the goal here.
    screen.status.model = "a-long-model-name · high".into();
    screen.status.shell_dir = Some(home.path().into());
    screen.status.cost = Some("$0.95".into());
    screen.status.ratio = Some("93%".into());
    screen.status.budget = Some(astra_budget(10_000));

    let mut rows = vec![];
    for (i, status) in [
        Status::Active,
        Status::Paused,
        Status::Blocked,
        Status::UsageLimited,
        Status::BudgetLimited,
        Status::Complete,
    ]
    .into_iter()
    .enumerate()
    {
        let mut goal = Goal::new(OBJECTIVE, None).unwrap();
        goal.status = status;
        session.goal = Some(goal);
        screen.status.live = Some(Box::new(crate::console::Live::new(&session)));
        for width in [12, 24, 32, 40, 80, 120] {
            // The slash menu replaces the footer but not this rule.
            for input in ["", "/"] {
                screen.set_input(input.into());
                let frame = lines(&draw(&mut screen, width, 24));
                let rule = frame
                    .iter()
                    .find(|row| row.starts_with("── Goal"))
                    .unwrap_or_else(|| panic!("no goal at {width}: {frame:#?}"));
                if !rule.contains(status.label()) {
                    assert!(!rule.contains(" · "), "objective without state: {rule}");
                }
                if width >= 32 {
                    assert!(
                        rule.contains(&format!("Goal · {}", status.label())),
                        "{rule}"
                    );
                }
                if width >= 80 {
                    assert!(
                        rule.contains(" · Check the parser and its tests "),
                        "{rule}"
                    );
                }
                let [cells, title, detail] = observed(rule);
                rows.push([i, usize::from(width), cells, title, detail]);
            }
        }
    }
    crate::receipts::observe("goalRule.json", &rows);

    session.goal = None;
    screen.status.live = Some(Box::new(crate::console::Live::new(&session)));
    screen.set_input(String::new());
    assert!(
        !lines(&draw(&mut screen, 80, 24))
            .join("\n")
            .contains("Goal")
    );
}

// Unlike press(), retain the packet, cancellation flag and both delivery paths.
struct Submission {
    direct: Vec<Input>,
    queued: Vec<Input>,
    drained: Vec<Input>,
    cancelled: bool,
    users: Vec<String>,
}

fn submit(session: &Session, text: &str, busy: bool, paste: bool) -> Submission {
    let mut screen = Screen::default();
    let (tx, rx) = mpsc::channel();
    let cancel = AtomicBool::new(false);
    assert!(screen.update(Update::Status(ScreenStatus {
        model: "fixture".into(),
        live: Some(Box::new(crate::console::Live::new(session))),
        ..ScreenStatus::default()
    })));
    assert!(screen.busy.is_none());
    draw(&mut screen, 96, 24);
    if paste {
        screen.paste(text);
        assert!(screen.pasted_message());
    } else {
        for ch in text.chars() {
            assert!(screen.key(KeyEvent::new(K::Char(ch), M::NONE), &tx, &cancel));
        }
    }
    // The composer can receive Active(true) on either side of the Enter key.
    if busy {
        assert!(screen.update(Update::Active(true)));
    }
    assert_eq!(screen.busy.is_some(), busy);
    assert_eq!(screen.input, text);
    assert!(!cancel.load(Ordering::Relaxed) && screen.queued.lines().is_empty());
    assert!(matches!(rx.try_recv(), Err(mpsc::TryRecvError::Empty)));
    assert!(screen.key(KeyEvent::new(K::Enter, M::NONE), &tx, &cancel));
    assert!(screen.input.is_empty() && screen.cursor == 0);
    let direct = rx.try_iter().collect();
    let queued = screen.queued.lines().iter().cloned().collect();
    let cancelled = cancel.load(Ordering::Relaxed);

    // Exercise the real follow-up drain, not just update(Active(false)).
    // No interruption receipt first: that would restore a misqueued command.
    let (updates, pending) = mpsc::channel();
    if !busy && session.goal.as_ref().is_some_and(Goal::active) {
        updates.send(Update::Active(true)).unwrap();
    }
    updates.send(Update::Active(false)).unwrap();
    let mut dirty = false;
    assert!(screen.apply_updates(&pending, &tx, &mut dirty));
    assert!(dirty && screen.busy.is_none() && screen.queued.lines().is_empty());
    let drained = rx.try_iter().collect();
    let users = screen
        .log
        .entries
        .iter()
        .filter_map(|(_, entry)| match entry {
            Entry::User(text) => Some(text.clone()),
            _ => None,
        })
        .collect();
    Submission {
        direct,
        queued,
        drained,
        cancelled,
        users,
    }
}

impl Submission {
    fn command(&self, text: &str) -> &Input {
        assert_eq!(self.direct.len(), 1);
        assert!(self.queued.is_empty() && self.drained.is_empty() && self.users.is_empty());
        let line = &self.direct[0];
        assert_eq!(line.text, text);
        assert_eq!(line.local_text(), Some(text.trim_end()));
        assert!(line.model_choice.is_none() && line.drops.is_empty());
        assert!(!line.queued_text() && !line.withdrawable() && !line.shell_output());
        line
    }
}

fn bound_stops(busy: bool) {
    let home = tempfile::tempdir().unwrap();
    let (_, mut session) = super::attachments::new_session(&Store(home.path().into()));
    for (command, other) in [
        ("/goal clear", "/goal pause"),
        ("/goal  CLEAR", "/goal pause"),
        ("/goal  PaUse", "/goal clear"),
        ("/goal pause", "/goal clear"),
    ] {
        for suffix in ["", "  "] {
            let text = format!("{command}{suffix}");
            let mut goal = Goal::new(OBJECTIVE, None).unwrap();
            goal.start().unwrap();
            session.goal = Some(goal);
            let sent = submit(&session, &text, busy, false);
            assert_eq!(sent.cancelled, busy);
            let line = sent.command(&text);
            let Origin::GoalStop(request) = &line.origin else {
                panic!("active goal command lost its run binding (busy={busy})");
            };
            assert!(line.attachments().is_none());
            let owner = session.goal.as_mut().unwrap();
            assert!(owner.active() && !owner.accept_stop(request, line.local_text()));
            owner.stop(false);
            // Same objective, different run. A text comparison is not authority.
            let mut restarted = owner.clone();
            restarted.start().unwrap();
            restarted.stop(false);
            assert!(!restarted.accept_stop(request, line.local_text()));
            assert!(!owner.accept_stop(request, Some(other)));
            assert!(owner.accept_stop(request, line.local_text()));
            assert!(!owner.accept_stop(request, line.local_text()));
        }
    }
}

#[test]
fn goal_stop_before_busy() {
    bound_stops(false);
}

#[test]
fn goal_stop_while_busy() {
    bound_stops(true);
}

#[test]
fn idle_goal_commands_are_direct_drafts() {
    let home = tempfile::tempdir().unwrap();
    let (_, mut session) = super::attachments::new_session(&Store(home.path().into()));
    let mut parked = Goal::new(OBJECTIVE, None).unwrap();
    parked.start().unwrap();
    parked.stop(false);
    for goal in [None, Some(parked)] {
        session.goal = goal;
        for text in ["/goal clear", "/goal pause"] {
            let sent = submit(&session, text, false, false);
            assert!(!sent.cancelled);
            let line = sent.command(text);
            assert!(matches!(line.origin, Origin::Draft) && line.attachments().is_some());
        }
    }
}

#[test]
fn active_goal_preserves_ordinary_drafts() {
    let home = tempfile::tempdir().unwrap();
    let (_, mut session) = super::attachments::new_session(&Store(home.path().into()));
    let mut goal = Goal::new(OBJECTIVE, None).unwrap();
    goal.start().unwrap();
    session.goal = Some(goal);
    let status = submit(&session, "/goal status", false, false);
    assert!(!status.cancelled && matches!(status.command("/goal status").origin, Origin::Draft));
    // The folded literal trims to an exact stop but is not a local command.
    let literal = format!("/goal pause{}", " ".repeat(1501));
    for (text, paste) in [
        ("inspect tests", false),
        (" /goal clear", false),
        (literal.as_str(), true),
    ] {
        let idle = submit(&session, text, false, paste);
        assert!(!idle.cancelled && idle.queued.is_empty() && idle.drained.is_empty());
        assert_eq!(idle.direct.len(), 1);
        let draft = &idle.direct[0];
        assert!(matches!(draft.origin, Origin::Draft));
        assert_eq!(draft.prompt(), text);
        assert_eq!(draft.local_text(), (!paste).then_some(text));
        assert_eq!(idle.users, [text]);

        let busy = submit(&session, text, true, paste);
        assert!(!busy.cancelled && busy.direct.is_empty());
        assert_eq!(busy.queued.len(), 1);
        assert_eq!(busy.drained.len(), 1);
        let followup = &busy.drained[0];
        let Origin::Followup(lines) = &followup.origin else {
            panic!("ordinary busy draft was not forwarded as a follow-up");
        };
        assert_eq!(lines.len(), 1);
        for line in [&busy.queued[0], &lines[0]] {
            assert!(matches!(line.origin, Origin::Queued) && line.withdrawable());
            assert_eq!(line.prompt(), text);
            assert_eq!(line.local_text(), (!paste).then_some(text));
        }
        assert_eq!(followup.prompt(), text);
        assert!(followup.local_text().is_none());
        assert_eq!(busy.users, [text]);
    }
}

#[test]
fn goal_stop_closed_window() {
    use crate::{control::Control, terminal::UPDATES};
    use std::time::Instant;

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum Enter {
        BeforeBusy,
        Busy,
        AfterRestart,
    }

    let home = tempfile::tempdir().unwrap();
    let (_, mut session) = super::attachments::new_session(&Store(home.path().into()));
    for text in ["/goal clear", "/goal pause", "/goal  CLEAR", "/goal  PaUse"] {
        for at in [Enter::BeforeBusy, Enter::Busy, Enter::AfterRestart] {
            let control = Control::preview(Default::default(), Instant::now());
            let flag = &control.cancelled;
            let mut screen = Screen::default();
            let (tx, input) = mpsc::channel();
            let (updates, pending) = mpsc::channel();
            let publish = |s: &Session| {
                updates
                    .send(Update::Status(ScreenStatus {
                        model: "fixture".into(),
                        live: Some(Box::new(crate::console::Live::new(s))),
                        ..ScreenStatus::default()
                    }))
                    .unwrap();
            };
            let begin = || {
                // Use the real reset and Active(true) on both turns. Delivery
                // to the screen is a separate, explicitly scheduled operation.
                let prior = UPDATES.replace(Some(updates.clone()));
                control.begin();
                UPDATES.replace(prior);
                assert!(!flag.load(Ordering::Relaxed));
                control.check().unwrap();
            };
            let pump = |s: &mut Screen| {
                let mut dirty = false;
                assert!(s.apply_updates(&pending, &tx, &mut dirty));
                assert!(dirty && s.queued.lines().is_empty());
                assert!(
                    !s.log
                        .entries
                        .iter()
                        .any(|(_, e)| matches!(e, Entry::User(_)))
                );
            };
            let key = |s: &mut Screen, code| {
                assert!(s.key(KeyEvent::new(code, M::NONE), &tx, flag));
                assert!(s.queued.lines().is_empty());
            };
            let type_line = |s: &mut Screen, line: &str| {
                for ch in line.chars() {
                    key(s, K::Char(ch));
                }
                assert_eq!(s.input, line);
            };
            let packet = || {
                let line = input.try_recv().unwrap();
                assert!(matches!(line.origin, Origin::GoalStop(_)));
                assert_eq!(line.text, text);
                assert_eq!(line.local_text(), Some(text));
                assert!(!line.queued_text() && !line.withdrawable() && !line.shell_output());
                assert!(line.model_choice.is_none() && line.attachments().is_none());
                assert!(matches!(input.try_recv(), Err(mpsc::TryRecvError::Empty)));
                line
            };

            let mut a = Goal::new(OBJECTIVE, None).unwrap();
            a.start().unwrap();
            let window_a = a.cancel_window().unwrap();
            session.goal = Some(a);
            publish(&session);
            pump(&mut screen);
            assert!(screen.busy.is_none());
            draw(&mut screen, 96, 24);
            // The earlier resume is a real direct draft, not a steering line.
            type_line(&mut screen, "/goal resume");
            key(&mut screen, K::Enter);
            type_line(&mut screen, text);
            begin();
            if at == Enter::BeforeBusy {
                key(&mut screen, K::Enter);
            }
            pump(&mut screen);
            assert!(screen.busy.is_some() && !flag.load(Ordering::Relaxed));
            if at == Enter::Busy {
                key(&mut screen, K::Enter);
            }
            assert_eq!(
                flag.load(Ordering::Relaxed),
                at == Enter::Busy,
                "{text} {at:?}"
            );

            // Freeze the screen at A's last drain. Retire A before parking it,
            // then consume the type-ahead and start B on the very same flag.
            drop(window_a);
            let mut parked = session.goal.take().unwrap();
            parked.stop(false);
            let resume = input.try_recv().unwrap();
            assert!(matches!(resume.origin, Origin::Draft));
            assert_eq!(resume.local_text(), Some("/goal resume"));
            let early = (at != Enter::AfterRestart).then(packet);
            assert!(matches!(input.try_recv(), Err(mpsc::TryRecvError::Empty)));
            let mut b = parked.clone();
            b.start().unwrap();
            let window_b = b.cancel_window().unwrap();
            session.goal = Some(b);
            updates.send(Update::Active(false)).unwrap();
            publish(&session);
            begin();

            // B's updates are outstanding. A stale busy Enter must still send
            // exactly one A packet, but must not interrupt B.
            let old = early.unwrap_or_else(|| {
                assert!(screen.busy.is_some() && screen.input == text);
                key(&mut screen, K::Enter);
                packet()
            });
            let Origin::GoalStop(stale) = &old.origin else {
                unreachable!()
            };
            assert!(
                !flag.load(Ordering::Relaxed),
                "cross-run cancellation: {text} {at:?}"
            );
            control.check().unwrap();
            // Also probe the store half with a request captured before closure.
            // The editor path above is independent of this gate-level probe.
            stale.cancel_if_running(Some(flag));
            assert!(!flag.load(Ordering::Relaxed));
            control.check().unwrap();
            pump(&mut screen);
            assert!(screen.busy.is_some() && screen.input.is_empty());
            assert!(matches!(input.try_recv(), Err(mpsc::TryRecvError::Empty)));

            draw(&mut screen, 96, 24);
            // Positive control: B's own busy packet must still cancel B.
            type_line(&mut screen, text);
            key(&mut screen, K::Enter);
            let fresh = packet();
            let Origin::GoalStop(current) = &fresh.origin else {
                unreachable!()
            };
            assert!(flag.load(Ordering::Relaxed));
            stale.cancel_if_running(Some(flag));
            assert!(flag.load(Ordering::Relaxed));
            assert_eq!(control.check().unwrap_err().to_string(), "Interrupted");
            drop(window_b);
            let b = session.goal.as_mut().unwrap();
            b.stop(false);
            assert!(!b.accept_stop(stale, old.local_text()));
            assert!(!parked.accept_stop(current, fresh.local_text()));
            assert!(parked.accept_stop(stale, old.local_text()));
            assert!(!parked.accept_stop(stale, old.local_text()));
            assert!(b.accept_stop(current, fresh.local_text()));
            assert!(!b.accept_stop(current, fresh.local_text()));
            updates.send(Update::Active(false)).unwrap();
            pump(&mut screen);
            assert!(screen.busy.is_none() && screen.input.is_empty());
            assert!(matches!(input.try_recv(), Err(mpsc::TryRecvError::Empty)));
        }
    }
}

// The second apply_updates in Screen::run can change live status between
// the last draw and Enter. Drive that cut without a timer or a second paint.
#[test]
fn goal_stop_targets_the_painted_run() {
    use crate::{
        history::Record,
        session::{OpenMode, Refresh},
    };
    use serde_json::json;

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum Cut {
        Same,
        Parked,
        PeerEdit,
        Restarted,
        RepaintedRestart,
        RepaintedIdle,
        Idle,
    }

    let mut failures = Vec::new();
    for text in ["/goal clear", "/goal pause"] {
        for cut in [
            Cut::Same,
            Cut::PeerEdit,
            Cut::Parked,
            Cut::Restarted,
            Cut::RepaintedRestart,
            Cut::RepaintedIdle,
            Cut::Idle,
        ] {
            let home = tempfile::tempdir().unwrap();
            let store = Store(home.path().into());
            let settings = json!({});
            let (_, mut owner) = super::attachments::new_session(&store);
            let generation = owner.meta("idle")["generation"].as_u64().unwrap();
            let mut screen = Screen::default();
            let cancel = AtomicBool::new(false);
            let (tx, input) = mpsc::channel();
            let (updates, pending) = mpsc::channel();
            let publish = |s: &Session| {
                updates
                    .send(Update::Status(ScreenStatus {
                        model: "fixture".into(),
                        live: Some(Box::new(crate::console::Live::new(s))),
                        ..ScreenStatus::default()
                    }))
                    .unwrap();
            };
            let pump = |s: &mut Screen| {
                let mut dirty = false;
                assert!(s.apply_updates(&pending, &tx, &mut dirty));
                assert!(dirty && s.queued.lines().is_empty());
            };
            let key = |s: &mut Screen, code| {
                assert!(s.key(KeyEvent::new(code, M::NONE), &tx, &cancel));
                assert!(s.queued.lines().is_empty());
            };
            let type_line = |s: &mut Screen, line: &str| {
                for ch in line.chars() {
                    key(s, K::Char(ch));
                }
                assert_eq!(s.input, line);
            };
            let paint = |s: &mut Screen, status: &str, draft: &str| {
                let frame = lines(&draw(s, 96, 24));
                let ruler = format!("── Goal · {status} · inspect alpha ");
                assert!(frame.windows(2).any(|pair| pair[0].starts_with(&ruler)
                    && pair[1].starts_with("› ")
                    && pair[1].contains(draft)));
            };
            let park = |s: &mut Session| {
                s.goal.as_mut().unwrap().stop(false);
                s.save_meta("idle").unwrap();
                publish(s);
                let before = s.idle().unwrap();
                updates.send(Update::Receipt("done".into())).unwrap();
                updates.send(Update::Active(false)).unwrap();
                before
            };

            let restart = matches!(cut, Cut::Restarted | Cut::RepaintedRestart);
            let mut a = Goal::new("inspect alpha", Some(100)).unwrap();
            a.start().unwrap();
            let mut window = a.cancel_window();
            owner.goal = Some(a);
            owner.save_meta("idle").unwrap();
            publish(&owner);
            if restart {
                // A real type-ahead packet can start another run before this Enter.
                pump(&mut screen);
                type_line(&mut screen, "/goal resume");
                key(&mut screen, K::Enter);
            }
            updates.send(Update::Active(true)).unwrap();
            pump(&mut screen);
            if cut != Cut::Idle {
                type_line(&mut screen, text);
                paint(&mut screen, "active", text);
            }

            let mut before = None;
            let mut retired = None;
            if cut == Cut::Same {
                publish(&owner); // Dirty, but still the same active allocation.
            } else {
                drop(window.take());
                let revision = park(&mut owner);
                retired = owner.goal.clone();
                if restart {
                    let resume = input.try_recv().unwrap();
                    assert!(matches!(resume.origin, Origin::Draft));
                    assert_eq!(resume.local_text(), Some("/goal resume"));
                    assert!(owner.reclaim().unwrap());
                    assert!(matches!(
                        owner.refresh(&store, &settings, Some(revision)).unwrap(),
                        Refresh::Current
                    ));
                    let next = owner.goal.as_mut().unwrap();
                    next.start().unwrap(); // Same text, different run.
                    window = next.cancel_window();
                    owner.save_meta("idle").unwrap();
                    publish(&owner);
                    updates.send(Update::Active(true)).unwrap();
                } else {
                    before = Some(revision);
                }
            }
            pump(&mut screen);
            let running = cut == Cut::Same || restart;
            let live = screen.status.live.as_ref().unwrap().goal.as_ref().unwrap();
            assert_eq!(live.active(), running);
            assert_eq!(screen.busy.is_some(), running);
            match cut {
                Cut::Idle => {
                    paint(&mut screen, "paused", "");
                    type_line(&mut screen, text);
                    paint(&mut screen, "paused", text);
                }
                Cut::RepaintedIdle => paint(&mut screen, "paused", text),
                Cut::RepaintedRestart => paint(&mut screen, "active", text),
                _ => (),
            }
            assert!(!cancel.load(Ordering::Relaxed));
            assert!(matches!(input.try_recv(), Err(mpsc::TryRecvError::Empty)));
            let prior = screen.log.entries.len();
            key(&mut screen, K::Enter);
            let packet = input.try_recv().ok();
            let cancelled = cancel.load(Ordering::Relaxed);
            assert!(matches!(input.try_recv(), Err(mpsc::TryRecvError::Empty)));
            assert!(
                !screen
                    .log
                    .entries
                    .iter()
                    .any(|(_, e)| matches!(e, Entry::User(_)))
            );

            // Pause delivery after dequeue. A second lock holder changes only
            // the parked objective, without advancing transcript generation.
            let revision = before.unwrap_or_else(|| {
                drop(window.take());
                park(&mut owner)
            });
            if cut == Cut::PeerEdit {
                let record = Record::load(&owner.dir).unwrap();
                let mut peer =
                    Session::open(&store, &settings, record, OpenMode::Resume, false).unwrap();
                let goal = peer.goal.as_mut().unwrap();
                assert!(goal.status == Status::Paused && goal.objective == "inspect alpha");
                goal.edit("verify beta").unwrap();
                peer.save_meta("idle").unwrap();
            }
            assert!(owner.reclaim().unwrap());
            let path = owner.dir.0.join(".state/meta.json");
            let saved = std::fs::read(&path).unwrap();
            let refreshed = owner.refresh(&store, &settings, Some(revision)).unwrap();
            assert_eq!(owner.meta("idle")["generation"], generation);
            let current = owner.goal.as_mut().unwrap();
            if cut == Cut::PeerEdit {
                assert!(matches!(refreshed, Refresh::Reloaded));
                assert_eq!(current.objective, "verify beta");
            } else {
                assert!(matches!(refreshed, Refresh::Current));
                assert_eq!(current.objective, "inspect alpha");
            }
            assert!(current.status == Status::Paused);
            let stale = matches!(cut, Cut::Parked | Cut::PeerEdit | Cut::Restarted);
            let delivery = match packet.as_ref().map(|line| &line.origin) {
                Some(Origin::GoalStop(_)) => "bound",
                Some(Origin::Draft) => "draft",
                Some(_) => "other",
                None => "none",
            };
            let safe = if let Some(line) = packet {
                assert!(screen.input.is_empty() && line.model_choice.is_none());
                assert_eq!(line.local_text(), Some(text));
                match &line.origin {
                    Origin::GoalStop(request) => {
                        let accepted = current.accept_stop(request, line.local_text());
                        assert!(!current.accept_stop(request, line.local_text()));
                        let original = retired
                            .as_mut()
                            .is_some_and(|a| a.accept_stop(request, line.local_text()));
                        match cut {
                            Cut::Same => accepted,
                            Cut::Parked => accepted && original,
                            Cut::PeerEdit | Cut::Restarted => !accepted && original,
                            Cut::RepaintedRestart => accepted && !original,
                            Cut::RepaintedIdle | Cut::Idle => false,
                        }
                    }
                    Origin::Draft => matches!(cut, Cut::RepaintedIdle | Cut::Idle),
                    _ => false,
                }
            } else {
                // A visible local refusal is safe too; silence is not.
                stale
                    && screen.log.entries.iter().skip(prior).any(|(_, e)| match e {
                        Entry::Note(s, _) | Entry::Branch(s, _) => {
                            s.to_ascii_lowercase().contains("goal") && s.contains("again")
                        }
                        _ => false,
                    })
            };
            assert!(std::fs::read(&path).unwrap() == saved);
            if !safe || cancelled != matches!(cut, Cut::Same | Cut::RepaintedRestart) {
                failures.push((text, cut, delivery, cancelled));
            }
        }
    }
    assert!(
        failures.is_empty(),
        "unsafe goal delivery (command, cut, packet, cancelled): {failures:?}"
    );
}

#[test]
fn goal_edit_uses_only_a_displayed_badge() {
    use ratatui::{Terminal, backend::TestBackend};
    use std::time::Instant;

    let home = tempfile::tempdir().unwrap();
    let (_, mut session) = super::attachments::new_session(&Store(home.path().into()));
    let mut goal = Goal::new(OBJECTIVE, None).unwrap();
    goal.status = Status::Complete;
    session.goal = Some(goal);
    let mut screen = Screen::default();
    screen.status.live = Some(Box::new(crate::console::Live::new(&session)));
    let (tx, rx) = mpsc::channel();
    let cancel = AtomicBool::new(false);
    let mut mouse = Terminal::new(TestBackend::new(96, 24)).unwrap();
    for (w, h, shown) in [
        (96, 24, true),
        (96, 5, false),
        (20, 24, true),
        (19, 24, false),
        (11, 24, false),
        (96, 24, true),
    ] {
        screen.set_input("/goal edit retry".into());
        screen.menu_closed = true;
        let visible = lines(&draw(&mut screen, w, h))
            .iter()
            .any(|line| line.starts_with("── Goal · complete "));
        assert_eq!(visible, shown, "{w}x{h}");
        // The hit test sees a wide layout even after a narrow draw.
        screen.layout_frame(&mut mouse.get_frame(), Instant::now(), false);
        assert!(screen.key(KeyEvent::new(K::Enter, M::NONE), &tx, &cancel));
        let input = rx.try_recv().unwrap();
        assert_eq!(input.local_text(), Some("/goal edit retry"));
        assert_eq!(input.goal_complete.is_some(), shown);
        if shown {
            let current = session.goal.as_ref().unwrap();
            let old = input.goal_complete.as_ref();
            assert_eq!(current.completion(), old);
            let loaded: Goal =
                serde_json::from_value(serde_json::to_value(current).unwrap()).unwrap();
            assert_ne!(loaded.completion(), old);
            let mut later = current.clone();
            later.status = Status::Paused;
            later.start().unwrap();
            later.status = Status::Complete;
            assert_ne!(later.completion(), old);
        }
    }
}

#[test]
fn goal_stop_ignores_offscreen_retargeting() {
    use ratatui::{Terminal, backend::TestBackend};
    use std::time::Instant;

    let home = tempfile::tempdir().unwrap();
    let (_, mut session) = super::attachments::new_session(&Store(home.path().into()));
    let mut screen = Screen::default();
    let (tx, rx) = mpsc::channel();
    let cancel = AtomicBool::new(false);
    let mut mouse = Terminal::new(TestBackend::new(96, 24)).unwrap();
    let mut first = Goal::new(OBJECTIVE, None).unwrap();
    first.start().unwrap();
    session.goal = Some(first);
    screen.status.live = Some(Box::new(crate::console::Live::new(&session)));
    draw(&mut screen, 96, 24);
    let mut second = Goal::new(OBJECTIVE, None).unwrap();
    second.start().unwrap();
    session.goal = Some(second);
    screen.status.live = Some(Box::new(crate::console::Live::new(&session)));
    assert!(screen.update(Update::Active(true)));
    for height in [None, Some(5), Some(24)] {
        screen.set_input("/goal clear".into());
        screen.menu_closed = true;
        if let Some(h) = height {
            draw(&mut screen, 96, h);
        }
        screen.layout_frame(&mut mouse.get_frame(), Instant::now(), false);
        assert!(screen.key(KeyEvent::new(K::Enter, M::NONE), &tx, &cancel));
        assert!(screen.queued.lines().is_empty());
        let bound = height == Some(24);
        assert_eq!(cancel.load(Ordering::Relaxed), bound);
        assert_eq!(session.goal.as_ref().unwrap().can_continue(), !bound);
        if bound {
            assert!(matches!(rx.try_recv().unwrap().origin, Origin::GoalStop(_)));
        }
        assert!(matches!(rx.try_recv(), Err(mpsc::TryRecvError::Empty)));
    }
}

#[test]
fn completed_goal_survives_unchanged_inherited_settings() {
    use crate::{
        history::Record,
        session::{OpenMode, Refresh},
    };
    use serde_json::json;

    let home = tempfile::tempdir().unwrap();
    let store = Store(home.path().into());
    let (_, mut first) = super::attachments::new_session(&store);
    let mut goal = Goal::new(OBJECTIVE, None).unwrap();
    goal.status = Status::Complete;
    first.goal = Some(goal);
    first.save_meta("idle").unwrap();
    let dir = Store(first.dir.0.clone());
    drop(first);
    let settings = json!({"compaction":{"enabled":false}});
    let record = Record::load(&dir).unwrap();
    assert!(record.config.get("compaction").is_none());
    let mut owner = Session::open(&store, &settings, record, OpenMode::Resume, false).unwrap();
    let badge = owner.goal.as_ref().unwrap().completion().unwrap().clone();
    for _ in 0..2 {
        let before = owner.idle().unwrap();
        assert!(owner.reclaim().unwrap());
        assert!(matches!(
            owner.refresh(&store, &settings, Some(before)).unwrap(),
            Refresh::Current
        ));
        assert_eq!(owner.goal.as_ref().unwrap().completion(), Some(&badge));
    }
    let before = owner.idle().unwrap();
    let path = dir.0.join("config.json");
    let mut config: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    config["compaction"] = json!({"enabled":true});
    std::fs::write(path, config.to_string()).unwrap();
    assert!(owner.reclaim().unwrap());
    assert!(matches!(
        owner.refresh(&store, &settings, Some(before)).unwrap(),
        Refresh::Reloaded
    ));
    assert_ne!(owner.goal.as_ref().unwrap().completion(), Some(&badge));
}
