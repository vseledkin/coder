//! Returned tool/account errors across an unchanged interactive idle revision.

// Rust guideline compliant 2026-08-12

use super::{META, MISSING, PENDING, events, journal, read};
use crate::{
    agent,
    auth::Store,
    config::{RESPONSES, Route},
    control::Control,
    goal::Goal,
    history::{Record, files::JOURNAL},
    session::{OpenMode, Refresh, Session, message, task},
};
use serde_json::{Value, json};
use std::{
    fs,
    io::{self, ErrorKind},
    os::unix::fs::MetadataExt,
    time::{Duration, Instant},
};

const NEXT: &str = "independent follow-up";
type Row = [u64; 32];

#[derive(Clone, Copy, PartialEq)]
enum Fault {
    Clean,
    Probe,
    Append,
}

// Observe only local symbols: X is frozen at reserve; Y comes from the summary
// intent before accounting, never from the eventual order of usage events.
struct Trace {
    case: u64,
    gate: u64,
    base: Value,
    x: Value,
    y: Value,
    items: [Value; 5],
}

fn number(v: &Value) -> u64 {
    v.as_u64().expect("missing unsigned field")
}

fn digit(n: u64, d: u64) -> u64 {
    n.checked_mul(10).unwrap().checked_add(d).unwrap()
}

impl Trace {
    fn id(&self, id: &Value) -> u64 {
        if id.is_null() {
            return 0;
        }
        assert!(id.as_str().is_some_and(|s| !s.is_empty()));
        if id == &self.x {
            1
        } else if id == &self.y {
            2
        } else {
            3
        }
    }

    // Original user, call, interrupted output, returned output, next user, other.
    fn sequence(&self, items: &[Value]) -> u64 {
        items.iter().fold(0, |n, v| {
            let i = self
                .items
                .iter()
                .position(|item| !item.is_null() && item == v);
            digit(n, i.map_or(6, |i| i as u64 + 1))
        })
    }

    fn state(&self, meta: &Value) -> [u64; 7] {
        let delta = |key: &str| {
            number(&meta[key])
                .checked_sub(number(&self.base[key]))
                .unwrap()
        };
        let goal = &meta["thread_goal"];
        let status = match goal["status"].as_str() {
            None if goal.is_null() => 0,
            Some("active") => 1,
            Some("paused") => 2,
            Some("budget_limited") => 3,
            Some("usage_limited") => 4,
            Some("complete") => 5,
            Some("blocked") => 6,
            _ => panic!("unknown goal state"),
        };
        [
            delta("generation"),
            delta("turn"),
            delta("model_calls"),
            status,
            if goal.is_null() {
                0
            } else {
                number(&goal["tokens_used"])
            },
            self.id(&meta["last_billing_id"]),
            self.id(&meta["billing_receipt"]["billing_id"]),
        ]
    }

    fn sample(&self, owner: &Session, stage: u64) -> Row {
        let dir = &owner.dir.0;
        let m = read(&dir.join(META));
        assert!(m["session_id"] == self.base["session_id"] && m["bash_calls"] == 0);
        let transcript = read(&dir.join("transcript.json"));
        let file = dir.join(PENDING);
        let (pending, stamp, same) = if file.try_exists().unwrap() {
            let p = read(&file);
            let kind = match self.sequence(p["tail"].as_array().unwrap()) {
                23 => 1,
                24 => 2,
                _ => 3,
            };
            (
                kind,
                self.id(&p["stamp"]["id"]),
                u64::from(p["generation"] == self.base["generation"]),
            )
        } else {
            (0, 0, 0)
        };
        let log = journal(dir);
        let starts = events(&log, "tool_start");
        let ends = events(&log, "tool_end");
        // No duplicate tool dispatch on refresh or either subsequent open.
        assert_eq!(starts.len(), usize::from(stage != 0));
        assert_eq!(ends.len(), usize::from(!self.items[3].is_null()));
        if let Some(end) = ends.first() {
            assert!(end["result"] == self.items[3]["output"]);
        }
        assert!(
            starts
                .iter()
                .chain(&ends)
                .all(|e| e["name"] == "get_goal" && e["call_id"] == "inspect")
        );
        let mut ids = 0;
        let mut xs = 0;
        let mut ys = 0;
        for event in events(&log, "usage") {
            let id = self.id(&event["billing_id"]);
            assert_ne!(id, 0);
            ids = digit(ids, id);
            xs += u64::from(id == 1);
            ys += u64::from(id == 2);
        }
        let [g, t, c, status, used, last, receipt] = self.state(&m);
        let live = self.state(&owner.meta("running"));
        // 0..2 schedule; 3..9 disk state; 10..13 pending/transcript;
        // 14..19 journal; 20..23 totals; 24..31 owner state and items.
        [
            self.case,
            stage,
            self.gate,
            g,
            t,
            c,
            status,
            used,
            last,
            receipt,
            pending,
            stamp,
            same,
            self.sequence(transcript["items"].as_array().unwrap()),
            ids,
            xs,
            ys,
            starts.len() as u64,
            ends.len() as u64,
            events(&log, "recovery").len() as u64,
            number(&m["tool_calls"]),
            number(&m["input_tokens"]),
            number(&m["cached_tokens"]),
            number(&m["output_tokens"]),
            live[0],
            live[1],
            live[2],
            live[3],
            live[4],
            live[5],
            live[6],
            self.sequence(&owner.items),
        ]
    }
}

// Restore the real layout before idle takes its baseline. No change while
// unlocked, no competing writer and no direct edits to pending or metadata.
fn first(
    owner: &mut Session,
    route: &Route,
    mut turn: agent::Turn,
    reservation: agent::Reservation,
    fault: Fault,
    trace: &mut Trace,
) {
    let outputs = owner.dir.0.join("log/outputs");
    let backup = owner.dir.0.join("held-outputs");
    if fault == Fault::Probe {
        assert!(fs::read_dir(&outputs).unwrap().next().is_none());
        fs::rename(&outputs, &backup).unwrap();
        fs::File::create_new(&outputs).unwrap();
        assert_eq!(
            outputs.join("probe").try_exists().unwrap_err().kind(),
            ErrorKind::NotADirectory
        );
    }
    let control = Control::preview(Default::default(), Instant::now() + Duration::from_secs(30));
    let performed = agent::perform(
        reservation,
        owner,
        route,
        &control,
        &mut turn,
        |_, _, _, _, _| panic!("unexpected shell dispatch"),
    );
    if fault == Fault::Probe {
        fs::remove_file(&outputs).unwrap();
        fs::rename(&backup, &outputs).unwrap();
        let error = performed.unwrap_err();
        assert_eq!(
            error.downcast_ref::<io::Error>().unwrap().kind(),
            ErrorKind::NotADirectory
        );
        return;
    }
    performed.unwrap();
    let returned = &turn.items[1];
    assert!(returned["type"] == "function_call_output" && returned["call_id"] == "inspect");
    let preview: Value = serde_json::from_str(returned["output"].as_str().unwrap()).unwrap();
    assert!(preview["tokens_used"] == 27 && preview["status"] == "budget_limited");
    trace.items[3] = returned.clone();
    let log = owner.dir.0.join(JOURNAL);
    let link = owner.dir.0.join("second-name");
    if fault == Fault::Append {
        fs::hard_link(&log, &link).unwrap();
        assert_eq!(fs::metadata(&log).unwrap().nlink(), 2);
    }
    let finished = owner.finish_turn(route, turn.items, &turn.usage, false);
    if fault == Fault::Append {
        fs::remove_file(&link).unwrap();
        assert_eq!(fs::metadata(&log).unwrap().nlink(), 1);
        let error = finished.unwrap_err();
        assert_eq!(
            error.downcast_ref::<io::Error>().unwrap().kind(),
            ErrorKind::InvalidData
        );
    } else {
        finished.unwrap();
    }
}

fn exercise(case: u64, fault: Fault, immediate: bool, rows: &mut Vec<Row>) {
    let tmp = tempfile::tempdir().unwrap();
    let store = Store(tmp.path().canonicalize().unwrap());
    let settings = json!({});
    let route = Route {
        provider: RESPONSES.into(),
        model: "local".into(),
        base: "https://example.invalid".into(),
        effort: "high".into(),
        mode: "none".into(),
        key: None,
        gateway: Value::Null,
    };
    let mut record = Record::new(&route, false, store.0.clone(), "refresh").unwrap();
    record.cwd = store.0.clone();
    record.config = json!({"project_instructions":false,"context_window":32768});
    let mut owner = Session::open(&store, &settings, record, OpenMode::New, false).unwrap();
    let dir = Store(owner.dir.0.clone());
    let reopen = || {
        Session::open(
            &store,
            &settings,
            Record::load(&dir).unwrap(),
            OpenMode::Resume,
            false,
        )
        .unwrap()
    };
    let mut goal = Goal::new("inspect the ledger", Some(27)).unwrap();
    goal.start().unwrap();
    let prompt = goal.prompt();
    owner.goal = Some(goal);
    task::append_prompt(&mut owner, &route, &prompt).unwrap();
    let base = read(&dir.0.join(META));
    assert!(
        base["turn"] == 0 && base["model_calls"] == 0 && base["thread_goal"]["tokens_used"] == 0
    );
    let usage = json!({
        "input_tokens":100, "output_tokens":7,
        "input_tokens_details":{"cached_tokens":80,"cache_write_tokens":5}
    });
    let call =
        json!({"type":"function_call","call_id":"inspect","name":"get_goal","arguments":"{}"});
    let mut turn =
        agent::decode_response(json!({"status":"completed","output":[call],"usage":usage}))
            .unwrap();
    let reservation = agent::reserve(&mut owner, &route, &mut turn).unwrap();
    let frozen = read(&dir.0.join(PENDING));
    let missing = json!({"type":"function_call_output","call_id":"inspect","output":MISSING});
    assert!(frozen["tail"] == json!([call, missing]) && frozen["usage"] == usage);
    assert!(
        frozen["generation"] == base["generation"]
            && frozen["stamp"]["id"]
                .as_str()
                .is_some_and(|s| !s.is_empty())
    );
    let mut trace = Trace {
        case,
        gate: 0,
        base,
        x: frozen["stamp"]["id"].clone(),
        y: Value::Null,
        items: [
            message(RESPONSES, "user", &prompt),
            call,
            missing,
            Value::Null,
            message(RESPONSES, "user", NEXT),
        ],
    };
    rows.push(trace.sample(&owner, 0));
    first(&mut owner, &route, turn, reservation, fault, &mut trace);
    rows.push(trace.sample(&owner, 1));
    trace.gate = if immediate {
        drop(owner);
        owner = reopen();
        3
    } else {
        let before = owner.idle().unwrap();
        assert!(owner.reclaim().unwrap());
        match owner.refresh(&store, &settings, Some(before)).unwrap() {
            Refresh::Current => 1,
            Refresh::Reloaded => 2,
            Refresh::InvalidConfig(_) => panic!("unexpected invalid fixture config"),
        }
    };
    rows.push(trace.sample(&owner, 2));
    if fault == Fault::Append {
        // A settled summary without committing a replacement history.
        owner.meter.begin_compaction();
        let id = owner.submit_summary("synthetic").unwrap();
        trace.y = read(&dir.0.join(META))["summary_submission"]["id"].clone();
        assert_eq!(trace.id(&trace.y), 2);
        let summary = json!({
            "input_tokens":12, "output_tokens":3,
            "input_tokens_details":{"cached_tokens":2,"cache_write_tokens":0}
        });
        owner.account(&route, &summary, Some(id)).unwrap();
    } else {
        owner.submit(&store, &settings, &route, NEXT, &[]).unwrap();
    }
    rows.push(trace.sample(&owner, 3));
    drop(owner);
    for stage in [4, 5] {
        let resumed = reopen();
        rows.push(trace.sample(&resumed, stage));
    }
}

#[test]
fn dirty_refresh() {
    let mut rows = Vec::new();
    for (i, (fault, immediate)) in [
        (Fault::Clean, false),
        (Fault::Probe, true),
        (Fault::Probe, false),
        (Fault::Append, true),
        (Fault::Append, false),
    ]
    .into_iter()
    .enumerate()
    {
        exercise(i as u64, fault, immediate, &mut rows);
    }
    assert_eq!(rows.len(), 30);
    // A returned error must not leave the next command ahead of the debt.
    // Fresh opens and reclaimed owners must agree *before* competing work,
    // not just on a final total made equal by losing a tool result.
    assert_eq!(rows[2][2], 1, "clean revision should remain current");
    for (immediate, same) in [(1, 2), (3, 4)] {
        for stage in 2..6 {
            let resumed = &rows[6 * immediate + stage];
            let reclaimed = &rows[6 * same + stage];
            assert_eq!(resumed[2], 3);
            assert_eq!(reclaimed[2], 2, "unchanged pending turn needs recovery");
            assert_eq!(&reclaimed[3..], &resumed[3..]);
        }
    }
    for (case, samples) in rows.as_chunks::<6>().0.iter().enumerate() {
        let summary = case >= 3;
        let paid = &samples[2];
        assert_eq!(&paid[4..11], &[1, 1, 3, 27, 1, 0, 0]);
        assert_eq!(paid[14], 1);
        let final_state = &samples[5];
        assert_eq!(&samples[3][3..], &samples[4][3..]);
        assert_eq!(&samples[4][3..], &final_state[3..]);
        let items = match case {
            0 => 1245,
            1 | 2 => 1235,
            _ => 124,
        };
        assert_eq!(final_state[13], items);
        assert_eq!(final_state[31], items);
        assert_eq!(final_state[14], if summary { 12 } else { 1 });
        assert_eq!(final_state[15], 1);
        assert_eq!(final_state[16], u64::from(summary));
    }
    crate::receipts::observe("dirtyRefresh.json", &rows);
}
