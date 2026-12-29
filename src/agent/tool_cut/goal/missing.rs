//! Isolate transcript loss from malformed content while a goal tail is owed.

// Rust guideline compliant 2026-08-12

use super::{META, MISSING, PENDING, events, journal, read};
use crate::{
    agent,
    auth::Store,
    config::{RESPONSES, Route},
    control::Control,
    goal::Goal,
    history::{Record, files::JOURNAL},
    session::{OpenMode, Session, hex, message},
};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    fs, io,
    os::unix::fs::MetadataExt,
    time::{Duration, Instant},
};

const ITEMS: &str = "transcript.json";
const GOOD: &str = ".state/transcript.last_good.json";
const STATE: &str = ".state/checkpoint.json";
const USER: &str = "earlier question";
type Row = [u64; 32];

// The first entry is the only input allowed to change between the source and
// the damaged image. Include the raw journal even though we also parse it.
type Image = [Option<Vec<u8>>; 10];
fn image(dir: &Store) -> Image {
    [
        ITEMS,
        GOOD,
        PENDING,
        META,
        STATE,
        JOURNAL,
        "messages.json",
        "config.json",
        "prompt.md",
        "session.json",
    ]
    .map(|name| match fs::read(dir.0.join(name)) {
        Ok(bytes) => Some(bytes),
        Err(e) if e.kind() == io::ErrorKind::NotFound => None,
        Err(_) => panic!("fixture read failed"),
    })
}

fn number(v: &Value) -> u64 {
    v.as_u64().expect("missing unsigned field")
}

fn digit(n: u64, d: u64) -> u64 {
    n.checked_mul(10).unwrap().checked_add(d).unwrap()
}

struct Trace {
    case: u64,
    base: Value,
    x: Value,
    symbols: [Value; 6],
}

impl Trace {
    fn id(&self, id: &Value) -> u64 {
        if id.is_null() {
            return 0;
        }
        assert!(id.as_str().is_some_and(|v| !v.is_empty()));
        if id == &self.base["last_billing_id"] {
            1
        } else if id == &self.x {
            2
        } else {
            3
        }
    }

    // Earlier user and answer, goal submission, call, actual output, placeholder.
    fn items(&self, values: &[Value]) -> u64 {
        values.iter().fold(0, |n, item| {
            let d = match self.symbols.iter().position(|v| v == item) {
                Some(i) => i as u64 + 1,
                None if item["role"] == "developer" => 7,
                None => 8,
            };
            digit(n, d)
        })
    }

    fn sample(
        &self,
        dir: &Store,
        source: &Image,
        stage: u64,
        outcome: u64,
        owner: Option<&Session>,
    ) -> Row {
        let now = image(dir);
        let m: Value = serde_json::from_slice(now[3].as_deref().unwrap()).unwrap();
        let good: Value = serde_json::from_slice(now[1].as_deref().unwrap()).unwrap();
        let log = journal(&dir.0);
        let count = |kind: &str| events(&log, kind).len() as u64;
        assert!(m["session_id"] == self.base["session_id"] && m["bash_calls"] == 0);
        let starts = events(&log, "tool_start");
        let ends = events(&log, "tool_end");
        assert_eq!((starts.len(), ends.len()), (1, 1));
        assert!(
            starts[0]["call_id"] == self.symbols[3]["call_id"] && starts[0]["name"] == "get_goal"
        );
        assert!(
            ends[0]["call_id"] == starts[0]["call_id"]
                && ends[0]["result"] == self.symbols[4]["output"]
        );
        let ids = events(&log, "usage").into_iter().fold(0, |n, e| {
            let id = self.id(&e["billing_id"]);
            assert_ne!(id, 0);
            digit(n, id)
        });
        let (kind, transcript, matches) = if let Some(raw) = &now[0] {
            let sha = hex(&Sha256::digest(raw));
            let same = u64::from(m["transcript_sha"] == sha);
            match serde_json::from_slice::<Value>(raw) {
                Ok(v) if v["items"].is_array() => (
                    if now[0] == source[1] { 2 } else { 3 },
                    self.items(v["items"].as_array().unwrap()),
                    same,
                ),
                _ => (1, 0, same),
            }
        } else {
            (0, 0, 0)
        };
        let pending = if now[2].is_none() {
            0
        } else if now[2] == source[2] {
            1
        } else {
            2
        };
        let goal = &m["thread_goal"];
        let status = match goal["status"].as_str() {
            None if goal.is_null() => 0,
            Some("active") => 1,
            Some("paused") => 2,
            Some("budget_limited") => 3,
            Some("usage_limited") => 4,
            Some("complete") => 5,
            Some("blocked") => 6,
            _ => panic!("unknown goal status"),
        };
        // Schedule 0–2, generation and files 3–11, durable state 12–23,
        // journal 24–29, returned items and protected-image equality 30–31.
        [
            self.case,
            stage,
            outcome,
            number(&m["generation"])
                .checked_sub(number(&self.base["generation"]))
                .unwrap(),
            pending,
            u64::from(now[4].is_some()),
            kind,
            transcript,
            self.items(good["items"].as_array().unwrap()),
            good.get("tail")
                .map_or(0, |v| self.items(v.as_array().unwrap())),
            u64::from(now[1] == source[1]),
            matches,
            u64::from(m["transcript_edit_pending"].as_bool().unwrap()),
            number(&m["transcript_edits"]),
            number(&m["turn"]),
            number(&m["model_calls"]),
            number(&m["input_tokens"]),
            number(&m["cached_tokens"]),
            number(&m["output_tokens"]),
            number(&m["tool_calls"]),
            status,
            if goal.is_null() {
                0
            } else {
                number(&goal["tokens_used"])
            },
            self.id(&m["last_billing_id"]),
            self.id(&m["billing_receipt"]["billing_id"]),
            ids,
            count("recovery"),
            count("context_edit"),
            count("session"),
            starts.len() as u64,
            ends.len() as u64,
            owner.map_or(0, |s| self.items(&s.items)),
            u64::from(&now == source),
        ]
    }
}

// Create the actual receipt between the charge commit and usage append. Only
// the journal link count changes; drop the extra name before closing the owner.
fn interrupt_append(s: &mut Session, route: &Route, turn: agent::Turn) {
    let original = s.dir.0.join(JOURNAL);
    let link = s.dir.0.join("second-name");
    fs::hard_link(&original, &link).unwrap();
    assert_eq!(fs::metadata(&original).unwrap().nlink(), 2);
    let result = s.finish_turn(route, turn.items, &turn.usage, false);
    fs::remove_file(&link).unwrap();
    assert_eq!(fs::metadata(&original).unwrap().nlink(), 1);
    let error = result.unwrap_err();
    assert_eq!(
        error.downcast_ref::<io::Error>().unwrap().kind(),
        io::ErrorKind::InvalidData
    );
}

fn seed(case: u64, store: &Store, settings: &Value) -> (Store, Trace) {
    let prior = case >= 6;
    let receipt = (case / 3) & 1 != 0;
    let route = Route {
        provider: RESPONSES.into(),
        model: "local".into(),
        base: "https://example.invalid".into(),
        effort: "high".into(),
        mode: "none".into(),
        key: None,
        gateway: Value::Null,
    };
    let mut record = Record::new(&route, false, store.0.clone(), "missing").unwrap();
    record.cwd = store.0.clone();
    record.config = json!({"project_instructions":false,"context_window":32768});
    let mut s = Session::open(store, settings, record, OpenMode::New, false).unwrap();
    let dir = Store(s.dir.0.clone());
    let answer = json!({"type":"message", "role":"assistant", "id":null,
        "content":[{"type":"output_text","text":"prior answer","annotations":[]}]});
    if prior {
        let usage = json!({"input_tokens":12,"output_tokens":3,
            "input_tokens_details":{"cached_tokens":2,"cache_write_tokens":0}});
        s.submit(store, settings, &route, USER, &[]).unwrap();
        s.finish_turn(&route, vec![answer.clone()], &usage, true)
            .unwrap();
    }
    let mut goal = Goal::new("verify the saved tail", Some(100)).unwrap();
    goal.start().unwrap();
    let prompt = goal.prompt();
    s.goal = Some(goal);
    s.submit(store, settings, &route, &prompt, &[]).unwrap();
    let base = read(&dir.0.join(META));
    let prefix = fs::read(dir.0.join(ITEMS)).unwrap();
    assert!(prefix == fs::read(dir.0.join(GOOD)).unwrap());
    assert!(base["transcript_sha"] == hex(&Sha256::digest(&prefix)));
    assert!(base["billing_receipt"].is_null() && !dir.0.join(STATE).try_exists().unwrap());
    assert_eq!(number(&base["turn"]), u64::from(prior));
    assert_eq!(base["last_billing_id"].is_string(), prior);
    let usage = json!({"input_tokens":100,"output_tokens":7,
        "input_tokens_details":{"cached_tokens":80,"cache_write_tokens":5}});
    let call =
        json!({"type":"function_call","call_id":"review","name":"get_goal","arguments":"{}"});
    let mut turn =
        agent::decode_response(json!({"status":"completed","output":[call],"usage":usage}))
            .unwrap();
    let token = agent::reserve(&mut s, &route, &mut turn).unwrap();
    let reserved = read(&dir.0.join(PENDING));
    let placeholder = json!({"type":"function_call_output","call_id":"review","output":MISSING});
    assert!(reserved["tail"] == json!([call, placeholder]) && reserved["usage"] == usage);
    let control = Control::preview(Default::default(), Instant::now() + Duration::from_secs(30));
    agent::perform(
        token,
        &mut s,
        &route,
        &control,
        &mut turn,
        |_, _, _, _, _| panic!("unexpected dispatch"),
    )
    .unwrap();
    let returned = turn.items[1].clone();
    let preview: Value = serde_json::from_str(returned["output"].as_str().unwrap()).unwrap();
    assert!(preview["tokens_used"] == 27 && preview["status"] == "active");
    let frozen = fs::read(dir.0.join(PENDING)).unwrap();
    let p: Value = serde_json::from_slice(&frozen).unwrap();
    assert!(p["stamp"] == reserved["stamp"] && p["generation"] == base["generation"]);
    assert!(p["stamp"]["ts"].is_number() && p["billing"] == reserved["billing"]);
    assert!(p["usage"] == usage && p["tail"] == json!([call, returned]));
    assert!(p["tool_calls"] == 1 && p["bash_calls"] == 0);
    if receipt {
        interrupt_append(&mut s, &route, turn);
    }
    drop(s);
    assert!(frozen == fs::read(dir.0.join(PENDING)).unwrap());
    assert!(
        prefix == fs::read(dir.0.join(ITEMS)).unwrap()
            && prefix == fs::read(dir.0.join(GOOD)).unwrap()
    );
    let trace = Trace {
        case,
        base,
        x: p["stamp"]["id"].clone(),
        symbols: [
            message(RESPONSES, "user", USER),
            answer,
            message(RESPONSES, "user", &prompt),
            call,
            returned,
            placeholder,
        ],
    };
    assert_eq!(trace.id(&trace.x), 2);
    (dir, trace)
}

fn resume(store: &Store, settings: &Value, dir: &Store) -> (u64, Option<Session>) {
    let Ok(record) = Record::load(dir) else {
        return (2, None);
    };
    match Session::open(store, settings, record, OpenMode::Resume, false) {
        Ok(s) => (1, Some(s)),
        Err(error) => {
            let code = match error.downcast_ref::<io::Error>().map(io::Error::kind) {
                Some(io::ErrorKind::InvalidData) => 3,
                Some(_) => 4,
                None => 5,
            };
            (code, None)
        }
    }
}

fn exercise(case: u64, rows: &mut Vec<Row>) {
    let temp = tempfile::tempdir().unwrap();
    let store = Store(temp.path().canonicalize().unwrap());
    let settings = json!({});
    let (dir, trace) = seed(case, &store, &settings);
    let original = image(&dir);
    let mut initial = trace.sample(&dir, &original, 0, 0, None);
    let prior = case >= 6;
    let receipt = (case / 3) & 1 != 0;
    assert_eq!(
        (initial[3], initial[4], initial[5], initial[6]),
        (0, 1, 0, 2)
    );
    assert_eq!(initial[7], if prior { 123 } else { 3 });
    let calls = u64::from(prior) + u64::from(receipt);
    assert_eq!((initial[14], initial[15]), (calls, calls));
    assert_eq!(initial[8], initial[7]);
    assert_eq!(
        (initial[9], initial[10], initial[11], initial[12]),
        (0, 1, 1, 0)
    );
    assert_eq!(
        (initial[20], initial[21]),
        (1, if receipt { 27 } else { 0 })
    );
    assert_eq!(initial[22], if receipt { 2 } else { u64::from(prior) });
    assert_eq!(initial[23], if receipt { 2 } else { 0 });
    assert_eq!(initial[24], u64::from(prior));
    let transcript = dir.0.join(ITEMS);
    let clean = match case % 3 {
        0 => true,
        1 => {
            fs::write(&transcript, b"{").unwrap();
            false
        }
        _ => {
            fs::remove_file(&transcript).unwrap();
            false
        }
    };
    let damaged = image(&dir);
    assert!(original[1..] == damaged[1..]);
    assert_eq!(original == damaged, clean);
    // The reference for this bit is the post-damage image at every cut.
    initial[31] = u64::from(original == damaged);
    rows.push(initial);
    let input = trace.sample(&dir, &damaged, 1, 0, None);
    assert_eq!(input[6], 2 - case % 3);
    rows.push(input);
    for stage in [2, 3] {
        let (outcome, owner) = resume(&store, &settings, &dir);
        if clean {
            assert_eq!(outcome, 1);
        }
        rows.push(trace.sample(&dir, &damaged, stage, outcome, owner.as_ref()));
    }
}

#[test]
fn missing_transcript() {
    unverifiable();
    let mut rows = Vec::new();
    for case in 0..12 {
        exercise(case, &mut rows);
    }
    assert_eq!(rows.len(), 48);
    for block in rows.as_chunks::<4>().0 {
        let expected = block[0][7] * 100 + 45;
        for row in &block[2..] {
            assert_eq!((row[2], row[3], row[4], row[5]), (1, 1, 0, 0));
            assert_eq!((row[7], row[8], row[30]), (expected, expected, expected));
            assert_eq!((row[20], row[21], row[22], row[23]), (2, 27, 2, 0));
            assert_eq!(
                (row[24], row[25], row[26]),
                (if expected == 345 { 2 } else { 12 }, 1, 0)
            );
        }
    }
    crate::receipts::observe("missingTranscript.json", &rows);
}

// Refuse ambiguous reconstruction before any attempt to repair the
// receipt, create a child or advertise a new transcript generation.
fn unverifiable() {
    for field in [
        "content",
        "transcript_bytes",
        "transcript_edit_pending",
        "transcript_sha",
    ] {
        let temp = tempfile::tempdir().unwrap();
        let store = Store(temp.path().canonicalize().unwrap());
        let settings = json!({});
        let (dir, _) = seed(5, &store, &settings);
        fs::remove_file(dir.0.join(ITEMS)).unwrap();
        if field == "content" {
            dir.write(GOOD, &serde_json::to_vec(&json!({"items":[]})).unwrap())
                .unwrap();
        } else {
            let mut meta = read(&dir.0.join(META));
            meta[field] = match field {
                "transcript_bytes" => json!(number(&meta[field]) + 1),
                "transcript_edit_pending" => json!(true),
                _ => json!("unrelated"),
            };
            dir.write(META, &serde_json::to_vec_pretty(&meta).unwrap())
                .unwrap();
        }
        let before = image(&dir);
        for mode in [OpenMode::Resume, OpenMode::Fork, OpenMode::Resume] {
            let record = Record::load(&dir).unwrap();
            let err = Session::open(&store, &settings, record, mode, false)
                .err()
                .expect("ambiguous prefix must not be accepted");
            assert!(err.is::<crate::session::UnverifiedPrefix>());
            assert!(image(&dir) == before);
            assert_eq!(fs::read_dir(store.sessions().unwrap()).unwrap().count(), 1);
        }
    }
}
