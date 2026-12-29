//! Isolate checkpoint-only recovery at an unchanged interactive idle revision.

// Rust guideline compliant 2026-08-12

use super::{META, PENDING, events, journal, read};
use crate::{
    auth::Store,
    config::{RESPONSES, Route},
    history::Record,
    session::{OpenMode, Refresh, Session, hex, message},
};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{fs, io::ErrorKind, os::unix::fs::MetadataExt};

const STATE: &str = ".state/checkpoint.json";
const GOOD: &str = ".state/transcript.last_good.json";
const ITEMS: &str = "transcript.json";
const U: &str = "initial question";
const V: &str = "second question";
const W: &str = "edited question";
type Row = [u64; 32];
type Version = Option<(u64, u64, i64, i64)>;

// Independently check the file observations, not the private refresh verdict.
fn versions(dir: &Store) -> [Version; 5] {
    [META, "config.json", "prompt.md", STATE, PENDING].map(|name| {
        match fs::symlink_metadata(dir.0.join(name)) {
            Ok(m) => {
                assert!(m.is_file());
                Some((m.ino(), m.len(), m.mtime(), m.mtime_nsec()))
            }
            Err(e) if e.kind() == ErrorKind::NotFound => None,
            Err(_) => panic!("could not inspect fixture revision"),
        }
    })
}

fn digest(bytes: &[u8]) -> [u8; 32] {
    Sha256::digest(bytes).into()
}

fn number(v: &Value) -> u64 {
    v.as_u64().expect("missing unsigned field")
}

struct Trace {
    case: u64,
    result: u64,
    gate: u64,
    base: Value,
    seed: Vec<u8>,
    target: Vec<u8>,
    symbols: [Value; 4],
}

impl Trace {
    fn items(&self, values: &[Value]) -> u64 {
        values.iter().fold(0u64, |n, item| {
            let code = match self.symbols.iter().position(|v| v == item) {
                Some(i) => i as u64 + 1,
                None if item["role"] == "developer" => 5,
                None => 6,
            };
            n.checked_mul(10).unwrap().checked_add(code).unwrap()
        })
    }

    fn delta(&self, m: &Value) -> u64 {
        number(&m["generation"])
            .checked_sub(number(&self.base["generation"]))
            .unwrap()
    }

    fn sample(&self, s: &Session, stage: u64) -> Row {
        let dir = &s.dir.0;
        let m = read(&dir.join(META));
        let live = s.meta("running");
        let raw = fs::read(dir.join(ITEMS)).unwrap();
        let transcript: Value = serde_json::from_slice(&raw).unwrap();
        let hash = digest(&raw);
        let sha = hex(&hash);
        let bytes = fs::read(dir.join(GOOD)).unwrap();
        let good: Value = serde_json::from_slice(&bytes).unwrap();
        let class = if bytes == self.seed {
            1
        } else if bytes == self.target {
            2
        } else {
            3
        };
        let log = journal(dir);
        let usage = events(&log, "usage");
        let count = |kind: &str| events(&log, kind).len() as u64;
        let x = &self.base["last_billing_id"];
        let mut mask = u64::from(&m["last_billing_id"] == x)
            | (u64::from(&live["last_billing_id"] == x) << 1)
            | (u64::from(!m["billing_receipt"].is_null()) << 2)
            | (u64::from(!live["billing_receipt"].is_null()) << 3)
            | (u64::from(usage.len() == 1 && &usage[0]["billing_id"] == x) << 4);
        let cp = dir.join(STATE);
        let checkpoint = if cp.try_exists().unwrap() {
            let c = read(&cp);
            mask |= u64::from(&c["meta"]["last_billing_id"] == x) << 5;
            mask |= u64::from(!c["meta"]["billing_receipt"].is_null()) << 6;
            [
                self.items(c["items"].as_array().unwrap()),
                self.delta(&c),
                u64::from(c["previous_hash"] == json!(digest(&self.seed))),
                u64::from(c["hash"] == json!(hash)),
            ]
        } else {
            [0; 4]
        };
        let pending = dir.join(PENDING).try_exists().unwrap();
        assert!(!pending && count("tool_start") == 0 && count("tool_end") == 0);
        // Neither a pending batch nor an outstanding charge can select the slow path.
        if stage <= 1 {
            for image in [&m, &live] {
                assert!(
                    image["billing_receipt"].is_null()
                        && image["summary_receipt"].is_null()
                        && image["summary_submission"].is_null()
                        && image["thread_goal"].is_null()
                );
            }
        }
        assert!(
            m["session_id"] == self.base["session_id"] && live["session_id"] == m["session_id"]
        );
        // Schedule 0–3; pending/checkpoint 4–8; last-good 9–11; disk/live
        // 12–25; raw journal counts 26–30; original receipt identity 31.
        [
            self.case,
            stage,
            self.gate,
            self.result,
            u64::from(pending),
            checkpoint[0],
            checkpoint[1],
            checkpoint[2],
            checkpoint[3],
            self.items(good["items"].as_array().unwrap()),
            good.get("tail")
                .map_or(0, |tail| self.items(tail.as_array().unwrap())),
            class,
            self.items(transcript["items"].as_array().unwrap()),
            self.items(&s.items),
            self.delta(&m),
            self.delta(&live),
            u64::from(m["transcript_sha"] == sha),
            u64::from(live["transcript_sha"] == sha),
            number(&m["transcript_edits"]),
            number(&live["transcript_edits"]),
            u64::from(m["transcript_edit_pending"].as_bool().unwrap()),
            u64::from(live["transcript_edit_pending"].as_bool().unwrap()),
            number(&m["turn"]),
            number(&m["model_calls"]),
            number(&live["turn"]),
            number(&live["model_calls"]),
            count("session"),
            count("user"),
            usage.len() as u64,
            count("context_edit"),
            count("recovery"),
            mask,
        ]
    }

    // The original last-good file is moved, not reconstructed. The attempted
    // replacement and actual transcript must both contain the second question.
    fn submit(
        &mut self,
        s: &mut Session,
        store: &Store,
        settings: &Value,
        route: &Route,
        fault: bool,
    ) {
        let good = s.dir.0.join(GOOD);
        let previous = s.dir.0.join("previous-good");
        if fault {
            fs::rename(&good, &previous).unwrap();
            fs::create_dir(&good).unwrap();
        }
        let result = s.submit(store, settings, route, V, &[]);
        self.target = fs::read(s.dir.0.join(ITEMS)).unwrap();
        let transcript: Value = serde_json::from_slice(&self.target).unwrap();
        assert_eq!(self.items(transcript["items"].as_array().unwrap()), 123);
        if !fault {
            result.unwrap();
            self.result = 1;
            return;
        }
        let error = result.unwrap_err();
        let failure = error
            .downcast_ref::<tempfile::PersistError>()
            .expect("expected last-good persist failure");
        let temp = failure.file.path().to_owned();
        assert!(temp.parent() == Some(s.dir.0.as_path()));
        assert!(fs::read(&temp).unwrap() == self.target);
        drop(error);
        assert!(!temp.try_exists().unwrap());
        fs::remove_dir(&good).unwrap();
        fs::rename(previous, &good).unwrap();
        assert!(fs::read(&good).unwrap() == self.seed);
        let c = read(&s.dir.0.join(STATE));
        assert!(
            c["items"] == transcript["items"]
                && c["rollback"].is_null()
                && c["migration"].is_null()
        );
        assert_eq!(self.delta(&c), 1);
        assert!(
            c["meta"]["generation"] == c["generation"]
                && c["meta"]["session_id"] == self.base["session_id"]
        );
        assert!(
            c["previous_hash"] == json!(digest(&self.seed))
                && c["hash"] == json!(digest(&self.target))
        );
        assert!(
            c["meta"]["billing_receipt"].is_null()
                && c["meta"]["transcript_sha"] == hex(&digest(&self.target))
                && c["meta"]["summary_receipt"].is_null()
                && c["meta"]["summary_submission"].is_null()
                && c["meta"]["last_billing_id"] == self.base["last_billing_id"]
        );
        self.result = 2;
    }

    fn edit(&self, dir: &Store) {
        let mut snapshot: Value = serde_json::from_slice(&self.target).unwrap();
        snapshot["items"][2] = self.symbols[3].clone();
        dir.write(ITEMS, &serde_json::to_vec_pretty(&snapshot).unwrap())
            .unwrap();
        let raw = fs::read(dir.0.join(ITEMS)).unwrap();
        assert!(digest(&raw) != digest(&self.target) && digest(&raw) != digest(&self.seed));
        assert!(serde_json::from_slice::<Value>(&raw).unwrap() == snapshot);
    }
}

fn exercise(case: u64, rows: &mut Vec<Row>) {
    let passive = case & 1 != 0;
    let fault = case & 2 != 0;
    let edit = case & 4 != 0;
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
    let mut record = Record::new(&route, false, store.0.clone(), "checkpoint").unwrap();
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
    let answer = json!({"type":"message", "role":"assistant", "id":null,
        "content":[{"type":"output_text","text":"initial answer","annotations":[]}]});
    let usage = json!({"input_tokens":100,"output_tokens":7,
        "input_tokens_details":{"cached_tokens":80,"cache_write_tokens":5}});
    owner.submit(&store, &settings, &route, U, &[]).unwrap();
    owner
        .finish_turn(&route, vec![answer.clone()], &usage, true)
        .unwrap();
    let base = read(&dir.0.join(META));
    let seed = fs::read(dir.0.join(ITEMS)).unwrap();
    assert!(
        seed == fs::read(dir.0.join(GOOD)).unwrap() && !dir.0.join(STATE).try_exists().unwrap()
    );
    assert!(base["transcript_sha"] == hex(&digest(&seed)) && base["billing_receipt"].is_null());
    assert!(
        base["last_billing_id"]
            .as_str()
            .is_some_and(|id| !id.is_empty())
    );
    let user = |text: &str| message(RESPONSES, "user", text);
    let mut trace = Trace {
        case,
        result: 0,
        gate: 0,
        base,
        seed,
        target: Vec::new(),
        symbols: [user(U), answer, user(V), user(W)],
    };
    let initial = trace.sample(&owner, 0);
    assert_eq!((initial[12], initial[13], initial[31]), (12, 12, 19));
    rows.push(initial);
    trace.submit(&mut owner, &store, &settings, &route, fault);
    rows.push(trace.sample(&owner, 1));
    let watched = versions(&dir);
    trace.gate = if passive {
        drop(owner);
        if edit {
            trace.edit(&dir);
        }
        assert!(versions(&dir) == watched);
        owner = reopen();
        3
    } else {
        let before = owner.idle().unwrap();
        if edit {
            trace.edit(&dir);
        }
        assert!(owner.reclaim().unwrap());
        assert!(versions(&dir) == watched);
        match owner.refresh(&store, &settings, Some(before)).unwrap() {
            Refresh::Current => 1,
            Refresh::Reloaded => 2,
            Refresh::InvalidConfig(_) => panic!("invalid fixture settings"),
        }
    };
    rows.push(trace.sample(&owner, 2));
    owner.prepare(&route).unwrap();
    rows.push(trace.sample(&owner, 3));
    drop(owner);
    for stage in [4, 5] {
        let next = reopen();
        rows.push(trace.sample(&next, stage));
    }
}

#[test]
fn checkpoint_refresh() {
    let mut rows = Vec::new();
    for case in 0..8 {
        exercise(case, &mut rows);
    }
    assert_eq!(rows.len(), 48);
    let (cases, extra) = rows.as_chunks::<6>();
    assert!(extra.is_empty());
    for [_, returned, gate, prepared, first, second] in cases {
        let case = gate[0];
        let fault = case & 2 != 0;
        let edited = u64::from(case & 4 != 0);
        assert_eq!(returned[5], if fault { 123 } else { 0 });
        if case & 1 == 0 {
            assert_eq!(gate[2], if fault { 2 } else { 1 });
        }
        for row in [gate, prepared, first, second] {
            assert_eq!(row[5], 0, "checkpoint survived the gate");
            assert_eq!((row[28], row[31]), (1, 19));
        }
        for row in [prepared, first, second] {
            assert_eq!((row[18], row[19], row[29]), (edited, edited, edited));
            assert_eq!(row[12], row[13]);
            assert_eq!(row[14], row[15]);
        }
    }
    crate::receipts::observe("checkpointRefresh.json", &rows);
}
