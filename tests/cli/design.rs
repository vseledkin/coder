//! Record observable CLI behavior for the Lean model in verification/Coder.

// Rust guideline compliant 2026-08-12

use super::{Fixture, body, reply, runtime::session, text};
use serde_json::{Value, json};
use std::{fs, time::Duration};
use wait_timeout::ChildExt;

pub(super) fn observe(name: &str, rows: &[Vec<u64>]) {
    crate::receipts::observe(name, rows);
}

#[test]
fn receipt_owner_and_single_write_are_enforced() {
    use std::io::ErrorKind;

    let dir = tempfile::tempdir().unwrap();
    let plan =
        "core design::receipt_owner_and_single_write_are_enforced sample\ncore other foreign";
    let write = |name, value: u64| crate::receipts::write(dir.path(), plan, name, &[[value]]);
    for name in ["foreign.json", "unregistered.json"] {
        assert_eq!(write(name, 1).unwrap_err().kind(), ErrorKind::InvalidInput);
        assert!(!dir.path().join(name).exists());
    }
    write("sample.json", 1).unwrap();
    assert_eq!(
        write("sample.json", 2).unwrap_err().kind(),
        ErrorKind::AlreadyExists
    );
    assert_eq!(fs::read(dir.path().join("sample.json")).unwrap(), b"[[1]]");
}

#[derive(Clone, Copy, Debug)]
#[repr(u64)]
enum Reply {
    Answer,
    Empty,
    Cutoff,
    Bash,
    Incomplete,
}

impl Reply {
    fn response(self, number: usize) -> Value {
        match self {
            Self::Answer => text("ok"),
            Self::Empty => json!({"status":"completed", "output":[]}),
            Self::Cutoff => json!({"status":"incomplete","output":text("fragment")["output"],
                "incomplete_details":{"reason":"max_output_tokens"}}),
            Self::Bash | Self::Incomplete => {
                let partial = matches!(self, Self::Incomplete);
                json!({
                    "status":if partial {"incomplete"} else {"completed"},
                    "incomplete_details":partial.then(|| json!({"reason":"max_output_tokens"})),
                    "output":[{"type":"function_call","name":"bash","call_id":format!("c{number}"),
                        "status":if partial {"incomplete"} else {"completed"},
                        "arguments":json!({"command":"printf x >> witness"}).to_string()}]
                })
            }
        }
    }
}

#[test]
fn agent_histories() {
    use Reply::*;
    let cases: &[(bool, u64, &[Reply])] = &[
        (false, 1, &[Answer]),
        (true, 3, &[Empty, Empty, Answer]),
        (false, 4, &[Empty, Empty, Empty]),
        (true, 1, &[Cutoff]),
        (true, 2, &[Cutoff, Answer]),
        (false, 2, &[Bash, Answer]),
        (true, 2, &[Bash, Answer]),
        (true, 2, &[Incomplete, Answer]),
        (true, 3, &[Bash, Incomplete, Bash]),
        (true, 6, &[Empty, Empty, Bash, Empty, Empty, Answer]),
    ];
    let mut rows = Vec::new();
    for &(allow, limit, script) in cases {
        let f = Fixture::new();
        let limit_arg = limit.to_string();
        let mut args = vec!["--max-turns", &limit_arg];
        if allow {
            args.push("--allow-bash");
        }
        let mut child = f.task(&args);
        let mut row = vec![u64::from(allow), limit];
        for (i, input) in script.iter().enumerate() {
            let mut request = f.request("/responses");
            let wire = body(&mut request);
            assert_eq!(
                wire["tools"].as_array().is_some_and(|a| !a.is_empty()),
                allow
            );
            reply(request, 200, input.response(i));
            row.push(*input as u64);
        }
        if child
            .wait_timeout(Duration::from_secs(5))
            .unwrap()
            .is_none()
        {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!("extra request or stalled CLI after {script:?}");
        }
        let out = child.wait_with_output().unwrap();
        let meta: Value =
            serde_json::from_slice(&fs::read(session(&f).join(".state/meta.json")).unwrap())
                .unwrap();
        let status = match meta["status"].as_str().unwrap() {
            "done" => 1,
            "stopped_max_turns" => 2,
            "error" => 3,
            other => panic!("unexpected {other} after {script:?}"),
        };
        assert_eq!(out.status.success(), status == 1);
        let witness = f.home.path().join("witness");
        let bytes = if witness.try_exists().unwrap() {
            fs::read(witness).unwrap()
        } else {
            vec![]
        };
        assert_eq!(
            bytes,
            vec![b'x'; meta["bash_calls"].as_u64().unwrap() as usize]
        );
        assert_eq!(meta["model_calls"], script.len());
        if !allow {
            assert!(bytes.is_empty());
        }
        row.extend([
            status,
            meta["model_calls"].as_u64().unwrap(),
            meta["tool_calls"].as_u64().unwrap(),
            bytes.len() as u64,
        ]);
        rows.push(row);
    }
    observe("agent.json", &rows);
}

// These names and files belong to a private synthetic plan, never the active
// receipt directory. Only the parent publishes the aggregate observation.
const RECORDER_OWNER: &str = "design::recorder_fidelity";
const RECORDER_WORKER: &str = "receipt-worker";
const RECORDER_CHILD: &str = "CODER_TEST_RECORDER_DISABLED";
const RECORDER_FILE: &str = "recorderFidelity.json";

struct RecorderRow<'a> {
    values: &'a [u64],
    tally: Option<&'a std::cell::Cell<u64>>,
}

impl serde::Serialize for RecorderRow<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        if let Some(tally) = self.tally {
            tally.set(tally.get() + 1);
        }
        serde::Serialize::serialize(self.values, serializer)
    }
}

fn recorder_snapshot(root: &std::path::Path) -> std::collections::BTreeMap<String, Vec<u8>> {
    fs::read_dir(root)
        .unwrap()
        .map(|file| {
            let entry = file.unwrap();
            assert!(entry.file_type().unwrap().is_file());
            (
                entry.file_name().into_string().unwrap(),
                fs::read(entry.path()).unwrap(),
            )
        })
        .collect()
}

fn recorder_bytes(bytes: Option<&Vec<u8>>) -> u64 {
    match bytes.map(Vec::as_slice) {
        None => 0,
        Some(b"[[1,2],[34]]") => 1,
        Some(b"[[9,8,7]]") => 2,
        Some(b"[[0]]\n") => 3,
        _ => panic!("unexpected recorder bytes"),
    }
}

fn recorder_probe(
    root: &std::path::Path,
    plan: &str,
    parent: std::thread::ThreadId,
    case: u64,
    name: &str,
) -> Vec<u64> {
    use std::{io::ErrorKind, thread};
    let current = thread::current();
    let relation = match (current.name(), current.id() == parent) {
        (Some(RECORDER_OWNER), true) if case == 15 => 4,
        (Some(RECORDER_OWNER), true) => 0,
        (Some(RECORDER_WORKER), false) => 1,
        (None, false) => 2,
        (Some(RECORDER_OWNER), false) => 3,
        _ => panic!("unexpected recorder probe thread"),
    };
    let expected_thread = match case {
        7 => 2,
        10 | 11 => 1,
        12 => 3,
        15 => 4,
        _ => 0,
    };
    assert_eq!(relation, expected_thread);
    let before = recorder_snapshot(root);
    let absent = root.join("absent");
    let destination = if case == 14 { absent.as_path() } else { root };
    let read_target = || {
        if name.is_empty() {
            return None;
        }
        match fs::read(destination.join(name)) {
            Ok(bytes) => Some(bytes),
            Err(e) if e.kind() == ErrorKind::NotFound => None,
            Err(e) => panic!("cannot inspect synthetic target: {e}"),
        }
    };
    let initial = read_target();
    let tally = std::cell::Cell::new(0);
    let mut payload = vec![RecorderRow {
        values: &[9, 8, 7],
        tally: Some(&tally),
    }];
    if case == 8 {
        payload[0].values = &[1, 2];
        payload.push(RecorderRow {
            values: &[34],
            tally: None,
        });
    }
    let result = if case == 15 {
        // This branch runs only in an env-cleared copy of the same libtest.
        // Never unset a process-global variable in the actual gate.
        assert!(std::env::var_os("CODER_TEST_RECEIPTS").is_none());
        assert!(before.is_empty());
        crate::receipts::observe(name, &payload);
        4
    } else {
        match crate::receipts::write(destination, plan, name, &payload) {
            Ok(()) => 0,
            Err(e) => match e.kind() {
                ErrorKind::InvalidInput => 1,
                ErrorKind::AlreadyExists => 2,
                ErrorKind::NotFound => 3,
                _ => panic!("unexpected recorder error in case {case}: {e}"),
            },
        }
    };
    let after = recorder_snapshot(root);
    let preserved = before
        .iter()
        .all(|(key, bytes)| after.get(key) == Some(bytes));
    let unchanged = before == after;
    let target = recorder_bytes(read_target().as_ref());
    assert_eq!(
        recorder_bytes(initial.as_ref()),
        match case {
            9 | 10 => 1,
            13 => 3,
            _ => 0,
        }
    );
    let expected = match case {
        8 => (0, 1, 1),
        9 => (2, 1, 1),
        10 => (1, 0, 1),
        11 | 12 => (0, 1, 2),
        13 => (2, 1, 3),
        14 => (3, 1, 0),
        15 => (4, 0, 0),
        0..=7 => (1, 0, 0),
        _ => unreachable!(),
    };
    assert_eq!((result, tally.get(), target), expected, "case={case}");
    assert!(preserved);
    assert_eq!(unchanged, result != 0);
    assert_eq!(after.len(), before.len() + usize::from(result == 0));
    if result == 0 {
        assert!(!before.contains_key(name));
    }
    vec![
        case,
        relation,
        result,
        tally.get(),
        before.len() as u64,
        after.len() as u64,
        recorder_bytes(initial.as_ref()),
        target,
        recorder_bytes(before.get("sample.json")),
        recorder_bytes(after.get("sample.json")),
        preserved.into(),
        unchanged.into(),
    ]
}

#[test]
fn recorder_fidelity() {
    use std::{env, process::Command, thread};
    const ARGS: [&str; 3] = ["--exact", RECORDER_OWNER, "--nocapture"];
    const PREFIX: &str = "DISABLED_RECORDER_ROW:";
    let parent = thread::current().id();
    assert_eq!(thread::current().name(), Some(RECORDER_OWNER));
    if env::var_os(RECORDER_CHILD).is_some() {
        assert!(
            env::args_os()
                .skip(1)
                .eq(ARGS.map(std::ffi::OsString::from))
        );
        assert!(env::var_os("CODER_TEST_RECEIPTS").is_none());
        let row = recorder_probe(&env::current_dir().unwrap(), "", parent, 15, RECORDER_FILE);
        // Use a bounded numeric stdout message, not a second receipt file.
        println!("\n{PREFIX}{}", serde_json::to_string(&row).unwrap());
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(root.join("prior.json"), b"[[0]]\n").unwrap();
    let plan = format!(
        "core {RECORDER_OWNER} sample\ncore {RECORDER_WORKER} foreign\n\
         core {RECORDER_OWNER} alias\ncore {RECORDER_OWNER} prior\n\
         core {RECORDER_OWNER} missingDir\ncore {RECORDER_OWNER} bad1\n\
         core {RECORDER_OWNER} \ncore  blank\ncore {RECORDER_OWNER}  spaced"
    );
    let mut rows = Vec::new();
    for (case, name) in [
        "foreign.json",
        "unregistered.json",
        "sample",
        "",
        ".json",
        "bad1.json",
        "spaced.json",
        "blank.json",
        "sample.json",
        "sample.json",
        "sample.json",
        "foreign.json",
        "alias.json",
        "prior.json",
        "missingDir.json",
    ]
    .into_iter()
    .enumerate()
    {
        let run = || recorder_probe(root, &plan, parent, case as u64, name);
        // Join each worker before the next snapshot. This tests caller identity,
        // not concurrent creation or universal ordering across threads.
        let worker = match case {
            7 => Some(thread::Builder::new()),
            10 | 11 => Some(thread::Builder::new().name(RECORDER_WORKER.into())),
            12 => Some(thread::Builder::new().name(RECORDER_OWNER.into())),
            _ => None,
        };
        let row = if let Some(builder) = worker {
            thread::scope(|scope| builder.spawn_scoped(scope, run).unwrap().join().unwrap())
        } else {
            run()
        };
        rows.push(row);
    }
    let files = recorder_snapshot(root);
    assert_eq!(files.len(), 4);
    assert_eq!(recorder_bytes(files.get("sample.json")), 1);
    assert_eq!(recorder_bytes(files.get("prior.json")), 3);
    for key in ["foreign.json", "alias.json"] {
        assert_eq!(recorder_bytes(files.get(key)), 2);
    }

    // Real observe, but without any recording destination or inherited plan
    // environment. Requiring a message also rejects a zero-test child success.
    let isolated = tempfile::tempdir().unwrap();
    let output = Command::new(env::current_exe().unwrap())
        .args(ARGS)
        .current_dir(isolated.path())
        .env_clear()
        .env(RECORDER_CHILD, "1")
        .output()
        .unwrap();
    assert!(output.status.success(), "disabled recorder probe failed");
    let stdout = String::from_utf8(output.stdout).unwrap();
    let mut replies = stdout.lines().filter_map(|line| line.strip_prefix(PREFIX));
    let disabled: Vec<u64> =
        serde_json::from_str(replies.next().expect("missing disabled probe")).unwrap();
    assert!(replies.next().is_none());
    assert_eq!(disabled, [15, 4, 4, 0, 0, 0, 0, 0, 0, 0, 1, 1]);
    assert!(recorder_snapshot(isolated.path()).is_empty());
    rows.push(disabled);
    assert_eq!(rows.len(), 16);
    assert!(rows.iter().all(|row| row.len() == 12));
    observe("recorderFidelity.json", &rows);
}
