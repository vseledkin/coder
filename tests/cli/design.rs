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
