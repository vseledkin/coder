//! Check call trace summaries and verification against independently written records.

// Rust guideline compliant 2026-08-12

use super::{Fixture, success};
use serde_json::{Value, json};
use std::{fs, path::PathBuf};

fn trace(f: &Fixture) -> PathBuf {
    let dir = f.home.path().join("sessions/saved");
    fs::create_dir_all(&dir).unwrap();
    fs::write(
        dir.join("session.json"),
        json!({"id":"saved","cwd":f.home.path()}).to_string(),
    )
    .unwrap();
    fs::write(dir.join("config.json"), r#"{"model":"custom"}"#).unwrap();
    let trace = f.home.path().join("trace/saved");
    fs::create_dir_all(&trace).unwrap();
    trace
}

fn records(events: &[Value]) -> String {
    events
        .iter()
        .map(Value::to_string)
        .collect::<Vec<_>>()
        .join("\n")
}

#[test]
fn trace_lists_turns_outcomes_and_edits_in_order() {
    let f = Fixture::new();
    let dir = trace(&f);
    fs::write(dir.join("requests.jsonl"), records(&[
        json!({"kind":"request","n":1,"turn":1,"items":2,"keep":0,"add":["a","b"]}),
        json!({"kind":"response","n":1,"ok":true,"usage":{"prompt_tokens":1234,"completion_tokens":25}}),
        json!({"kind":"edit","turn":1,"when":"mid-turn","removed":["b"],"added":["c"],"after":["a","c"]}),
        json!({"kind":"request","n":2,"turn":2,"items":2,"keep":1,"add":["c"]}),
        json!({"kind":"response","n":2,"ok":false,"status":429,"error":"private details"}),
        json!({"kind":"request","n":3,"turn":2,"items":2,"keep":2,"add":[]}),
        json!({"kind":"response","n":3,"ok":false,"error_type":"TimeoutError","error":"private details"}),
        json!({"kind":"request","n":4,"turn":2,"items":2,"keep":2,"add":[]}),
        json!({"kind":"response","n":4,"ok":false,"error_type":"\u{1b}[31mprivate"}),
        json!({"kind":"request","n":5,"turn":2,"items":2,"keep":2,"add":[]}),
        json!({"kind":"response","n":5,"ok":true,"usage":{"input_tokens":0}}),
        json!({"kind":"request","n":6,"turn":2,"items":2,"keep":2,"add":[]}),
        json!({"kind":"edit","turn":2,"when":"compaction","removed":["a","c"],"added":["d"],"after":["d"]}),
    ])).unwrap();
    fs::File::create(dir.join("blobs.jsonl"))
        .unwrap()
        .set_len(1_000_000)
        .unwrap();

    let out = success(f.cmd(&["trace", "saved"]).spawn().unwrap());
    assert!(!out.contains("private") && !out.contains('\u{1b}'));
    let lines = out
        .lines()
        .map(|line| line.split_whitespace().collect::<Vec<_>>().join(" "))
        .collect::<Vec<_>>();
    assert_eq!(
        lines[0],
        "saved · 6 requests (3 failed) · 2 context edits · trace 1.0 MB"
    );
    assert_eq!(lines[1], "# turn items new outcome");
    assert_eq!(lines[2], "1 1 2 2 ok · 1,234 in, 25 out");
    assert_eq!(
        lines[3],
        "edit (mid-turn): 1 items removed, 1 written, 2 in the transcript after it"
    );
    assert_eq!(lines[4], "2 2 2 1 failed: 429");
    assert_eq!(lines[5], "3 2 2 0 failed: TimeoutError");
    assert_eq!(lines[6], "4 2 2 0 failed: no answer");
    assert_eq!(lines[7], "5 2 2 0 ok · 0 in, unknown out");
    assert_eq!(lines[8], "6 2 2 0 no outcome (cut short)");
    assert_eq!(
        lines[9],
        "edit (compaction): 2 items removed, 1 written, 1 in the transcript after it"
    );
}

#[test]
fn verification_reports_every_bad_request_without_exporting_it() {
    let f = Fixture::new();
    let dir = trace(&f);
    // SHA-256 of the wire bytes `{"input": []}`.
    let sha = "d46412d3cfe21632ea442879b4017d07d4358bade6c9fccec77528e15ae8bbc8";
    let request = |n, hash: &str| json!({"kind":"request","n":n,"turn":1,"items":0,"keep":0,"add":[],"frame":"template","key":"input","sha":hash});
    fs::write(
        dir.join("requests.jsonl"),
        records(&[request(2, "wrong"), request(4, sha), request(5, "wrong")]),
    )
    .unwrap();
    fs::write(
        dir.join("blobs.jsonl"),
        r#"{"h":"template","v":{"input":"<items>"}}"#,
    )
    .unwrap();
    let outcome = f.cmd(&["trace", "saved", "--verify"]).output().unwrap();
    assert_eq!(outcome.status.code(), Some(1));
    let summary = String::from_utf8(outcome.stdout).unwrap();
    assert!(
        summary.contains("1 of 3 requests rebuild exactly as sent"),
        "{summary}"
    );
    assert!(summary.contains("Failed requests: 2, 5"), "{summary}");
    let valid = success(
        f.cmd(&["trace", "saved", "--request", "4"])
            .spawn()
            .unwrap(),
    );
    assert_eq!(
        serde_json::from_str::<Value>(&valid).unwrap(),
        json!({"input":[]})
    );
    for n in ["1", "2", "5"] {
        let invalid = f
            .cmd(&["trace", "saved", "--request", n, "-o", "output"])
            .output()
            .unwrap();
        assert!(!invalid.status.success());
        assert!(!f.home.path().join("output").exists());
    }
}
