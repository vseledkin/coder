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
        json!({"kind":"edit","turn":2,"when":"between turns","removed":["d"],"added":["e"],"after":["e"]}),
        json!({"kind":"edit","turn":2,"when":"before the call","removed":["e"],"added":["f"],"after":["f"]}),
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
        "saved · 6 requests (3 failed) · 4 context edits · trace 1.0 MB"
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
    assert!(lines[10].starts_with("edit (between turns):"));
    assert!(lines[11].starts_with("edit (before the call):"));
}

#[test]
fn verification_reports_every_bad_request_without_exporting_it() {
    let f = Fixture::new();
    let dir = trace(&f);
    // SHA-256 of the wire bytes `{"input": []}`.
    let sha = "d46412d3cfe21632ea442879b4017d07d4358bade6c9fccec77528e15ae8bbc8";
    let request = |n, hash: &str| json!({"kind":"request","n":n,"turn":1,"items":0,"keep":0,"add":[],"frame":"template","key":"input","sha":hash});
    let damaged = json!({"kind":"request","n":6,"turn":2,"items":1,"keep":0,"add":["bad"],
        "frame":"template","key":"input","sha":"wrong","cache_points":[0]});
    fs::write(
        dir.join("requests.jsonl"),
        records(&[
            request(2, "wrong"),
            request(4, sha),
            request(5, "wrong"),
            damaged,
        ]),
    )
    .unwrap();
    fs::write(
        dir.join("blobs.jsonl"),
        records(&[
            json!({"h":"template","v":{"input":"<items>"}}),
            json!({"h":"bad","v":"invalid block"}),
        ]),
    )
    .unwrap();
    let outcome = f.cmd(&["trace", "saved", "--verify"]).output().unwrap();
    assert_eq!(outcome.status.code(), Some(1));
    let summary = String::from_utf8(outcome.stdout).unwrap();
    assert!(
        summary.contains("1 of 4 requests rebuild exactly as sent"),
        "{summary}"
    );
    assert!(summary.contains("Failed requests: 2, 5, 6"), "{summary}");
    let valid = success(
        f.cmd(&["trace", "saved", "--request", "4"])
            .spawn()
            .unwrap(),
    );
    assert_eq!(
        serde_json::from_str::<Value>(&valid).unwrap(),
        json!({"input":[]})
    );
    for n in ["1", "2", "5", "6"] {
        let invalid = f
            .cmd(&["trace", "saved", "--request", n, "-o", "output"])
            .output()
            .unwrap();
        assert!(!invalid.status.success());
        assert!(!f.home.path().join("output").exists());
    }
}

fn events(dir: &std::path::Path) -> Vec<Value> {
    fs::read_to_string(dir.join("requests.jsonl"))
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect()
}

#[test]
fn claude_cache_points_replay_without_changing_item_hashes() {
    let f = Fixture::new();
    let child = f.task(&[
        "--allow-bash",
        "--provider",
        "anthropic",
        "--model",
        "claude-opus-5-5",
        "--max-turns",
        "2",
    ]);
    let mut req = f.request("/v1/messages");
    let start = super::body(&mut req);
    assert!(
        start["messages"][0]["content"][0]
            .get("cache_control")
            .is_none()
    );
    super::reply(
        req,
        200,
        json!({"stop_reason":"tool_use","content":[
            {"type":"tool_use","id":"one","name":"bash","input":{"command":"printf done"}}
        ]}),
    );
    let mut req = f.request("/v1/messages");
    let sent = super::body(&mut req);
    assert_eq!(
        sent["messages"][0]["content"][0]["cache_control"],
        json!({"type":"ephemeral"})
    );
    super::reply(
        req,
        200,
        json!({"stop_reason":"end_turn","content":[{"type":"text","text":"done"}]}),
    );
    success(child);
    let root = fs::read_dir(f.home.path().join("trace"))
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    let log = events(&root);
    assert_eq!(log[2]["keep"], 1);
    assert_eq!(log[2]["cache_points"], json!([0]));
    assert_eq!(
        log[2]["add"].as_array().unwrap().len(),
        sent["messages"].as_array().unwrap().len() - 1
    );
    for (n, expected) in [("1", start), ("2", sent)] {
        let out = success(f.cmd(&["trace", "--request", n]).spawn().unwrap());
        assert_eq!(serde_json::from_str::<Value>(&out).unwrap(), expected);
    }
}

fn task(f: &Fixture, items: &[Value], compact: bool) -> PathBuf {
    let root = f.home.path().join("batch");
    fs::create_dir_all(root.join(".state")).unwrap();
    fs::write(
        root.join("config.json"),
        json!({"api_base":f.base,"model":"custom","workdir":".",
        "compaction":{"enabled":compact,"threshold_tokens":1000,"keep_recent_tokens":1}})
        .to_string(),
    )
    .unwrap();
    fs::write(
        root.join(".state/meta.json"),
        r#"{"turn":1,"model_calls":1}"#,
    )
    .unwrap();
    fs::write(
        root.join("transcript.json"),
        json!({"items":items}).to_string(),
    )
    .unwrap();
    f.home.path().join(".batch.trace")
}

#[test]
fn mid_turn_edits_count_repeated_items_and_precede_the_next_request() {
    let f = Fixture::new();
    let a = json!({"role":"user","content":"first"});
    let b = json!({"role":"user","content":"second"});
    let root = task(&f, &[a.clone(), a.clone(), b.clone()], false);
    let child = f
        .cmd(&["--allow-bash", "run-session", "batch"])
        .spawn()
        .unwrap();
    let req = f.request("/responses");
    fs::write(
        f.home.path().join("batch/transcript.json"),
        json!({"items":[a,b,b]}).to_string(),
    )
    .unwrap();
    super::reply(
        req,
        200,
        json!({"status":"completed","output":[
            {"type":"function_call","call_id":"one","name":"bash","arguments":r#"{"command":"printf done"}"#}
        ]}),
    );
    super::reply(f.request("/responses"), 200, super::text("ok"));
    success(child);
    let log = events(&root);
    let edit = log.iter().find(|row| row["kind"] == "edit").unwrap();
    assert_eq!(edit["when"], "mid-turn");
    assert_eq!(edit["turn"], log[0]["turn"]);
    assert_eq!(edit["removed"], json!([log[0]["add"][0]]));
    assert_eq!(edit["added"], json!([log[0]["add"][2]]));
    assert_eq!(
        edit["after"],
        json!([log[0]["add"][0], log[0]["add"][2], log[0]["add"][2]])
    );
    let ids = ["removed", "added", "after"].map(|field| {
        edit[field]
            .as_array()
            .unwrap()
            .iter()
            .map(|id| if id == &log[0]["add"][0] { 1 } else { 2 })
            .collect::<Vec<_>>()
    });
    super::design::observe("traceEdits.json", &ids);
    let out = success(f.cmd(&["trace", "--task", "batch"]).spawn().unwrap());
    assert!(
        out.lines()
            .nth(3)
            .unwrap()
            .contains("edit (mid-turn): 1 items removed, 1 written"),
        "{out}"
    );
}

#[test]
fn compaction_edit_is_listed_between_summary_and_continuation() {
    let f = Fixture::new();
    let root = task(
        &f,
        &[
            json!({"role":"user","content":"old request"}),
            json!({"role":"assistant","content":"x".repeat(8200)}),
            json!({"role":"user","content":"latest request"}),
        ],
        true,
    );
    let child = f
        .cmd(&["--allow-bash", "run-session", "batch"])
        .spawn()
        .unwrap();
    super::reply(f.request("/responses"), 200, super::text("checkpoint"));
    super::reply(f.request("/responses"), 200, super::text("ok"));
    success(child);
    let log = events(&root);
    let edit = log.iter().find(|row| row["kind"] == "edit").unwrap();
    assert_eq!(edit["when"], "compaction");
    assert_eq!(edit["turn"], log[0]["turn"]);
    assert_eq!(edit["after"], log[3]["add"]);
    assert_eq!(edit["removed"].as_array().unwrap().len(), 2);
    assert_eq!(edit["added"].as_array().unwrap().len(), 1);
    let out = success(f.cmd(&["trace", "--task", "batch"]).spawn().unwrap());
    assert!(
        out.lines().nth(3).unwrap().contains("edit (compaction)"),
        "{out}"
    );
    assert!(
        success(
            f.cmd(&["trace", "--task", "batch", "--verify"])
                .spawn()
                .unwrap()
        )
        .contains("2 of 2")
    );
}

#[test]
fn local_listing_and_trace_select_the_actual_working_folder() {
    let f = Fixture::new();
    let root = f.home.path().canonicalize().unwrap();
    for (id, cwd, time) in [("here", root.clone(), 1), ("away", root.join("linked"), 2)] {
        let dir = root.join("sessions").join(id);
        fs::create_dir_all(&dir).unwrap();
        for (name, data) in [
            (
                "session.json",
                json!({"id":id,"cwd":cwd,"project":root,"interactive":false}),
            ),
            ("config.json", json!({"model":"sample"})),
            ("messages.json", json!([{"time":time}])),
        ] {
            fs::write(dir.join(name), data.to_string()).unwrap();
        }
        let trace = root.join("trace").join(id);
        fs::create_dir_all(&trace).unwrap();
        fs::write(
            trace.join("requests.jsonl"),
            json!({"kind":"request","n":1,"turn":1,"items":0,"keep":0,"add":[]}).to_string(),
        )
        .unwrap();
    }
    let run = |args: &[&str]| success(f.cmd(args).spawn().unwrap());
    assert!(run(&["trace"]).starts_with("here ·"));
    let listing = run(&["sessions"]);
    assert!(listing.starts_with("here ") && !listing.contains("away "));
    assert!(run(&["sessions", "--all"]).starts_with("away "));
    fs::remove_file(root.join("sessions/here/config.json")).unwrap();
    fs::write(root.join("sessions/away/config.json"), "not JSON").unwrap();
    assert!(run(&["trace"]).starts_with("here ·"));
    assert!(run(&["trace", "aw"]).starts_with("away ·"));
}

#[test]
fn trace_accepts_python_ties_and_previous_coder_rounding() {
    use sha2::{Digest, Sha256};
    let f = Fixture::new();
    let dir = trace(&f);
    // Both strings parse to the same binary double, exactly 100000000000000.125.
    let request = |n, number| {
        let raw = format!(r#"{{"value": {number}, "input": []}}"#);
        let sha: String = Sha256::digest(raw.as_bytes())
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect();
        json!({"kind":"request","n":n,"items":0,"keep":0,"add":[],"key":"input","frame":"f","sha":sha})
    };
    fs::write(
        dir.join("blobs.jsonl"),
        r#"{"h":"f","v":{"value":100000000000000.12,"input":"<items>"}}"#,
    )
    .unwrap();
    fs::write(
        dir.join("requests.jsonl"),
        records(&[
            request(1, "100000000000000.12"),
            request(2, "100000000000000.13"),
            request(3, "100000000000000.14"),
        ]),
    )
    .unwrap();
    let output = f.cmd(&["trace", "saved", "--verify"]).output().unwrap();
    assert_eq!(output.status.code(), Some(1));
    let summary = String::from_utf8(output.stdout).unwrap();
    assert!(
        summary.contains("2 of 3") && summary.contains("Failed requests: 3"),
        "{summary}"
    );
}
