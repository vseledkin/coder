//! Exercise a Lean-generated journey across independent Coder processes.

// Rust guideline compliant 2026-08-12

use super::{Fixture, body, design::observe, reply, text};
use serde_json::{Value, json};
use std::{
    fs,
    time::{Duration, Instant},
};

fn response(event: u64, launch: usize, attempt: usize) -> Value {
    match event {
        1 => text("ok"),
        2 => json!({"status":"completed", "output":[]}),
        3 | 6 => {
            let status = if event == 3 {
                "completed"
            } else {
                "incomplete"
            };
            json!({"status":status,
                "incomplete_details":(event == 6).then(|| json!({"reason":"max_output_tokens"})),
                "output":[{"type":"function_call","name":"bash","status":status,
                    "call_id":format!("tool-{launch}-{attempt}"),
                    "arguments":json!({"command":"printf x >> witness"}).to_string()}]})
        }
        4 | 5 => json!({"type":"error","error":{
            "code":if event == 4 {"server_overloaded"} else {"quota_exceeded"},
            "retry_after_ms":0}}),
        _ => panic!("unknown Lean event {event}"),
    }
}

fn prompts(items: &Value) -> Vec<u64> {
    let mut ids = vec![0];
    for item in items.as_array().unwrap() {
        if item["role"] == "user" {
            let text = item["content"][0]["text"].as_str().unwrap();
            ids.push(text.strip_prefix("probe-").unwrap().parse().unwrap());
        }
    }
    ids[0] = ids.len() as u64 - 1;
    ids
}

fn launch(f: &Fixture, i: usize, input: &[u64]) -> Vec<u64> {
    let [busy, allow, limit, script @ ..] = input else {
        panic!("bad launch {input:?}")
    };
    let root = f.home.path().join("task");
    let meta = root.join(".state/meta.json");
    let transcript = root.join("transcript.json");
    let snapshot = || [fs::read(&meta).ok(), fs::read(&transcript).ok()];
    let before = snapshot();
    let lock = fs::File::create(root.join(".state/session.lock")).unwrap();
    if *busy == 1 {
        lock.lock().unwrap();
    }
    let mut cmd = f.cmd(&[
        "--max-turns",
        &limit.to_string(),
        "run-session",
        "task",
        "--json",
        "--message",
        &format!("probe-{i}"),
    ]);
    if *allow == 1 {
        cmd.arg("--allow-bash");
    }
    let mut child = cmd.spawn().unwrap();
    let mut wire = Vec::new();
    let mut attempts = 0;
    let start = Instant::now();
    while child.try_wait().unwrap().is_none() {
        if start.elapsed() > Duration::from_secs(12) {
            let _ = child.kill();
            panic!("launch {i} stalled: {:?}", child.wait_with_output());
        }
        if let Some(mut req) = f.server.recv_timeout(Duration::from_millis(10)).unwrap() {
            let data = body(&mut req);
            assert_eq!(req.url(), "/responses");
            let tools = data["tools"]
                .as_array()
                .is_some_and(|a| a.iter().any(|t| t["name"] == "bash"));
            wire.push(u64::from(tools));
            wire.extend(prompts(&data["input"]));
            let Some(&event) = script.get(attempts) else {
                reply(req, 400, json!({}));
                let _ = child.kill();
                let _ = child.wait();
                panic!("launch {i} exceeded the provider script");
            };
            reply(req, 200, response(event, i, attempts));
            attempts += 1;
        }
    }
    let out = child.wait_with_output().unwrap();
    let events: Vec<Value> = String::from_utf8_lossy(&out.stdout)
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    assert_eq!(
        events.iter().filter(|e| e["type"] == "result").count(),
        1,
        "{out:?}"
    );
    let result = events.last().unwrap();
    assert_eq!(result["type"], "result");
    let status = |value: &Value, success| match value.as_str().unwrap() {
        s if s == success => 1,
        "error" => 2,
        "stopped_max_turns" => 3,
        other => panic!("launch {i}: unexpected status {other}"),
    };
    let mut row = vec![
        i as u64,
        out.status.code().unwrap() as u64,
        status(&result["status"], "replied"),
    ];
    if *busy == 1 {
        assert!(String::from_utf8_lossy(&out.stderr).contains("already in use"));
        assert_eq!(before, snapshot(), "locked task changed on launch {i}");
    }
    let saved = meta
        .try_exists()
        .unwrap()
        .then(|| f.read("task/.state/meta.json"));
    row.push(saved.as_ref().map_or(0, |s| status(&s["status"], "idle")));
    row.push(attempts as u64);
    row.push(events.iter().filter(|e| e["type"] == "retry").count() as u64);
    for key in ["model_calls", "tool_calls", "bash_calls"] {
        row.push(saved.as_ref().map_or(0, |s| s[key].as_u64().unwrap()));
    }
    let witness = root.join("work/witness");
    let bytes = if witness.try_exists().unwrap() {
        fs::read(witness).unwrap()
    } else {
        vec![]
    };
    assert!(bytes.iter().all(|&b| b == b'x'));
    row.push(bytes.len() as u64);
    if transcript.try_exists().unwrap() {
        row.extend(prompts(&f.read("task/transcript.json")["items"]));
    } else {
        row.push(0);
    }
    row.extend(wire);
    row
}

#[test]
fn standalone_journey() {
    let f = Fixture::new();
    let root = f.home.path().join("task");
    fs::create_dir_all(root.join(".state")).unwrap();
    fs::create_dir(root.join("work")).unwrap();
    fs::write(
        root.join("config.json"),
        json!({"model":"custom","api_base":f.base,
        "workdir":"work","status_line":false,"stream":false,"stream_max_retries":1,
        "request_max_retries":0,"retry_budget_s":0})
        .to_string(),
    )
    .unwrap();
    let scenarios: Vec<[Vec<u64>; 2]> =
        serde_json::from_str(include_str!("../product-scenarios.json")).unwrap();
    assert!(!scenarios.is_empty());
    let mut rows = Vec::new();
    for (i, [input, expected]) in scenarios.into_iter().enumerate() {
        let row = launch(&f, i, &input);
        assert_eq!(row, expected, "launch {i} with {input:?}");
        rows.push(row);
    }
    observe("productRuns.json", &rows);
}
