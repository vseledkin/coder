//! Check standalone graph selection, terminal task statuses and tool denial.

// Rust guideline compliant 2026-08-12

use super::{Fixture, bash, body, receipts, reply};
use serde_json::{Value, json};
use std::fs;

const PROGRAM: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl");
const TASK: &[&str] = &["run-session", "batch", "--json"];
const SELECT: &[&str] = &["--program", PROGRAM];

fn setup(extra: Value) -> Fixture {
    let f = Fixture::new();
    let dir = f.home.path().join("batch");
    fs::create_dir(&dir).unwrap();
    let mut settings = json!({"model":"unpriced-local", "api_base":f.base, "auth":"none",
        "stream":false, "workdir":".", "request_max_retries":0, "mid_turn_steering":false});
    settings
        .as_object_mut()
        .unwrap()
        .extend(extra.as_object().unwrap().clone());
    fs::write(dir.join("config.json"), settings.to_string()).unwrap();
    fs::write(dir.join("task.md"), "review").unwrap();
    f
}

#[test]
fn selection() {
    let mut rows = Vec::new();
    let selected = [TASK, SELECT].concat();
    let cases = [
        ([TASK, &["--program", "changed.sgl"]].concat(), json!({})),
        ([TASK, SELECT, &["--allow-bash"]].concat(), json!({})),
        ([&["--allow-bash"][..], &selected].concat(), json!({})),
        (
            [&["--session-program", PROGRAM][..], &selected].concat(),
            json!({}),
        ),
        ([SELECT, &selected].concat(), json!({})),
        (
            [&["--context-policy", "rolling"][..], &selected].concat(),
            json!({}),
        ),
        (
            [&["--max-turns", "65537"][..], &selected].concat(),
            json!({}),
        ),
        (selected.clone(), json!({"provider":"anthropic"})),
        (selected.clone(), json!({"context_policy":"rolling"})),
        (selected, json!({"max_turns":" 0 "})),
    ];
    for (i, (args, settings)) in cases.into_iter().enumerate() {
        let f = setup(settings);
        let home = f.home.path();
        fs::write(
            home.join("changed.sgl"),
            format!("{}\n", fs::read_to_string(PROGRAM).unwrap()),
        )
        .unwrap();
        let out = f.cmd(&args).output().unwrap();
        let exit = out.status.code().unwrap();
        assert_eq!(exit, if i < 7 { 2 } else { 1 }, "case {i}: {out:?}");
        let dir = home.join("batch");
        let sent = f.server.try_recv().unwrap().is_some();
        let saved = dir.join("transcript.json").exists();
        let diagnostic = dir.join(".state/last_error.txt").exists();
        assert!(!sent && !saved && !dir.join("log/result.md").exists());
        assert!(!dir.join("log/harness.log").exists());
        assert_eq!(diagnostic, i >= 7);
        if diagnostic {
            let reason = fs::read_to_string(dir.join(".state/last_error.txt")).unwrap();
            assert!(
                reason
                    .contains(["Responses provider", "require Full", "positive max_turns"][i - 7]),
                "{reason}"
            );
        }
        rows.push(vec![
            i as u64,
            exit as u64,
            diagnostic.into(),
            saved.into(),
            sent.into(),
        ]);
    }
    receipts::observe("sigilTaskAdmission.json", &rows);
}

fn stop(graph: bool, unsolicited: bool) -> (Value, Vec<u64>) {
    // Neither a fixture marker nor a task-supplied setting grants Bash.
    let f = setup(json!({"allow_bash":true, "agent":true,"max_turns":" 1 "}));
    let dir = f.home.path().join("batch");
    fs::write(dir.join(".sigil-loopback-v1"), "").unwrap();
    let mut cmd = f.cmd(&["--timeout-s", "4"]);
    cmd.args(TASK);
    if graph {
        cmd.args(SELECT);
    }
    let child = cmd.spawn().unwrap();
    let mut req = f.request("/responses");
    let mut sent = body(&mut req);
    assert_eq!(sent["tools"], json!([]));
    sent["prompt_cache_key"] = json!("SESSION");
    let mut answer = if unsolicited {
        bash("touch forbidden")
    } else {
        json!({"status":"completed","output":[]})
    };
    answer["usage"] =
        json!({"input_tokens":40,"output_tokens":2,"input_tokens_details":{"cached_tokens":0}});
    reply(req, 200, answer);
    let out = child.wait_with_output().unwrap();
    assert!(f.server.try_recv().unwrap().is_none());
    let invalid = graph && unsolicited;
    let exit = out.status.code().unwrap();
    assert_eq!(exit, i32::from(invalid), "{out:?}");
    let stdout = String::from_utf8(out.stdout).unwrap();
    let result: Value = serde_json::from_str(stdout.lines().last().unwrap()).unwrap();
    let (status, summary) = if invalid {
        ("error", "Unexpected tool call")
    } else {
        ("stopped_max_turns", "max_turns=1 reached")
    };
    assert_eq!(result["status"], status);
    assert_eq!(result["summary"], summary);
    assert_eq!(
        fs::read_to_string(dir.join("log/result.md")).unwrap(),
        format!("# {status}\n\n{summary}\n")
    );
    let meta = f.read("batch/.state/meta.json");
    assert_eq!(meta["status"], status);
    assert_eq!(meta["bash_calls"], 0);
    let log = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
    let events: Vec<Value> = log
        .lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect();
    let kind = |name: &str| {
        events
            .iter()
            .filter(|e| e["type"] == name)
            .collect::<Vec<_>>()
    };
    let markers = kind("sigil_graph");
    assert_eq!(markers.len(), usize::from(graph));
    if graph {
        assert_eq!(
            markers[0]["exit"],
            if invalid { "InvalidReply" } else { "TurnLimit" }
        );
    }
    let usage = kind("usage");
    assert_eq!(usage.len(), 1);
    assert_eq!(usage[0]["cache_measured"], true);
    assert_eq!(usage[0]["cached_tokens"], 0);
    assert_eq!(usage[0]["cache_write_tokens"], 0);
    assert_eq!(usage[0]["cost_known"], false);
    let starts = kind("tool_start").len();
    assert_eq!(starts, usize::from(unsolicited && !graph));
    assert_eq!(starts, kind("tool_end").len());
    for event in kind("tool_end") {
        assert!(event["exit_code"].is_null());
    }
    let wrote = dir.join("forbidden").exists() || f.home.path().join("forbidden").exists();
    assert!(!wrote);
    let row = vec![
        unsolicited.into(),
        markers.len() as u64,
        exit as u64,
        (result["status"] == "stopped_max_turns").into(),
        starts as u64,
        wrote.into(),
        usage.len() as u64,
    ];
    (sent, row)
}

#[test]
fn stops() {
    let mut rows = Vec::new();
    for unsolicited in [false, true] {
        let (native, control) = stop(false, unsolicited);
        let (selected, row) = stop(true, unsolicited);
        assert_eq!(selected, native);
        rows.extend([control, row]);
    }
    receipts::observe("sigilTaskStops.json", &rows);
}

#[test]
fn protocol() {
    let mut rows = Vec::new();
    let pin = ["--program-provider", "openai-chat"];
    let selected = [TASK, SELECT, &pin].concat();
    for (index, (args, settings)) in [
        ([TASK, &pin].concat(), json!({"provider":"openai-chat"})),
        ([TASK, SELECT, &["--program-provider", "copilot"]].concat(), json!({})),
        ([&selected[..], &["--allow-bash"]].concat(),json!({"provider":"openai-chat"})),
        (selected.clone(),json!({})),
        (selected.clone(),json!({"provider":"anthropic"})),
        ([TASK, SELECT, &["--program-provider", "anthropic"]].concat(), json!({"provider":"openai-chat"})),
        (selected.clone(),json!({"provider":"openai-chat", "auth":"google"})),
        (selected.clone(),json!({"provider":"openai-chat","model":"gemini-local","gateway":{"api_base":"http://127.0.0.1:1"}})),
        (selected,json!({"provider":"openai-chat","context_policy":"rolling"})),
    ].into_iter().enumerate() {
        let f = setup(settings);
        let dir = f.home.path().join("batch");
        let output = f.cmd(&args).output().unwrap();
        let exit = output.status.code().unwrap();
        assert_eq!(exit,if index<3 {2} else {1},"{index}: {output:?}");
        let diagnostic = dir.join(".state/last_error.txt");
        if index>=3 {
            let message = fs::read_to_string(&diagnostic).unwrap();
            assert!(message.contains(if index==8 {"require Full"} else {"matching --program-provider"}),"{message}");
        }
        let saved = dir.join("transcript.json").exists();
        let sent = f.server.try_recv().unwrap().is_some();
        assert!(!saved && !sent && !dir.join("log/harness.log").exists());
        rows.push(vec![index as u64,exit as u64,diagnostic.exists().into(),saved.into(),sent.into()]);
    }
    receipts::observe("sigilProtocol.json", &rows);
}
