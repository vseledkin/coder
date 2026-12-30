//! Compare standalone task publication and restarts with and without Sigil.

// Rust guideline compliant 2026-08-12

use super::{Fixture, body, design::observe, header, reply, success, text};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{collections::HashSet, fs, time::Duration};
use wait_timeout::ChildExt;

const PROGRAM: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl");
const MODEL: &str = "unpriced-local";
const PROMPTS: [&str; 3] = ["Start review", "Explain findings", "Confirm decision"];
const ANSWERS: [&str; 3] = ["Review ready", "Findings noted", "Decision final"];

fn events(lines: &str) -> Vec<Value> {
    lines
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect()
}

fn kind<'a>(log: &'a [Value], name: &str) -> Vec<&'a Value> {
    log.iter().filter(|e| e["type"] == name).collect()
}

fn history(items: &Value, len: usize) {
    let items = items.as_array().unwrap();
    assert_eq!(items.len(), len);
    for (i, item) in items.iter().enumerate() {
        let (role, part, message) = if i % 2 == 0 {
            ("user", "input_text", PROMPTS[i / 2])
        } else {
            ("assistant", "output_text", ANSWERS[i / 2])
        };
        assert_eq!(item["type"], "message");
        assert_eq!(item["role"], role);
        assert_eq!(item["content"], json!([{"type":part,"text":message}]));
    }
}

fn trace(f: &Fixture, n: usize, sent: &Value) {
    let summary = success(
        f.cmd(&["trace", "--task", "batch", "--verify"])
            .spawn()
            .unwrap(),
    );
    let count = format!("{n} of {n} requests");
    assert!(summary.starts_with(&count), "{summary}");
    let rebuilt = success(
        f.cmd(&["trace", "--task", "batch", "--request", &n.to_string()])
            .spawn()
            .unwrap(),
    );
    assert_eq!(&serde_json::from_str::<Value>(&rebuilt).unwrap(), sent);
}

fn usage(log: &[Value], meta: &Value, result: &Value, calls: usize) -> (u64, u64) {
    let postings = kind(log, "usage");
    assert_eq!(postings.len(), calls);
    let mut ids = HashSet::new();
    let mut cached = 0;
    for (i, event) in postings.iter().enumerate() {
        let id = event["billing_id"].as_str().unwrap();
        assert!(!id.is_empty() && ids.insert(id));
        assert_eq!(event["turn"], i + 1);
        assert_eq!(event["model"], MODEL);
        assert_eq!(event["auth"], "none");
        assert_eq!(event["usage_complete"], true);
        assert_eq!(event["input_tokens"], 40);
        assert_eq!(event["output_tokens"], 2);
        assert_eq!(event["cache_measured"], true);
        assert_eq!(event["cached_tokens"], if i == 0 { 8 } else { 0 });
        assert_eq!(event["cache_write_tokens"], 0);
        assert_eq!(event["cost_known"], false);
        assert_eq!(event.get("cost_usd"), Some(&Value::Null));
        cached += event["cached_tokens"].as_u64().unwrap();
    }
    assert_eq!(
        meta["last_billing_id"],
        postings.last().unwrap()["billing_id"]
    );
    assert!(meta["billing_receipt"].is_null());
    for totals in [meta, &result["usage"]] {
        assert_eq!(totals["turn"], calls);
        assert_eq!(totals["model_calls"], calls);
        assert_eq!(totals["input_tokens"], 40 * calls);
        assert_eq!(totals["output_tokens"], 2 * calls);
        assert_eq!(totals["cached_tokens"], cached);
        assert_eq!(totals["cache_write_tokens"], 0);
        assert_eq!(totals["usage_complete"], true);
        assert_eq!(totals["cost_known"], false);
    }
    (postings.len() as u64, cached)
}

fn submit(f: &Fixture, i: usize, selected: bool) -> (Value, Vec<Value>) {
    let mut cmd = f.cmd(&["run-session", "batch"]);
    if selected {
        cmd.args(["--program", PROGRAM]);
    }
    if i > 0 {
        cmd.args(["--message", PROMPTS[i]]);
    }
    let mut child = cmd.arg("--json").spawn().unwrap();
    let mut req = f.request("/responses");
    assert!(header(&req, "Authorization").is_none());
    let sent = body(&mut req);
    let mut response = text(ANSWERS[i]);
    response["usage"] = json!({"input_tokens":40, "output_tokens":2,
        "input_tokens_details":{"cached_tokens":if i == 0 {8} else {0}}});
    reply(req, 200, response);
    if child
        .wait_timeout(Duration::from_secs(7))
        .unwrap()
        .is_none()
    {
        let _ = child.kill();
        let _ = child.wait();
        panic!("task phase {i} did not finish after one response");
    }
    let output = events(&success(child));
    assert!(f.server.try_recv().unwrap().is_none());
    (sent, output)
}

fn run(graph: bool) -> (Vec<Value>, Vec<Vec<u64>>) {
    let f = Fixture::new();
    let dir = f.home.path().join("batch");
    fs::create_dir(&dir).unwrap();
    let config = json!({
        "provider":"openai-responses", "api_base":f.base, "auth":"none", "model":MODEL,
        "stream":false, "workdir":".", "max_turns":64, "context_policy":"full",
        "mid_turn_steering":false, "request_max_retries":0, "stream_max_retries":0,
        "unbounded_connection_retries":false
    });
    fs::write(dir.join("config.json"), config.to_string()).unwrap();
    fs::write(dir.join("prompt.md"), "Answer briefly").unwrap();
    fs::write(dir.join("task.md"), PROMPTS[0]).unwrap();
    let revision: String = Sha256::digest(include_bytes!("../../benchmarks/sigil/coder.sgl"))
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect();
    let mut requests = Vec::new();
    let mut rows = Vec::new();
    let mut prior = Vec::new();
    let mut key = None;
    for (i, answer) in ANSWERS.into_iter().enumerate() {
        // The final restart omits --program even in the selected series.
        let selected = graph && i < 2;
        let (mut sent, output) = submit(&f, i, selected);
        assert_eq!(sent["model"], MODEL);
        assert_eq!(sent["stream"], false);
        let tools = sent["tools"].as_array().unwrap().len();
        assert_eq!(tools, 0);
        history(&sent["input"], 2 * i + 1);
        let input = sent["input"].to_string();
        let copies = PROMPTS.map(|p| input.matches(p).count() as u64);
        assert_eq!(copies, [1, u64::from(i > 0), u64::from(i > 1)]);
        trace(&f, i + 1, &sent);
        let harness = fs::read_to_string(dir.join("log/harness.log")).unwrap();
        assert_eq!(harness.matches("started at turn 0").count(), 1);
        assert_eq!(harness.matches("resumed at turn").count(), i);
        assert_eq!(harness.matches("finished done after 1 turns").count(), 1);
        assert_eq!(harness.matches("finished replied").count(), i);
        let meta = f.read("batch/.state/meta.json");
        let id = sent["prompt_cache_key"].as_str().unwrap();
        assert!(!id.is_empty());
        assert_eq!(meta["session_id"], id);
        assert_eq!(key.get_or_insert_with(|| id.to_owned()).as_str(), id);
        sent["prompt_cache_key"] = json!("SESSION");
        requests.push(sent);
        history(
            &f.read("batch/transcript.json")["items"],
            2 * requests.len(),
        );

        let log = events(&fs::read_to_string(dir.join("log/journal.jsonl")).unwrap());
        assert!(log.starts_with(&prior));
        let current = &log[prior.len()..];
        let sessions = kind(current, "session");
        assert_eq!(sessions.len(), 1);
        assert_eq!(sessions[0]["resumed"], i > 0);
        for name in ["usage", "sigil_graph", "result"] {
            assert_eq!(kind(&output, name), kind(current, name));
        }
        assert_eq!(kind(current, "model_call").len(), 1);
        assert_eq!(kind(current, "sigil_graph").len(), usize::from(selected));
        let markers = kind(&log, "sigil_graph");
        for marker in &markers {
            assert_eq!(marker["exit"], "success");
            assert_eq!(marker["revision"], revision);
        }
        assert!(kind(&log, "tool_start").is_empty());
        assert!(kind(&log, "tool_end").is_empty());
        assert_eq!(meta["tool_calls"], 0);
        assert_eq!(meta["bash_calls"], 0);
        assert_eq!(kind(&output, "result").len(), 1);
        let result = output.last().unwrap();
        assert_eq!(result["type"], "result");
        assert_eq!(result["status"], if i == 0 { "done" } else { "replied" });
        assert_eq!(result["summary"], answer);
        assert_eq!(meta["status"], if i == 0 { "done" } else { "idle" });
        if i == 0 {
            assert_eq!(meta["finish_summary"], ANSWERS[0]);
        } else {
            assert!(meta["finish_summary"].is_null());
        }
        let published = fs::read_to_string(dir.join("log/result.md")).unwrap();
        let initial = published == format!("# done\n\n{}\n", ANSWERS[0]);
        assert!(initial, "phase {i} lost the initial task result");
        let (postings, cached) = usage(&log, &meta, result, requests.len());
        rows.push(vec![
            i as u64,
            requests.len() as u64,
            copies[0],
            copies[1],
            copies[2],
            tools as u64,
            markers.len() as u64,
            postings,
            cached,
            (result["status"] == "replied").into(),
            (meta["status"] == "idle").into(),
            initial.into(),
        ]);
        prior = log;
    }
    (requests, rows)
}

#[test]
fn lifecycle() {
    let (native, _) = run(false);
    let (selected, rows) = run(true);
    assert_eq!(selected, native);
    observe("sigilTask.json", &rows);
}
