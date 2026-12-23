//! Compare native and Sigil Bash cancellation across a tool-free terminal restart.

// Rust guideline compliant 2026-08-12

use super::{
    Fixture, bash, body, header, receipts, reply, runtime::session, terminal::Terminal, text,
};
use nix::{errno::Errno, sys::signal::kill, unistd::Pid};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{fs, path::Path};

const PROGRAM: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl");
const MODEL: &str = "unpriced-local";
const FIRST: &str = "Start the check";
const DRAFT: &str = "Unsent follow-up";
const SECOND: &str = "Report the status";
const ANSWER: &str = "Check cancelled";
const HOLD: &str = "echo $$ >> marker; echo running-$(printf tool); exec /bin/sleep 20";
const NOTE: &str = "[harness] the user interrupted your previous turn.";

fn read(dir: &Path, name: &str) -> Value {
    serde_json::from_slice(&fs::read(dir.join(name)).unwrap()).unwrap()
}

fn respond(f: &Fixture, mut response: Value, cached: usize) -> Value {
    let mut req = f.request("/responses");
    assert_eq!(req.method(), &tiny_http::Method::Post);
    assert!(header(&req, "Authorization").is_none());
    let id = uuid::Uuid::parse_str(header(&req, "session_id").unwrap()).unwrap();
    let data = body(&mut req);
    assert_eq!(data["prompt_cache_key"], id.simple().to_string());
    assert_eq!(data["model"], MODEL);
    assert_eq!(data["stream"], false);
    response["usage"] = json!({"input_tokens":40,"output_tokens":2,
        "input_tokens_details":{"cached_tokens":cached}});
    reply(req, 200, response);
    data
}

fn cancel(t: &mut Terminal, f: &Fixture) -> (usize, Value) {
    // Only the running shell can produce this cue, not the command preview.
    t.wait("running-tool");
    let marker = fs::read_to_string(f.home.path().join("marker")).unwrap();
    let pid = Pid::from_raw(marker.trim().parse().unwrap());
    let stamp = read(&session(f), ".state/pending.json")["stamp"]["id"].take();
    assert!(stamp.as_str().is_some_and(|id| !id.is_empty()));
    t.send(&format!("{DRAFT}\r"));
    t.wait("take back");
    t.wait(DRAFT);
    kill(pid, None).unwrap();
    t.send("\x1b");
    t.wait_for("back in the input", "take back");
    t.wait("Interrupted");
    t.wait(&format!("› {DRAFT}"));
    assert_eq!(kill(pid, None), Err(Errno::ESRCH));
    let restored = t
        .visible()
        .lines()
        .filter(|line| {
            line.strip_prefix("› ")
                .is_some_and(|s| s.trim_end() == DRAFT)
        })
        .count();
    assert_eq!(restored, 1);
    t.send("\x15");
    t.wait_for("Ask anything", DRAFT);
    (restored, stamp)
}

fn journal(dir: &Path) -> Vec<Value> {
    let log = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
    assert!(!log.contains(DRAFT));
    log.lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect()
}

fn totals(meta: &Value, calls: usize) {
    assert_eq!(meta["model_calls"], calls);
    assert_eq!(meta["input_tokens"], 40 * calls);
    assert_eq!(meta["output_tokens"], 2 * calls);
    assert_eq!(meta["cached_tokens"], 8);
    assert_eq!(meta["cache_write_tokens"], 0);
    assert_eq!(meta["usage_complete"], true);
    assert_eq!(meta["cost_known"], false);
}

fn check_saved(dir: &Path, request: &Value, items: &[Value], calls: usize) -> Value {
    let meta = read(dir, ".state/meta.json");
    assert_eq!(read(dir, "session.json")["agent"], calls == 1);
    assert_eq!(meta["status"], "idle");
    assert!(meta["finish_summary"].is_null());
    assert_eq!(meta["session_id"], request["prompt_cache_key"]);
    assert_eq!(meta["tool_calls"], 1);
    assert_eq!(meta["bash_calls"], 0);
    assert!(meta["billing_receipt"].is_null());
    assert!(!dir.join(".state/pending.json").try_exists().unwrap());
    totals(&meta, calls);
    assert_eq!(read(dir, "transcript.json")["items"], json!(items));
    let messages = read(dir, "messages.json");
    let prompts: Vec<_> = messages
        .as_array()
        .unwrap()
        .iter()
        .map(|m| m["text"].as_str().unwrap())
        .collect();
    assert_eq!(prompts, [FIRST, SECOND][..calls]);
    meta
}

fn check_journal(log: &[Value], meta: &Value, graph: bool, resumed: bool) {
    let events = |kind: &str| log.iter().filter(|e| e["type"] == kind).collect::<Vec<_>>();
    let single = |kind: &str| {
        let matches = events(kind);
        assert_eq!(matches.len(), 1, "expected one {kind}");
        matches[0]
    };
    let calls = 1 + usize::from(resumed);
    assert_eq!(single("session")["resumed"], resumed);
    assert_eq!(single("user")["text"], if resumed { SECOND } else { FIRST });
    assert_eq!(single("model_call")["turn"], calls);
    let result = single("result");
    assert_eq!(result["session"], single("session")["id"]);
    totals(&result["usage"], calls);
    if resumed {
        for kind in ["interrupt", "tool_start", "tool_end"] {
            assert!(events(kind).is_empty());
        }
        assert_eq!(result["status"], "done");
        assert_eq!(result["summary"], ANSWER);
        assert_eq!(single("assistant")["text"], ANSWER);
    } else {
        assert_eq!(events("interrupt").len(), 1);
        assert_eq!(result["status"], "interrupted");
        let start = single("tool_start");
        let end = single("tool_end");
        for event in [start, end] {
            assert_eq!(event["name"], "bash");
            assert_eq!(event["call_id"], "edit");
        }
        assert_eq!(start["args"], bash(HOLD)["output"][0]["arguments"]);
        assert_eq!(end["result"], "bash: Interrupted");
        assert!(end["exit_code"].is_null());
    }
    let usage = single("usage");
    assert!(
        usage["billing_id"]
            .as_str()
            .is_some_and(|id| !id.is_empty())
    );
    assert_eq!(usage["billing_id"], meta["last_billing_id"]);
    assert_eq!(usage["model"], MODEL);
    assert_eq!(usage["turn"], calls);
    assert_eq!(usage["input_tokens"], 40);
    assert_eq!(usage["output_tokens"], 2);
    assert_eq!(usage["usage_complete"], true);
    assert_eq!(usage["cache_measured"], true);
    assert_eq!(usage["cached_tokens"], if resumed { 0 } else { 8 });
    assert_eq!(usage["cache_write_tokens"], 0);
    assert_eq!(usage["cost_known"], false);
    assert!(usage["cost_usd"].is_null());
    if graph {
        let marker = single("sigil_graph");
        assert_eq!(
            marker["exit"],
            if resumed {
                "success"
            } else {
                "LoopbackFailure"
            }
        );
        assert!(marker.get("entry").is_none());
        let revision: String = Sha256::digest(fs::read(PROGRAM).unwrap())
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect();
        assert_eq!(marker["revision"], revision);
    } else {
        assert!(events("sigil_graph").is_empty());
    }
}

fn normalize(requests: &mut [Value], dir: &Path, root: &Path) {
    // Compare entire provider requests after checking each run's local identities.
    let path = dir.join("transcript.json");
    let path = path.to_str().unwrap();
    for (i, data) in requests.iter_mut().enumerate() {
        data["prompt_cache_key"] = json!("SESSION");
        let instructions = data["instructions"].as_str().unwrap();
        assert_eq!(instructions.contains(path), i == 0);
        data["instructions"] = json!(instructions.replace(path, "TRANSCRIPT"));
        let value = &mut data["input"][0]["content"][0]["text"];
        let (prefix, rest) = value.as_str().unwrap().split_once("\ndate: ").unwrap();
        let (date, suffix) = rest.split_once('\n').unwrap();
        assert!(!date.is_empty());
        let prefix = prefix.replace(root.to_str().unwrap(), "ROOT");
        *value = json!(format!("{prefix}\ndate: DATE\n{suffix}"));
    }
}

fn run(graph: bool) -> ([Value; 2], [usize; 11]) {
    let f = Fixture::new();
    let root = f.home.path().canonicalize().unwrap();
    let config = json!({"provider":"openai-responses","api_base":f.base,"auth":"none",
        "model":MODEL,"stream":false,"session_titles":"off","status_line":false,
        "project_instructions":false,"mid_turn_steering":false,"progress_updates":false,
        "projects":{(root.to_str().unwrap()):"trusted"},
        "shell_environment_policy":{"inherit":"none","set":{"PATH":"/usr/bin:/bin"}},
        "request_max_retries":0,"stream_max_retries":0,"unbounded_connection_retries":false});
    fs::write(root.join("config.json"), config.to_string()).unwrap();
    let args = if graph {
        ["--terminal-program", PROGRAM, "--allow-bash"]
    } else {
        ["--context-policy", "full", "--allow-bash"]
    };
    let mut t = Terminal::sized(&f, &args, 32, 120);
    t.wait("Ask anything");
    t.send(&format!("{FIRST}\r"));
    let first = respond(&f, bash(HOLD), 8);
    let tools = first["tools"].as_array().unwrap();
    assert_eq!(tools.len(), 1);
    assert_eq!(tools[0]["type"], "function");
    assert_eq!(tools[0]["name"], "bash");
    let (restored, stamp) = cancel(&mut t, &f);
    t.finish();
    assert!(f.server.try_recv().unwrap().is_none());
    let dir = session(&f).canonicalize().unwrap();
    let marker = root.join("marker");
    let written = fs::read_to_string(&marker).unwrap();
    assert_eq!(written.lines().count(), 1);
    let prompt = first["input"][0]["content"][0]["text"].as_str().unwrap();
    assert!(prompt.starts_with(&format!(
        "<context>\n<environment>\ncwd: {}\n",
        root.display()
    )));
    assert!(prompt.ends_with(&format!("</context>\n\n{FIRST}")));
    let message = |role: &str, text: &str| {
        json!({"type":"message","role":role,
        "content":[{"type":"input_text","text":text}]})
    };
    let mut items = vec![message("user", prompt)];
    assert_eq!(first["input"], json!(items));
    items.push(bash(HOLD)["output"][0].take());
    items
        .push(json!({"type":"function_call_output","call_id":"edit","output":"bash: Interrupted"}));
    items.push(message("developer", NOTE));
    let prior = check_saved(&dir, &first, &items, 1);
    assert_eq!(prior["last_billing_id"], stamp);
    let before = journal(&dir);
    check_journal(&before, &prior, graph, false);
    if graph {
        assert!(!root.join("bash-grants").try_exists().unwrap());
    }

    let resume: &[&str] = if graph {
        &["--session-program", PROGRAM, "-c"]
    } else {
        &["--context-policy", "full", "-c", "--no-bash"]
    };
    let mut t = Terminal::sized(&f, resume, 32, 120);
    t.wait("Ask anything");
    t.wait("Interrupted");
    assert!(!t.visible().contains(DRAFT));
    assert!(f.server.try_recv().unwrap().is_none());
    t.send(&format!("{SECOND}\r"));
    let second = respond(&f, text(ANSWER), 0);
    assert_eq!(second["prompt_cache_key"], first["prompt_cache_key"]);
    assert_eq!(second["tools"], json!([]));
    items.push(message("user", SECOND));
    assert_eq!(second["input"], json!(items));
    t.wait(ANSWER);
    t.wait_for("shortcuts", "esc to interrupt");
    t.finish();
    assert!(f.server.try_recv().unwrap().is_none());
    assert_eq!(fs::read_to_string(marker).unwrap(), written);
    assert_eq!(fs::read_dir(root.join("sessions")).unwrap().count(), 1);
    if graph {
        assert!(!root.join("bash-grants").try_exists().unwrap());
    }
    items.push(json!({"type":"message","role":"assistant","id":null,
        "content":[{"type":"output_text","text":ANSWER}]}));
    let meta = check_saved(&dir, &second, &items, 2);
    let log = journal(&dir);
    assert!(log.starts_with(&before));
    check_journal(&log[before.len()..], &meta, graph, true);
    assert_ne!(meta["last_billing_id"], stamp);
    let count = |kind: &str| log.iter().filter(|event| event["type"] == kind).count();
    let cached: usize = log
        .iter()
        .filter(|event| event["type"] == "usage")
        .map(|event| usize::try_from(event["cached_tokens"].as_u64().unwrap()).unwrap())
        .sum();
    let row = [
        tools.len(),
        restored,
        count("tool_start"),
        count("tool_end"),
        written.lines().count(),
        log.iter()
            .filter(|e| e["type"] == "result" && e["status"] == "interrupted")
            .count(),
        second["tools"].as_array().unwrap().len(),
        second["input"].to_string().matches(DRAFT).count(),
        count("usage"),
        cached,
        count("sigil_graph"),
    ];

    let mut requests = [first, second];
    normalize(&mut requests, &dir, &root);
    (requests, row)
}

#[test]
fn interrupt() {
    let (native, control) = run(false);
    let (graph, row) = run(true);
    assert_eq!(graph, native);
    assert_eq!(row[..10], control[..10]);
    receipts::observe("sigilTtyCancel.json", &[row]);
}
