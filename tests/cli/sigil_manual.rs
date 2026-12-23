//! A local /compact command may retry an uncertain summary, not bypass admission.

// Rust guideline compliant 2026-08-12

use super::{Fixture, body, header, receipts, reply, runtime::session, text};
use serde_json::{Value, json};
use std::{
    fs,
    io::Write,
    process::Stdio,
    time::{Duration, Instant},
};

const PROGRAM: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl");

#[derive(Debug, PartialEq)]
struct Capture {
    requests: Vec<Value>,
    history: Value,
    archives: Vec<Value>,
    events: Vec<Value>,
}

fn run(graph: bool, capped: bool) -> (Capture, Vec<usize>) {
    let f = Fixture::new();
    let settings = json!({"api_base":f.base,"auth":"none","model":"unpriced-local","stream":false,
        "session_titles":"off","mid_turn_steering":false,"unbounded_connection_retries":false,
        "request_max_retries":0,"stream_max_retries":0,"context_window":20000,
        "compaction":{"enabled":true,"threshold_tokens":1000,"keep_recent_tokens":1,"reserve_tokens":0}});
    fs::write(f.home.path().join("config.json"), settings.to_string()).unwrap();
    let mut requests = vec![];
    let mut key = None;
    let mut ambiguous = Value::Null;
    let mut original = Value::Null;
    let mut summaries = 0;
    for (step, line) in ["/compact\nbegin", "next", "/compact"]
        .into_iter()
        .enumerate()
    {
        let mut cmd = f.cmd(&["--plain", "--timeout-s", "5"]);
        cmd.args(if graph {
            ["--session-program", PROGRAM]
        } else {
            ["--context-policy", "full"]
        });
        if step != 0 {
            cmd.arg("-c");
        }
        if step == 2 && capped {
            cmd.args(["--max-cost-usd", "1"]);
        }
        let mut child = cmd.stdin(Stdio::piped()).spawn().unwrap();
        writeln!(child.stdin.take().unwrap(), "{line}\n/quit").unwrap();
        let start = Instant::now();
        while child.try_wait().unwrap().is_none() {
            if start.elapsed() > Duration::from_secs(12) {
                let _ = child.kill();
                let _ = child.wait();
                panic!("stalled /compact at step {step}");
            }
            let Some(mut req) = f.server.recv_timeout(Duration::from_millis(10)).unwrap() else {
                continue;
            };
            assert_eq!(req.url(), "/responses");
            assert!(header(&req, "Authorization").is_none());
            let mut data = body(&mut req);
            assert_eq!(data["tools"], json!([]));
            let id = data["prompt_cache_key"].as_str().unwrap().to_owned();
            assert_eq!(*key.get_or_insert_with(|| id.clone()), id);
            data["prompt_cache_key"] = json!("SESSION");
            let summary = data["instructions"]
                .as_str()
                .unwrap()
                .starts_with("You are a context summarization assistant");
            let mut response = match (step, summary) {
                (0, false) => text(&"x".repeat(8200)),
                (1, true) => json!({"error":{"message":"gateway timeout"}}),
                (1, false) => {
                    let mut response = text("discarded");
                    response["refusal"] = json!({"category":"fixture"});
                    response
                }
                (2, true) if !capped => {
                    assert_eq!(requests[1], data);
                    text("checkpoint")
                }
                _ => panic!("unexpected physical request at step {step}"),
            };
            summaries += usize::from(summary);
            requests.push(data);
            if step == 1 && summary {
                reply(req, 504, response);
            } else {
                response["usage"] = json!({"input_tokens":40,"input_tokens_details":{"cached_tokens":if summary {0} else {8}},"output_tokens":2});
                reply(req, 200, response);
            }
        }
        let out = child.wait_with_output().unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        if step == 0 {
            assert!(String::from_utf8_lossy(&out.stdout).contains("No older messages"));
            assert_eq!(requests.len(), 1);
        }
        if step == 1 {
            assert_eq!(requests.len(), 3);
            let dir = session(&f);
            let meta: Value =
                serde_json::from_slice(&fs::read(dir.join(".state/meta.json")).unwrap()).unwrap();
            ambiguous = meta["uncertain_summaries"].clone();
            assert_eq!(ambiguous.as_object().unwrap().len(), 1);
            original =
                serde_json::from_slice(&fs::read(dir.join("transcript.json")).unwrap()).unwrap();
        }
    }
    assert!(f.server.try_recv().unwrap().is_none());
    let dir = session(&f);
    let read =
        |path: &str| serde_json::from_slice::<Value>(&fs::read(dir.join(path)).unwrap()).unwrap();
    let meta = read(".state/meta.json");
    assert_eq!(meta["session_id"], key.unwrap());
    assert_eq!(meta["uncertain_summaries"], ambiguous);
    assert_eq!(meta["cost_known"], false);
    let history = read("transcript.json");
    let archives = fs::read_dir(dir.join("log/outputs"))
        .unwrap()
        .map(|e| serde_json::from_slice::<Value>(&fs::read(e.unwrap().path()).unwrap()).unwrap())
        .collect::<Vec<_>>();
    if capped {
        assert_eq!(history, original);
        assert!(archives.is_empty());
    } else {
        assert_eq!(archives, [original]);
        assert!(history.to_string().contains("checkpoint"));
    }
    let log = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
    let journal = log
        .lines()
        .map(|s| serde_json::from_str::<Value>(s).unwrap())
        .collect::<Vec<_>>();
    let kind = |k: &str| {
        journal
            .iter()
            .filter(|e| e["type"] == k)
            .collect::<Vec<_>>()
    };
    assert_eq!(kind("user").len(), 2);
    assert_eq!(kind("result").len(), 2);
    let failures = kind("compaction_failed");
    assert_eq!(failures.len(), 1 + usize::from(capped));
    if capped {
        assert_eq!(
            failures[1]["error"],
            "Cannot enforce a cost limit without pricing and usage"
        );
    }
    let graphs = kind("sigil_graph");
    assert_eq!(graphs.len(), if graph { 4 } else { 0 });
    let manual = graphs
        .iter()
        .filter(|e| e["entry"] == "CompactContext")
        .collect::<Vec<_>>();
    assert_eq!(
        manual.len(),
        if graph { 2 } else { 0 },
        "manual entry missing"
    );
    if graph {
        assert_eq!(manual[0]["status"], "unchanged");
        assert_eq!(
            manual[1]["status"],
            if capped { "error" } else { "compacted" }
        );
    }
    let usage = kind("usage");
    assert_eq!(
        usage
            .iter()
            .filter(|e| e["usage_complete"] == false)
            .count(),
        1
    );
    let mut ids = std::collections::HashSet::new();
    for event in &usage {
        assert!(ids.insert(event["billing_id"].as_str().unwrap()));
        assert_eq!(event["cost_known"], false);
        if event["usage_complete"] == true {
            assert_eq!(event["cache_measured"], true);
            assert_eq!(
                event["cached_tokens"],
                if event["purpose"] == "compaction" {
                    0
                } else {
                    8
                }
            );
            assert_eq!(event["cache_write_tokens"], 0);
            assert_eq!(event["input_tokens"], 40);
            assert_eq!(event["output_tokens"], 2);
        } else {
            assert_eq!(event["purpose"], "compaction");
            assert_eq!(event["cache_measured"], false);
            assert!(
                ambiguous
                    .as_object()
                    .unwrap()
                    .values()
                    .any(|id| *id == event["billing_id"])
            );
        }
    }
    let events = journal
        .iter()
        .filter(|e| e["type"] != "sigil_graph")
        .map(|e| {
            json!([
                e["type"],
                e["reason"],
                e["status"],
                e["purpose"],
                e["usage_complete"],
                e["cached_tokens"]
            ])
        })
        .collect();
    let row = vec![
        manual.len(),
        manual.iter().filter(|e| e["status"] == "unchanged").count(),
        summaries,
        usage.len(),
        archives.len(),
        kind("compaction_failed").len(),
        kind("user").len(),
    ];
    (
        Capture {
            requests,
            history,
            archives,
            events,
        },
        row,
    )
}

#[test]
fn explicit_retry() {
    let mut rows = vec![];
    for capped in [false, true] {
        let (native, control) = run(false, capped);
        let (graph, row) = run(true, capped);
        assert_eq!(native, graph);
        assert_eq!(control[2..], row[2..]);
        rows.push(row);
    }
    receipts::observe("sigilManualSession.json", &rows);
}
