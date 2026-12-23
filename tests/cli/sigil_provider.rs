//! Compare ordinary Full and Sigil print sessions across provider failures and retries.

// Rust guideline compliant 2026-08-12

use super::{Fixture, body, header, receipts, reply, runtime::session, text};
use serde_json::{Value, json};
use std::{
    collections::HashSet,
    fs,
    time::{Duration, Instant},
};
use tiny_http::{Header, Request, Response};

const PROGRAM: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl");
const MODEL: &str = "unpriced-local";
const PARTIAL: &str = "visible fragment";
const ANSWER: &str = "completed answer";
const PRIVATE: &str = "private refusal detail";
const DISCARDED: &str = "discarded provider text";

#[derive(Clone, Copy, Debug, PartialEq)]
enum Case {
    Refusal,
    Malformed,
    Cutoff,
    Permanent(u16),
    Recover(u16),
    Unadvised,
    Advised(u64, Option<f64>),
    Limited(u64, Option<f64>),
}

// Only a scripted HTTP 200 supplies a receipt. In particular, the persistent
// failures never turn into a successful reply when an attempt limit is reached.
fn respond(req: Request, case: Case, attempt: usize, replies: usize) -> bool {
    let mut data = match (case, attempt) {
        (Case::Refusal, 0) => {
            let mut data = text(DISCARDED);
            data["refusal"] = json!({"type":"refusal","category":"fixture","message":PRIVATE});
            data
        }
        (Case::Malformed, 0) => json!({
            "status":"completed", "output":[{"type":"message","role":"assistant"}]
        }),
        (Case::Cutoff, 0) => {
            let mut data = text(PARTIAL);
            data["status"] = json!("incomplete");
            data["incomplete_details"] = json!({"reason":"max_output_tokens"});
            data
        }
        (Case::Cutoff | Case::Recover(_), 1) => text(ANSWER),
        (Case::Permanent(code), _) => {
            reply(req, code, json!({"error":{"message":"rejected"}}));
            return false;
        }
        (Case::Unadvised, _) => {
            reply(req, 503, json!({"error":{"message":"busy"}}));
            return false;
        }
        (Case::Advised(..) | Case::Limited(..), _) | (Case::Recover(_), 0) => {
            let code = match case {
                Case::Recover(code) => code,
                Case::Limited(..) => 429,
                _ => 503,
            };
            req.respond(
                Response::from_string(r#"{"error":{"message":"busy"}}"#)
                    .with_status_code(code)
                    .with_header(Header::from_bytes("Content-Type", "application/json").unwrap())
                    .with_header(Header::from_bytes("Retry-After", "0.01").unwrap()),
            )
            .unwrap();
            return false;
        }
        _ => panic!("unexpected send for {case:?}"),
    };
    data["usage"] = json!({
        "input_tokens":40, "input_tokens_details":{"cached_tokens":if replies == 0 {8} else {0}},
        "output_tokens":2
    });
    reply(req, 200, data);
    true
}

fn events(data: &str) -> Vec<Value> {
    data.lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect()
}

fn kind<'a>(events: &'a [Value], name: &str) -> Vec<&'a Value> {
    events.iter().filter(|e| e["type"] == name).collect()
}

fn check_usage(journal: &[Value], meta: &Value, result: &Value, replies: usize) -> (usize, u64) {
    let usage = kind(journal, "usage");
    assert_eq!(usage.len(), replies);
    let mut ids = HashSet::new();
    let mut cached = 0;
    for (i, event) in usage.iter().enumerate() {
        let id = event["billing_id"].as_str().unwrap();
        assert!(!id.is_empty() && ids.insert(id));
        assert_eq!(event["turn"], i + 1);
        assert_eq!(event["model"], MODEL);
        assert_eq!(event["usage_complete"], true);
        assert_eq!(event["input_tokens"], 40);
        assert_eq!(event["output_tokens"], 2);
        assert_eq!(event["cache_measured"], true);
        assert_eq!(event["cached_tokens"], if i == 0 { 8 } else { 0 });
        assert_eq!(event["cache_write_tokens"], 0);
        assert_eq!(event["cost_known"], false);
        assert!(event["cost_usd"].is_null());
        cached += event["cached_tokens"].as_u64().unwrap();
    }
    let last = usage.last().map(|e| e["billing_id"].as_str().unwrap());
    assert_eq!(meta["last_billing_id"].as_str(), last);
    assert!(meta["billing_receipt"].is_null());
    for totals in [meta, &result["usage"]] {
        assert_eq!(totals["turn"], replies);
        assert_eq!(totals["model_calls"], replies);
        assert_eq!(totals["input_tokens"], 40 * replies);
        assert_eq!(totals["output_tokens"], 2 * replies);
        assert_eq!(totals["cached_tokens"], cached);
        assert_eq!(totals["cache_write_tokens"], 0);
        assert_eq!(totals["usage_complete"], true);
        assert_eq!(totals["cost_known"], replies == 0);
    }
    (usage.len(), cached)
}

fn check_retries(case: Case, output: &[Value], layers: &str) -> (u64, u64) {
    let mut requests = 0;
    let mut streams = 0;
    let mut observed = String::new();
    for event in kind(output, "retry") {
        assert!(event.get("billing_id").is_none() && event.get("usage").is_none());
        let code = match case {
            Case::Recover(code) => code,
            Case::Limited(..) => 429,
            _ => 503,
        };
        assert_eq!(event["status"], code);
        if case != Case::Unadvised {
            assert_eq!(event["wait_s"], 0.01);
        }
        match event["layer"].as_str() {
            Some("request") => {
                observed.push('r');
                requests += 1;
                assert_eq!(event["attempt"], 1);
            }
            Some("stream") => {
                observed.push('s');
                streams += 1;
                assert_eq!(event["attempt"], streams);
            }
            _ => panic!("unexpected retry layer for {case:?}"),
        }
    }
    assert_eq!(observed, layers, "{case:?}");
    (requests, streams)
}

fn check_visible(case: Case, journal: &[Value], output: &[Value], transcript: &Value) {
    let refusals = kind(journal, "refusal");
    assert_eq!(refusals.len(), usize::from(case == Case::Refusal));
    if case == Case::Refusal {
        assert_eq!(refusals[0]["discarded_blocks"], 1);
        assert_eq!(refusals[0]["category"], "fixture");
    }
    let visible = match case {
        Case::Cutoff => vec![PARTIAL, ANSWER],
        Case::Recover(_) => vec![ANSWER],
        _ => vec![],
    };
    let assistants = kind(journal, "assistant");
    let items = transcript["items"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|item| item["role"] == "assistant")
        .collect::<Vec<_>>();
    assert_eq!(assistants.len(), visible.len());
    assert_eq!(items.len(), visible.len());
    for (i, text) in visible.iter().enumerate() {
        assert_eq!(assistants[i]["text"], *text);
        assert_eq!(items[i]["content"][0]["text"], *text);
    }
    let deltas: String = kind(output, "text")
        .iter()
        .map(|e| e["delta"].as_str().unwrap())
        .collect();
    assert_eq!(deltas, visible.concat());
}

fn run(case: Case, graph: bool, layers: &str) -> (Vec<Value>, [u64; 8]) {
    let f = Fixture::new();
    let (streams, budget) = match case {
        Case::Advised(streams, budget) | Case::Limited(streams, budget) => (streams, budget),
        _ => (5, None),
    };
    let settings = json!({
        "api_base":f.base, "provider":"openai-responses", "model":MODEL, "auth":"none",
        "stream":false, "mid_turn_steering":false, "unbounded_connection_retries":false,
        "request_max_retries":1, "stream_max_retries":streams, "retry_budget_s":budget
    });
    fs::write(f.home.path().join("config.json"), settings.to_string()).unwrap();
    let args = if graph {
        ["--session-program", PROGRAM]
    } else {
        ["--context-policy", "full"]
    };
    // Do not block the provider loop on a full JSON pipe during repeated retries.
    let stdout = f.home.path().join("stdout.jsonl");
    let mut child = f
        .cmd(&args)
        .args(["-p", "provider test", "--json", "--max-turns", "3"])
        .args(["--timeout-s", "5"])
        .stdout(fs::File::create(&stdout).unwrap())
        .spawn()
        .unwrap();
    let mut bodies = Vec::new();
    let mut replies = 0;
    let start = Instant::now();
    while child.try_wait().unwrap().is_none() {
        if start.elapsed() > Duration::from_secs(12) || bodies.len() > 12 {
            let _ = child.kill();
            let _ = child.wait();
            panic!("unbounded provider run: {case:?}, graph={graph}");
        }
        let Some(mut req) = f.server.recv_timeout(Duration::from_millis(10)).unwrap() else {
            continue;
        };
        assert_eq!(req.url(), "/responses");
        assert!(header(&req, "Authorization").is_none());
        let data = body(&mut req);
        let key = uuid::Uuid::parse_str(header(&req, "session_id").unwrap()).unwrap();
        assert_eq!(data["prompt_cache_key"], key.simple().to_string());
        replies += usize::from(respond(req, case, bodies.len(), replies));
        bodies.push(data);
    }
    let out = child.wait_with_output().unwrap();
    assert!(f.server.try_recv().unwrap().is_none());
    let dir = session(&f);
    let read = |path: &str| fs::read_to_string(dir.join(path)).unwrap();
    let log = read("log/journal.jsonl");
    let saved = read("transcript.json");
    let state = read(".state/meta.json");
    let stdout = fs::read_to_string(stdout).unwrap();
    let stderr = String::from_utf8(out.stderr).unwrap();
    let report = read("log/result.md");
    for data in [&log, &saved, &state, &stdout, &stderr, &report] {
        assert!(!data.contains(PRIVATE) && !data.contains(DISCARDED));
    }
    let journal = events(&log);
    let output = events(&stdout);
    let meta: Value = serde_json::from_str(&state).unwrap();
    let transcript: Value = serde_json::from_str(&saved).unwrap();
    for data in &mut bodies {
        assert_eq!(data["model"], MODEL);
        assert_eq!(data["stream"], false);
        assert_eq!(data["tools"], json!([]));
        assert!(data["input"].to_string().contains("provider test"));
        assert_eq!(data["prompt_cache_key"], meta["session_id"]);
        data["prompt_cache_key"] = json!("SESSION");
    }
    let turns = if case == Case::Cutoff { 2 } else { 1 };
    assert_eq!(kind(&journal, "model_call").len(), turns);
    assert_eq!(bodies.len(), turns + layers.len(), "{case:?}");
    if case == Case::Cutoff {
        let input = bodies[1]["input"].to_string();
        assert_eq!(input.matches(PARTIAL).count(), 1);
        assert!(input.contains("max_output_tokens"));
    } else {
        assert!(bodies.iter().all(|data| data == &bodies[0]));
    }

    let (requests, streams) = check_retries(case, &output, layers);
    for name in ["usage", "assistant", "refusal", "sigil_graph", "result"] {
        assert_eq!(kind(&output, name), kind(&journal, name));
    }
    let results = kind(&journal, "result");
    assert_eq!(results.len(), 1);
    let result = results[0];
    let sessions = kind(&journal, "session");
    assert_eq!(sessions.len(), 1);
    assert_eq!(result["session"], sessions[0]["id"]);
    assert_eq!(result["status"], meta["status"]);
    assert_eq!(result["summary"], meta["finish_summary"]);
    let status = match result["status"].as_str().unwrap() {
        "done" => 0,
        "error" => 1,
        "stopped_refusal" => 2,
        other => panic!("unexpected status {other} for {case:?}"),
    };
    assert_eq!(out.status.code(), Some(i32::from(status == 1)));
    let graphs = kind(&journal, "sigil_graph");
    assert_eq!(graphs.len(), usize::from(graph));
    let successes = graphs.iter().filter(|e| e["exit"] == "success").count();
    let (expected, exit, summary) = match case {
        Case::Refusal => (2, "Refused", "Model declined the task"),
        Case::Malformed => (1, "InvalidReply", "Missing message content"),
        Case::Cutoff | Case::Recover(_) => (0, "success", ANSWER),
        Case::Permanent(400) => (1, "InvalidInput", "HTTP 400"),
        Case::Limited(..) => (
            1,
            "LoopbackFailure",
            "127.0.0.1 is rate limiting requests (HTTP 429): busy.",
        ),
        Case::Permanent(429) => (1, "LoopbackFailure", "HTTP 429"),
        Case::Permanent(_) => (1, "LoopbackFailure", "HTTP 401"),
        Case::Unadvised | Case::Advised(..) => (1, "LoopbackFailure", "HTTP 503"),
    };
    assert_eq!(status, expected, "{case:?}");
    let message = result["summary"].as_str().unwrap();
    if matches!(
        case,
        Case::Permanent(_) | Case::Unadvised | Case::Advised(..)
    ) {
        assert!(message.contains(summary), "{case:?}");
    } else if matches!(case, Case::Limited(..)) && !layers.is_empty() {
        let waited = layers.len() as f64 * 0.01;
        assert_eq!(
            message,
            format!("{summary} Gave up after retrying for {waited:.1}s.")
        );
    } else {
        assert_eq!(message, summary, "{case:?}");
    }
    if graph {
        assert_eq!(graphs[0]["exit"], exit);
    }
    check_visible(case, &journal, &output, &transcript);
    let (postings, cached) = check_usage(&journal, &meta, result, replies);
    let row = [
        status,
        bodies.len() as u64,
        requests,
        streams,
        postings as u64,
        graphs.len() as u64,
        successes as u64,
        cached,
    ];
    (bodies, row)
}

#[test]
fn responses() {
    let mut rows = Vec::new();
    // Ordered Retry.next layers: r = request, s = stream (starts a new batch).
    // Retry.fits admits two 10 ms waits at 20 ms, none at 5 ms.
    for (case, layers) in [
        (Case::Refusal, ""),
        (Case::Malformed, ""),
        (Case::Cutoff, ""),
        (Case::Permanent(400), ""),
        (Case::Permanent(401), ""),
        (Case::Recover(429), "s"),
        (Case::Recover(503), "r"),
        (Case::Unadvised, "r"),
        (Case::Advised(0, None), "r"),
        (Case::Advised(1, None), "rsr"),
        (Case::Advised(5, Some(0.02)), "rs"),
        (Case::Advised(5, Some(0.005)), ""),
        (Case::Advised(5, None), "rsrsrsrsrsr"),
        (Case::Limited(0, None), ""),
        (Case::Limited(2, None), "ss"),
        (Case::Limited(5, Some(0.02)), "ss"),
        (Case::Permanent(429), ""),
    ] {
        let (native, control) = run(case, false, layers);
        let (graph, row) = run(case, true, layers);
        assert_eq!(native, graph, "{case:?}");
        assert_eq!(control[..5], row[..5], "{case:?}");
        assert_eq!(control[7], row[7], "{case:?}");
        rows.push(row);
    }
    receipts::observe("sigilProvider.json", &rows);
}
