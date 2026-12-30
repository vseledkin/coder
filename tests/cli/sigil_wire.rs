//! Compare native and reviewed standalone histories on Chat and Messages wires.

// Rust guideline compliant 2026-08-12

use super::{Fixture, body, design::observe, header, reply, success};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{collections::HashSet, fs, time::Duration};
use wait_timeout::ChildExt;

const PROGRAM: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl");
const MODEL: &str = "unpriced-local";
const TASK: &str = "Start review";
const ANSWER: &str = "Review ready";
const FOLLOWUP: &str = "Confirm decision";
const REPLY: &str = "Decision final";
const DISCARDED: &str = "discarded provider text";

#[derive(Clone, Copy, Debug, PartialEq)]
#[repr(u64)]
enum Provider {
    Chat,
    Anthropic,
}

impl Provider {
    fn name(self) -> &'static str {
        match self {
            Self::Chat => "openai-chat",
            Self::Anthropic => "anthropic",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
#[repr(u64)]
enum Schedule {
    Restart,
    Blank,
    Refusal,
    Invalid,
}

fn response(provider: Provider, schedule: Schedule, index: usize) -> Value {
    let first = index == 0;
    let text = match schedule {
        Schedule::Restart if !first => REPLY,
        Schedule::Blank if first => "  ",
        Schedule::Restart | Schedule::Blank => ANSWER,
        Schedule::Refusal | Schedule::Invalid => DISCARDED,
    };
    // Keep an unknown, nonempty reason: a missing reason is a transport
    // interruption, not a completed reply rejected by the provider decoder.
    let cached = if first { 8 } else { 0 };
    match provider {
        Provider::Chat => {
            let reason = match schedule {
                Schedule::Refusal => "content_filter",
                Schedule::Invalid => "unknown_finish",
                _ => "stop",
            };
            json!({"object":"chat.completion", "model":MODEL,
                "choices":[{"index":0,"message":{"role":"assistant","content":text},
                    "finish_reason":reason}],
                "usage":{"prompt_tokens":40,"prompt_tokens_details":{"cached_tokens":cached},
                    "completion_tokens":2,"total_tokens":42}})
        }
        Provider::Anthropic => {
            let reason = match schedule {
                Schedule::Refusal => "refusal",
                Schedule::Invalid => "unknown_stop",
                _ => "end_turn",
            };
            // Messages excludes reads and writes from input_tokens. The
            // trace keeps the duration split; the ledger posts total writes.
            json!({"type":"message","model":MODEL,"role":"assistant","stop_reason":reason,
                "content":[{"type":"text","text":text}],
                "usage":{"input_tokens":if first {28} else {40},"output_tokens":2,
                    "cache_read_input_tokens":cached,"cache_creation_input_tokens":if first {4} else {0},
                    "cache_creation":{"ephemeral_5m_input_tokens":if first {1} else {0},
                        "ephemeral_1h_input_tokens":if first {3} else {0}}}})
        }
    }
}

fn history(provider: Provider, len: usize) -> Vec<Value> {
    [
        ("user", TASK),
        ("assistant", ANSWER),
        ("user", FOLLOWUP),
        ("assistant", REPLY),
    ][..len]
        .iter()
        .map(|(role, text)| match provider {
            Provider::Chat => json!({"role":role,"content":text}),
            Provider::Anthropic => json!({"role":role,"content":[{"type":"text","text":text}]}),
        })
        .collect()
}

// Deliver the same text in two deltas. Chat reports usage after the last
// choice. Messages posts input at start and completes output at the end.
fn stream_reply(req: tiny_http::Request, provider: Provider, answer: Value) {
    let mut data = String::new();
    let mut push = |event: Value| data.push_str(&format!("data: {event}\n\n"));
    match provider {
        Provider::Chat => {
            let choice = &answer["choices"][0];
            push(json!({"choices":[{"index":0,"delta":{"role":"assistant"}}]}));
            for chunk in choice["message"]["content"]
                .as_str()
                .unwrap()
                .split_inclusive(' ')
            {
                push(json!({"choices":[{"index":0,"delta":{"content":chunk}}]}));
            }
            push(
                json!({"choices":[{"index":0,"delta":{},"finish_reason":choice["finish_reason"]}]}),
            );
            push(json!({"choices":[],"usage":answer["usage"]}));
            data.push_str("data: [DONE]\n\n");
        }
        Provider::Anthropic => {
            let mut start = answer["usage"].clone();
            start["output_tokens"] = json!(0);
            push(
                json!({"type":"message_start","message":{"role":"assistant","content":[],"usage":start}}),
            );
            push(
                json!({"type":"content_block_start","index":0,"content_block":{"type":"text","text":""}}),
            );
            for chunk in answer["content"][0]["text"]
                .as_str()
                .unwrap()
                .split_inclusive(' ')
            {
                push(
                    json!({"type":"content_block_delta","index":0,"delta":{"type":"text_delta","text":chunk}}),
                );
            }
            push(json!({"type":"content_block_stop","index":0}));
            push(
                json!({"type":"message_delta","delta":{"stop_reason":answer["stop_reason"]},"usage":{"output_tokens":answer["usage"]["output_tokens"]}}),
            );
            push(json!({"type":"message_stop"}));
        }
    }
    req.respond(
        tiny_http::Response::from_string(data).with_header(
            tiny_http::Header::from_bytes("Content-Type", "text/event-stream").unwrap(),
        ),
    )
    .unwrap();
}

fn check_body(sent: &Value, provider: Provider, resumed: bool, stream: bool) {
    assert_eq!(sent["model"], MODEL);
    assert_eq!(sent["stream"], stream);
    if stream && provider == Provider::Chat {
        assert_eq!(sent["stream_options"]["include_usage"], true);
    }
    assert_eq!(sent["tools"], json!([]));
    assert!(sent.get("input").is_none());
    let messages = sent["messages"].as_array().unwrap();
    let (system, conversation) = match provider {
        Provider::Chat => {
            assert!(sent.get("system").is_none());
            assert_eq!(messages[0]["role"], "system");
            (&messages[0]["content"], &messages[1..])
        }
        Provider::Anthropic => {
            assert_eq!(sent["cache_control"], json!({"type":"ephemeral"}));
            assert!(sent["max_tokens"].as_u64().unwrap() > 0);
            (&sent["system"], messages.as_slice())
        }
    };
    assert!(system.as_str().unwrap().contains("No tools are available"));
    assert_eq!(conversation, history(provider, if resumed { 3 } else { 1 }));
}

fn events(lines: &str) -> Vec<Value> {
    lines
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect()
}

fn kind<'a>(log: &'a [Value], name: &str) -> Vec<&'a Value> {
    log.iter().filter(|e| e["type"] == name).collect()
}

fn trace(f: &Fixture, provider: Provider, schedule: Schedule, bodies: &[Value]) {
    let summary = success(
        f.cmd(&["trace", "--task", "batch", "--verify"])
            .spawn()
            .unwrap(),
    );
    let n = bodies.len();
    assert!(
        summary.starts_with(&format!("{n} of {n} requests")),
        "{summary}"
    );
    let path = f.home.path().join(".batch.trace/requests.jsonl");
    let entries = events(&fs::read_to_string(path).unwrap());
    let responses: Vec<_> = entries.iter().filter(|e| e["kind"] == "response").collect();
    assert_eq!(responses.len(), n);
    for (i, sent) in bodies.iter().enumerate() {
        let number = (i + 1).to_string();
        let rebuilt = success(
            f.cmd(&["trace", "--task", "batch", "--request", &number])
                .spawn()
                .unwrap(),
        );
        assert_eq!(&serde_json::from_str::<Value>(&rebuilt).unwrap(), sent);
        assert_eq!(responses[i]["n"], i + 1);
        assert_eq!(responses[i]["ok"], true);
        assert_eq!(
            responses[i]["usage"],
            response(provider, schedule, i)["usage"]
        );
    }
}

fn ledger(provider: Provider, log: &[Value], meta: &Value, result: &Value, sends: usize) {
    let calls = kind(log, "model_call");
    let postings = kind(log, "usage");
    assert_eq!(calls.len(), sends);
    assert_eq!(postings.len(), sends);
    let mut ids = HashSet::new();
    for (i, event) in postings.iter().enumerate() {
        let id = event["billing_id"].as_str().unwrap();
        assert!(!id.is_empty() && ids.insert(id));
        assert_eq!(calls[i]["turn"], i + 1);
        assert_eq!(event["turn"], i + 1);
        assert_eq!(event["request"], i + 1);
        assert_eq!(event["auth"], "none");
        assert_eq!(event["model"], MODEL);
        assert_eq!(event["usage_complete"], true);
        assert_eq!(event["cache_measured"], true);
        assert_eq!(event["input_tokens"], 40);
        assert_eq!(event["cached_tokens"], if i == 0 { 8 } else { 0 });
        let writes = if provider == Provider::Anthropic && i == 0 {
            4
        } else {
            0
        };
        assert_eq!(event["cache_write_tokens"], writes);
        assert_eq!(event["output_tokens"], 2);
        assert_eq!(event["cost_known"], false);
        assert_eq!(event.get("cost_usd"), Some(&Value::Null));
    }
    assert_eq!(
        meta["last_billing_id"],
        postings.last().unwrap()["billing_id"]
    );
    assert!(meta["billing_receipt"].is_null());
    for totals in [meta, &result["usage"]] {
        assert_eq!(totals["turn"], sends);
        assert_eq!(totals["model_calls"], postings.len());
        assert_eq!(totals["usage_complete"], true);
        assert_eq!(totals["cost_known"], false);
        for key in [
            "input_tokens",
            "cached_tokens",
            "cache_write_tokens",
            "output_tokens",
        ] {
            let sum: u64 = postings.iter().map(|p| p[key].as_u64().unwrap()).sum();
            assert_eq!(totals[key], sum, "{key}");
        }
    }
}

fn submit(
    f: &Fixture,
    provider: Provider,
    schedule: Schedule,
    graph: bool,
    stream: bool,
    bodies: &mut Vec<Value>,
) -> Vec<Value> {
    let resumed = !bodies.is_empty();
    let mut cmd = f.cmd(&["run-session", "batch", "--json"]);
    let endpoint = match provider {
        Provider::Chat => "/chat/completions",
        Provider::Anthropic => "/v1/messages",
    };
    if graph {
        cmd.args(["--program", PROGRAM, "--program-provider", provider.name()]);
    }
    if resumed {
        cmd.args(["--message", FOLLOWUP]);
    }
    let mut child = cmd.spawn().unwrap();
    let sends = if schedule == Schedule::Blank { 2 } else { 1 };
    for _ in 0..sends {
        let mut req = f.request(endpoint);
        assert_eq!(req.method(), &tiny_http::Method::Post);
        assert!(header(&req, "Authorization").is_none());
        assert!(header(&req, "x-api-key").is_none());
        if provider == Provider::Anthropic {
            assert_eq!(header(&req, "anthropic-version"), Some("2023-06-01"));
        }
        let sent = body(&mut req);
        let answer = response(provider, schedule, bodies.len());
        if stream {
            stream_reply(req, provider, answer);
        } else {
            reply(req, 200, answer);
        }
        check_body(&sent, provider, resumed, stream);
        bodies.push(sent);
    }
    if child
        .wait_timeout(Duration::from_secs(7))
        .unwrap()
        .is_none()
    {
        let _ = child.kill();
        let _ = child.wait();
        panic!("extra send or stalled {provider:?} {schedule:?}, graph={graph}");
    }
    let out = child.wait_with_output().unwrap();
    assert!(f.server.try_recv().unwrap().is_none());
    assert_eq!(
        out.status.code(),
        Some(i32::from(schedule == Schedule::Invalid))
    );
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(!stdout.contains(DISCARDED));
    assert!(!String::from_utf8_lossy(&out.stderr).contains(DISCARDED));
    events(&stdout)
}

fn run(
    provider: Provider,
    schedule: Schedule,
    graph: bool,
    stream: bool,
) -> (Vec<Value>, Vec<u64>) {
    let f = Fixture::new();
    let dir = f.home.path().join("batch");
    fs::create_dir_all(dir.join("workspace")).unwrap();
    let config = json!({
        "provider":provider.name(),"api_base":f.base,"auth":"none","model":MODEL,"stream":stream,
        "workdir":"workspace","context_policy":"full","max_turns":3,"mid_turn_steering":false,
        "request_max_retries":0,"stream_max_retries":0,"unbounded_connection_retries":false
    });
    fs::write(dir.join("config.json"), config.to_string()).unwrap();
    fs::write(dir.join("task.md"), TASK).unwrap();
    let revision: String = Sha256::digest(include_bytes!("../../benchmarks/sigil/coder.sgl"))
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect();
    let mut bodies = Vec::new();
    let mut log = Vec::new();
    for phase in 0..=usize::from(schedule == Schedule::Restart) {
        let output = submit(&f, provider, schedule, graph, stream, &mut bodies);
        let journal = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
        assert!(!journal.contains(DISCARDED));
        let prior = log;
        log = events(&journal);
        assert!(log.starts_with(&prior));
        let current = &log[prior.len()..];
        let sessions = kind(current, "session");
        assert_eq!(sessions.len(), 1);
        assert_eq!(sessions[0]["resumed"], phase == 1);
        for name in [
            "model_call",
            "assistant",
            "usage",
            "refusal",
            "sigil_graph",
            "result",
        ] {
            assert_eq!(kind(&output, name), kind(current, name));
        }
        assert!(kind(&output, "retry").is_empty());
        assert!(kind(current, "tool_start").is_empty());
        assert!(kind(current, "tool_end").is_empty());
        let meta = f.read("batch/.state/meta.json");
        assert_eq!(meta["tool_calls"], 0);
        assert_eq!(meta["bash_calls"], 0);
        let (status, summary, exit) = match schedule {
            Schedule::Restart if phase == 1 => ("replied", REPLY, "success"),
            Schedule::Restart | Schedule::Blank => ("done", ANSWER, "success"),
            Schedule::Refusal => ("stopped_refusal", "Model declined the task", "Refused"),
            Schedule::Invalid => {
                let error = match provider {
                    Provider::Chat => "Incomplete chat completion",
                    Provider::Anthropic => "Incomplete Messages response",
                };
                ("error", error, "InvalidReply")
            }
        };
        let markers = kind(current, "sigil_graph");
        assert_eq!(markers.len(), usize::from(graph));
        for marker in markers {
            assert_eq!(marker["revision"], revision);
            assert_eq!(marker["exit"], exit);
        }
        let refusals = kind(current, "refusal");
        assert_eq!(refusals.len(), usize::from(schedule == Schedule::Refusal));
        for refusal in refusals {
            assert_eq!(refusal["discarded_blocks"], 1);
        }
        let assistants = kind(current, "assistant");
        let answered = exit == "success";
        assert_eq!(assistants.len(), usize::from(answered));
        for assistant in assistants {
            assert_eq!(assistant["text"], summary);
        }
        let saved = f.read("batch/transcript.json");
        let expected = history(provider, 2 * phase + 1 + usize::from(answered));
        assert_eq!(saved["items"], Value::Array(expected));
        assert_eq!(kind(current, "result").len(), 1);
        let result = output.last().unwrap();
        assert_eq!(result["type"], "result");
        assert_eq!(result["status"], status);
        assert_eq!(result["summary"], summary);
        let published = fs::read_to_string(dir.join("log/result.md")).unwrap();
        if phase == 1 {
            assert_eq!(meta["status"], "idle");
            assert!(meta["finish_summary"].is_null());
            assert_eq!(published, format!("# done\n\n{ANSWER}\n"));
        } else {
            assert_eq!(meta["status"], status);
            assert_eq!(meta["finish_summary"], summary);
            assert_eq!(published, format!("# {status}\n\n{summary}\n"));
        }
        ledger(provider, &log, &meta, result, bodies.len());
    }
    trace(&f, provider, schedule, &bodies);
    let result = log.last().unwrap();
    assert_eq!(result["type"], "result");
    let totals = &result["usage"];
    let code = match result["status"].as_str().unwrap() {
        "done" => 0,
        "replied" => 1,
        "stopped_refusal" => 2,
        "error" => 3,
        other => panic!("unexpected result {other}"),
    };
    let tools: usize = bodies
        .iter()
        .map(|b| b["tools"].as_array().unwrap().len())
        .sum();
    let row = vec![
        provider as u64,
        schedule as u64,
        bodies.len() as u64,
        kind(&log, "usage").len() as u64,
        totals["input_tokens"].as_u64().unwrap(),
        totals["cached_tokens"].as_u64().unwrap(),
        totals["cache_write_tokens"].as_u64().unwrap(),
        totals["output_tokens"].as_u64().unwrap(),
        kind(&log, "sigil_graph").len() as u64,
        code,
        tools as u64,
    ];
    (bodies, row)
}

fn compare(stream: bool, schedules: &[Schedule]) -> Vec<Vec<u64>> {
    let mut rows = Vec::new();
    for provider in [Provider::Chat, Provider::Anthropic] {
        for &schedule in schedules {
            let (native, control) = run(provider, schedule, false, stream);
            let (reviewed, row) = run(provider, schedule, true, stream);
            assert_eq!(reviewed, native, "{provider:?} {schedule:?}");
            // Only graph markers differ between controllers.
            assert_eq!(row[..8], control[..8]);
            assert_eq!(row[9..], control[9..]);
            rows.push(row);
        }
    }
    rows
}

#[test]
fn histories() {
    use Schedule::*;
    observe(
        "sigilWire.json",
        &compare(false, &[Restart, Blank, Refusal, Invalid]),
    );
}

#[test]
fn streams() {
    observe(
        "sigilWireStreams.json",
        &compare(true, &[Schedule::Restart, Schedule::Blank]),
    );
}
