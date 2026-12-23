//! Compare native and Sigil terminal turns across an interrupted stream and restart.

// Rust guideline compliant 2026-08-12

use super::{Fixture, body, header, reply, runtime::session, terminal::Terminal, text};
use serde_json::{Value, json};
use std::{fs, io::Write};

const PROGRAM: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl");
const DRAFT: &str = "Unsent follow-up";
const FIRST: &str = "Start the review";
const PARTIAL: &str = "Visible review fragment";
const NOTE: &str = "[harness] the user interrupted your previous turn.";
const SECOND: &str = "Continue the review";
const ANSWER: &str = "Review complete";

#[derive(Debug, Default, PartialEq)]
struct Capture {
    restored: usize,
    requests: Vec<Value>,
    saved: Vec<Value>,
    journal: Vec<Value>,
}

fn interrupt(t: &mut Terminal, req: tiny_http::Request) -> usize {
    let mut stream = req.into_writer();
    let delta = json!({"type":"response.output_text.delta","delta":format!("{PARTIAL}\n\n")});
    let chunk = format!("data: {delta}\n\n");
    write!(
        stream,
        "HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\n\
         Transfer-Encoding: chunked\r\n\r\n{:x}\r\n{chunk}\r\n",
        chunk.len()
    )
    .unwrap();
    stream.flush().unwrap();
    // Keep the stream open until Escape stops the turn, not an early EOF.
    t.wait(PARTIAL);
    t.send(&format!("{DRAFT}\r"));
    t.wait("take back");
    t.send("\x1b");
    t.wait_for("back in the input", "take back");
    t.wait("Interrupted");
    t.wait(DRAFT);
    let restored = t
        .visible()
        .lines()
        .filter(|line| {
            line.strip_prefix("› ")
                .is_some_and(|s| s.trim_end() == DRAFT)
        })
        .count();
    assert_eq!(restored, 1);
    // Discard the draft explicitly before quitting; it was never submitted.
    t.send("\x15");
    t.wait_for("Ask anything", DRAFT);
    restored
}

fn check_usage(usage: &Value) {
    assert_eq!(usage["input_tokens"], 40);
    assert_eq!(usage["cached_tokens"], 8);
    assert_eq!(usage["output_tokens"], 2);
    assert_eq!(usage["cost_known"], false);
}

fn journal(log: &str, meta: &Value, step: usize) -> (Vec<Value>, Vec<String>) {
    let resumed = step == 1;
    let mut events = Vec::new();
    let mut exits = Vec::new();
    for line in log.lines() {
        let event: Value = serde_json::from_str(line).unwrap();
        match event["type"].as_str().unwrap() {
            "sigil_graph" => {
                exits.push(event["exit"].as_str().unwrap().to_owned());
                continue;
            }
            "session" => assert_eq!(event["resumed"], resumed),
            "user" => assert_eq!(event["text"], if resumed { SECOND } else { FIRST }),
            "assistant" => {
                assert_eq!(event["partial"] == true, !resumed);
                assert_eq!(event["text"], if resumed { ANSWER } else { PARTIAL });
            }
            "usage" => {
                check_usage(&event);
                assert_eq!(event["cache_measured"], true);
                assert!(event["cost_usd"].is_null());
                assert_eq!(event["billing_id"], meta["last_billing_id"]);
            }
            "result" => {
                assert_eq!(
                    event["status"],
                    if resumed { "done" } else { "interrupted" }
                );
                assert_eq!(event["usage"]["model_calls"], step);
                if resumed {
                    assert_eq!(event["summary"], ANSWER);
                    check_usage(&event["usage"]);
                }
            }
            _ => {}
        }
        // Compare the ordered events without timestamps or process-local identities.
        events.push(json!({
            "type":event["type"], "kind":event["kind"], "turn":event["turn"],
            "text":event["text"], "partial":event["partial"], "status":event["status"]
        }));
    }
    let types: Vec<_> = events.iter().map(|e| e["type"].as_str().unwrap()).collect();
    let effect = if resumed { "usage" } else { "interrupt" };
    assert_eq!(
        types,
        [
            "session",
            "user",
            "model_call",
            "assistant",
            effect,
            "result"
        ]
    );
    (events, exits)
}

fn run(args: &[&str], expected_exits: &[&str]) -> (Capture, Vec<String>) {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        json!({
            "api_base":f.base, "auth":"none", "model":"unpriced-local",
            "session_titles":"off", "mid_turn_steering":false, "status_line":false
        })
        .to_string(),
    )
    .unwrap();
    let mut capture = Capture::default();
    let mut exits = Vec::new();
    let mut args = args.to_vec();
    let mut saved_dir = None;
    let mut cache = None;
    let mut log = String::new();
    let mut history = Vec::new();
    for (step, prompt) in [FIRST, SECOND].into_iter().enumerate() {
        let resumed = step == 1;
        if resumed {
            args.push("-c");
        }
        let mut t = Terminal::sized(&f, &args, 32, 120);
        t.wait("Ask anything");
        if resumed {
            t.wait(PARTIAL);
            t.wait("Interrupted");
            assert_eq!(t.visible().matches(PARTIAL).count(), 1);
        }
        t.send(&format!("{prompt}\r"));
        let mut req = f.request("/responses");
        assert!(header(&req, "Authorization").is_none());
        let mut request = body(&mut req);
        let key = uuid::Uuid::parse_str(request["prompt_cache_key"].as_str().unwrap()).unwrap();
        assert_eq!(header(&req, "session_id"), Some(key.to_string().as_str()));
        assert_eq!(*cache.get_or_insert(key), key);
        assert_eq!(request["prompt_cache_key"], key.simple().to_string());
        request["prompt_cache_key"] = json!("SESSION");
        assert_eq!(request["model"], "unpriced-local");
        assert_eq!(request["tools"], json!([]));
        assert_eq!(request["stream"], true);
        history.push(json!({
            "type":"message", "role":"user", "content":[{"type":"input_text","text":prompt}]
        }));
        assert_eq!(request["input"], json!(history));
        capture.requests.push(request);
        t.wait("esc to interrupt");
        if resumed {
            let mut response = text(ANSWER);
            response["usage"] = json!({
                "input_tokens":40, "input_tokens_details":{"cached_tokens":8}, "output_tokens":2
            });
            reply(req, 200, response);
            t.wait(ANSWER);
            t.wait_for("shortcuts", "esc to interrupt");
            assert_eq!(t.visible().matches(ANSWER).count(), 1);
            history.push(json!({"type":"message","role":"assistant","id":null,
                "content":[{"type":"output_text","text":ANSWER}]}));
        } else {
            capture.restored = interrupt(&mut t, req);
            history.push(json!({"type":"message","role":"assistant",
                "content":[{"type":"output_text","text":PARTIAL,"annotations":[]}]}));
            history.push(json!({"type":"message","role":"developer",
                "content":[{"type":"input_text","text":NOTE}]}));
        }
        assert_eq!(t.visible().matches(PARTIAL).count(), 1);
        t.finish();
        assert!(f.server.try_recv().unwrap().is_none());

        let dir = session(&f);
        assert_eq!(&dir, saved_dir.get_or_insert_with(|| dir.clone()));
        let sessions = fs::read_dir(f.home.path().join("sessions")).unwrap();
        assert_eq!(sessions.count(), 1);
        let read = |name: &str| -> Value {
            serde_json::from_slice(&fs::read(dir.join(name)).unwrap()).unwrap()
        };
        let meta = read(".state/meta.json");
        let transcript = read("transcript.json");
        assert_eq!(transcript["items"], json!(history));
        assert_eq!(meta["session_id"], key.simple().to_string());
        assert_eq!(meta["status"], "idle");
        assert_eq!(meta["model_calls"], step);
        assert_eq!(meta["tool_calls"], 0);
        assert_eq!(meta["bash_calls"], 0);
        if resumed {
            check_usage(&meta);
        }
        capture.saved.push(json!({
            "items":transcript["items"], "status":meta["status"], "model_calls":meta["model_calls"]
        }));

        let current = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
        let (events, turn_exits) = journal(current.strip_prefix(&log).unwrap(), &meta, step);
        assert_eq!(turn_exits, expected_exits.get(step).copied().as_slice());
        exits.extend(turn_exits);
        capture.journal.extend(events);
        log = current;
    }
    (capture, exits)
}

#[test]
fn interrupt_and_resume() {
    let (native, _) = run(&["--context-policy", "full"], &[]);
    let (graph, exits) = run(
        &["--session-program", PROGRAM],
        &["LoopbackFailure", "success"],
    );
    assert_eq!(graph, native);
    let count = |kind: &str| graph.journal.iter().filter(|e| e["type"] == kind).count();
    let resumed = graph.requests[1]["input"].to_string();
    let row = [
        graph.requests.len(),
        count("interrupt"),
        resumed.matches(PARTIAL).count(),
        resumed.matches(NOTE).count(),
        count("usage"),
        count("result"),
        exits.len(),
        exits.iter().filter(|exit| *exit == "success").count(),
        graph.restored,
        resumed.matches(DRAFT).count(),
    ];
    super::receipts::observe("sigilTerminal.json", &[row]);
}
