//! Compare Responses repair of a saved exchange across three CLI processes.

// Rust guideline compliant 2026-08-12

use super::{Fixture, body, receipts, reply, runtime::session, text};
use serde_json::{Value, json};
use std::{fs, process::Child, time::Duration};
use wait_timeout::ChildExt;

const PROGRAM: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl");

#[derive(Clone, Copy, Debug)]
enum Rejection {
    Reasoning,
    Repeated,
    Input,
    Image(u16),
}

fn finish(mut child: Child, ok: bool) {
    if child
        .wait_timeout(Duration::from_secs(7))
        .unwrap()
        .is_none()
    {
        let _ = child.kill();
        let _ = child.wait();
        panic!("repair timed out");
    }
    let output = child.wait_with_output().unwrap();
    assert_eq!(
        output.status.success(),
        ok,
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

fn answer(req: tiny_http::Request, message: &str, reasoning: bool, cached: u64) {
    let mut response = text(message);
    if reasoning {
        response["output"].as_array_mut().unwrap().insert(
            0,
            json!({"type":"reasoning","encrypted_content":"opaque-fixture"}),
        );
    }
    response["usage"] = json!({"input_tokens":40,"input_tokens_details":{"cached_tokens":cached},"output_tokens":2});
    reply(req, 200, response);
}

#[derive(Debug, PartialEq)]
struct History {
    requests: Vec<Value>,
    saved: Value,
    row: Vec<usize>,
}

fn run(graph: bool, rejection: Rejection, spare: bool) -> History {
    let f = Fixture::new();
    let settings = json!({"api_base":f.base,"model":"unpriced-local","auth":"none",
        "session_titles":"off","stream":false,"mid_turn_steering":false,"keep_reasoning_items":true,
        "request_max_retries":0,"stream_max_retries":0});
    fs::write(f.home.path().join("config.json"), settings.to_string()).unwrap();
    let launch = |prompt: &str, limit: &str| {
        let mut cmd = f.cmd(&["--timeout-s", "4", "--max-turns", limit, "-p", prompt]);
        if prompt != "original" {
            cmd.arg("-c");
        }
        cmd.args(if graph {
            ["--session-program", PROGRAM]
        } else {
            ["--context-policy", "full"]
        })
        .spawn()
        .unwrap()
    };
    let mut requests = vec![];
    let mut key = None;
    let mut take = || {
        let mut req = f.request("/responses");
        let mut data = body(&mut req);
        assert_eq!(data["tools"], json!([]));
        let id = data["prompt_cache_key"].as_str().unwrap().to_owned();
        assert_eq!(*key.get_or_insert_with(|| id.clone()), id);
        data["prompt_cache_key"] = json!("SESSION");
        requests.push(data.clone());
        (req, data)
    };
    let reasoning = matches!(rejection, Rejection::Reasoning | Rejection::Repeated);
    let first = launch("original", "1");
    answer(take().0, "prior answer", reasoning, 8);
    finish(first, true);
    let dir = session(&f);
    let read =
        |path: &str| serde_json::from_slice::<Value>(&fs::read(dir.join(path)).unwrap()).unwrap();
    let original = read("transcript.json")["items"].take();
    let first_id = read(".state/meta.json")["last_billing_id"].take();
    assert!(first_id.is_string());
    if !reasoning {
        let edit = json!({"items":[{"role":"user","content":[{"type":"input_text","text":"replacement"},
            {"type":"input_image","image_url":"data:image/png;base64,YQ=="}]}]});
        fs::write(dir.join("transcript.json"), edit.to_string()).unwrap();
    }
    let second = launch("followup", if spare { "2" } else { "1" });
    let (req, mut sent) = take();
    assert_eq!(sent["input"].to_string().matches("followup").count(), 1);
    if reasoning {
        assert!(sent["input"].to_string().contains("opaque-fixture"));
    } else {
        assert!(sent["input"].to_string().contains("replacement"));
    }
    let (status, code) = match rejection {
        Rejection::Reasoning | Rejection::Repeated => (400, "invalid_encrypted_content"),
        Rejection::Input => (400, "invalid_input"),
        Rejection::Image(s) => (s, "invalid_image"),
    };
    let error = json!({"error":{"code":code,"message":code}});
    reply(req, status, error.clone());
    let repeated = matches!(rejection, Rejection::Repeated);
    let retry = reasoning || spare;
    if retry {
        let (req, next) = take();
        if reasoning {
            sent["input"]
                .as_array_mut()
                .unwrap()
                .retain(|v| v["type"] != "reasoning");
            assert_eq!(sent, next);
        } else {
            let repaired = next["input"].to_string();
            assert_eq!(repaired.matches("followup").count(), 1);
            assert!(!repaired.contains("input_image"));
            assert_eq!(repaired.contains("replacement"), status == 422);
            assert_eq!(repaired.contains("prior answer"), status == 400);
        }
        if repeated {
            reply(req, status, error);
        } else {
            answer(req, "repaired", false, 0);
        }
    }
    finish(second, retry && !repeated);
    let before = read("transcript.json")["items"].take();
    let wire = before.to_string();
    assert_eq!(wire.matches("followup").count(), 1);
    assert!(!wire.contains("opaque-fixture") && !wire.contains("input_image"));
    if status == 422 {
        assert!(wire.contains("replacement") && wire.contains("Image removed"));
        assert!(!wire.contains("prior answer"));
    } else if !reasoning {
        assert!(
            before
                .as_array()
                .unwrap()
                .starts_with(original.as_array().unwrap())
        );
        assert!(wire.contains("HTTP 400") && !wire.contains("replacement"));
    }
    let third = launch("resume", "1");
    let (req, last) = take();
    let items = last["input"].as_array().unwrap();
    // Responses omits local item IDs, including null IDs on saved messages.
    let mut expected = before.as_array().unwrap().clone();
    for item in &mut expected {
        if item["role"] == "assistant" {
            assert_eq!(
                item.as_object_mut().unwrap().remove("id"),
                Some(Value::Null)
            );
        }
    }
    assert_eq!(&items[..items.len() - 1], expected);
    answer(req, "resumed", false, 0);
    finish(third, true);
    assert!(f.server.try_recv().unwrap().is_none());
    let saved = read("transcript.json")["items"].take();
    let meta = read(".state/meta.json");
    assert_eq!(meta["session_id"], key.unwrap());
    assert_eq!(meta["transcript_edit_pending"], false);
    assert_eq!(meta["cost_known"], false);
    let journal = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
    let events: Vec<Value> = journal
        .lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect();
    let kind = |k: &str| events.iter().filter(|e| e["type"] == k).collect::<Vec<_>>();
    let usage = kind("usage");
    assert_eq!(usage[0]["billing_id"], first_id);
    let mut ids = std::collections::HashSet::new();
    for (n, e) in usage.iter().enumerate() {
        assert!(ids.insert(e["billing_id"].as_str().unwrap()));
        assert_eq!(e["input_tokens"], 40);
        assert_eq!(e["output_tokens"], 2);
        assert_eq!(e["cache_measured"], true);
        assert_eq!(e["cached_tokens"], if n == 0 { 8 } else { 0 });
        assert_eq!(e["cache_write_tokens"], 0);
        assert_eq!(e["cost_known"], false);
    }
    let results = kind("result");
    assert_eq!(results.len(), 3);
    let outcome = match results[1]["status"].as_str().unwrap() {
        "replied" => 0,
        "error" => 1,
        "stopped_max_turns" => 2,
        other => panic!("unexpected status: {other}"),
    };
    assert_eq!(results[2]["status"], "replied");
    assert_eq!(kind("sigil_graph").len(), if graph { 3 } else { 0 });
    let row = vec![
        outcome,
        requests.len(),
        kind("model_call").len(),
        usage.len(),
        kind("reasoning_recovery").len(),
        kind("transcript_revert").len(),
        kind("image_recovery").len(),
        wire.matches("prior answer").count(),
        wire.matches("followup").count(),
        wire.matches("repaired").count(),
    ];
    History {
        requests,
        saved,
        row,
    }
}

#[test]
fn repair_across_restart() {
    use Rejection::*;
    let mut rows = vec![];
    for (fault, spare) in [
        (Reasoning, false),
        (Repeated, false),
        (Input, true),
        (Input, false),
        (Image(400), true),
        (Image(422), true),
        (Image(422), false),
    ] {
        let native = run(false, fault, spare);
        let graph = run(true, fault, spare);
        assert_eq!(native, graph, "{fault:?}");
        rows.push(graph.row);
    }
    receipts::observe("sigilHistory.json", &rows);
}
