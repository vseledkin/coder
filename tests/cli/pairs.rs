//! Repeated call IDs, interrupted batches and compaction at a native tool boundary.

// Rust guideline compliant 2026-08-12

use super::{Fixture, body, design::observe, reply, success, text};
use serde_json::{Value, json};
use std::fs;

#[derive(Clone, Copy, Debug)]
enum Api {
    Responses,
    Chat,
    Messages,
}

use Api::*;

impl Api {
    fn provider(self) -> &'static str {
        match self {
            Responses => "openai-responses",
            Chat => "openai-chat",
            Messages => "anthropic",
        }
    }
    fn path(self) -> &'static str {
        match self {
            Responses => "/responses",
            Chat => "/chat/completions",
            Messages => "/v1/messages",
        }
    }
    fn answer(self, s: &str) -> Value {
        match self {
            Responses => text(s),
            Chat => {
                json!({"choices":[{"finish_reason":"stop","message":{"role":"assistant","content":s}}]})
            }
            Messages => json!({"content":[{"type":"text","text":s}],"stop_reason":"end_turn"}),
        }
    }

    fn batch(self, items: &mut Vec<Value>, batch: u64, mask: u64) {
        let args = json!({"command":"touch replayed"});
        let calls = ["a", "b"].map(|id| match self {
            Responses => json!({
                "type":"function_call", "name":"bash", "call_id":id, "arguments":args.to_string()
            }),
            Chat => json!({
                "type":"function", "id":id, "function":{"name":"bash","arguments":args.to_string()}
            }),
            Messages => json!({"type":"tool_use","name":"bash","id":id,"input":args}),
        });
        match self {
            Responses => items.extend(calls),
            Chat => items.push(json!({"role":"assistant","content":"","tool_calls":calls})),
            Messages => items.push(json!({"role":"assistant","content":calls})),
        }
        // Results can arrive out of order. Both batches use exactly the same IDs.
        for (slot, id) in [(1, "b"), (0, "a")] {
            let index = 2 * batch + slot;
            if mask & (1 << index) == 0 {
                continue;
            }
            let result = format!("saved-{index}");
            items.push(match self {
                Responses => json!({"type":"function_call_output","call_id":id,"output":result}),
                Chat => json!({"role":"tool","tool_call_id":id,"content":result}),
                Messages => json!({
                    "role":"user", "content":[{"type":"tool_result","tool_use_id":id,"content":result}]
                }),
            });
        }
    }
}

// Project both the stored history and the actual request into one slot per
// call. A later exchange must never borrow a result from an earlier exchange.
fn slots(items: &[Value]) -> Vec<u64> {
    let mut slots = Vec::new();
    for item in items {
        if item["role"] == "user" && item["content"].to_string().contains("batch-") {
            slots.extend([0, 0]);
        }
        let mut record = |id: &Value, content: &Value| {
            let i = slots.len() - 2 + usize::from(id == "b");
            assert!(id == "a" || id == "b");
            assert_eq!(slots[i], 0, "duplicate result for {i}");
            let value = content.as_str().unwrap();
            if value == format!("saved-{i}") {
                slots[i] = 1;
            } else {
                assert!(value.contains("Interrupted"), "{value}");
                slots[i] = 2;
            }
        };
        if item["type"] == "function_call_output" {
            record(&item["call_id"], &item["output"]);
        }
        if item["role"] == "tool" {
            record(&item["tool_call_id"], &item["content"]);
        }
        for block in item["content"].as_array().into_iter().flatten() {
            if block["type"] == "tool_result" {
                if block["content"].as_str().unwrap().contains("Interrupted") {
                    assert_eq!(block["is_error"], true);
                }
                record(&block["tool_use_id"], &block["content"]);
            }
        }
    }
    slots
}

fn setup(f: &Fixture, api: Api, mask: u64, compact: bool) -> Vec<Value> {
    let dir = f.home.path().join("task");
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("prompt.md"), "Resume safely").unwrap();
    fs::write(
        dir.join("config.json"),
        json!({"model":"local","api_base":f.base,"provider":api.provider(),"workdir":".",
            "compaction":{"enabled":compact,"threshold_tokens":1000,"keep_recent_tokens":1}})
        .to_string(),
    )
    .unwrap();
    let mut history = Vec::new();
    for n in 0..2 {
        let prefix = if compact && n == 0 {
            "x".repeat(8200)
        } else {
            String::new()
        };
        history.push(json!({"role":"user","content":format!("{prefix}batch-{n}")}));
        api.batch(&mut history, n, mask);
    }
    history
}

fn run(api: Api, mask: u64) -> Vec<u64> {
    let f = Fixture::new();
    let dir = f.home.path().join("task");
    let history = setup(&f, api, mask, false);
    fs::write(
        dir.join("transcript.json"),
        json!({"items":history}).to_string(),
    )
    .unwrap();
    let mut row = vec![api as u64, mask];
    for _ in 0..2 {
        let child = f
            .cmd(&["--allow-bash", "run-session", "task", "--json"])
            .spawn()
            .unwrap();
        let mut req = f.request(api.path());
        let data = body(&mut req);
        let wire = data
            .get("input")
            .unwrap_or(&data["messages"])
            .as_array()
            .unwrap();
        reply(req, 200, api.answer("ok"));
        success(child);
        let observed = slots(wire);
        let saved = f.read("task/transcript.json");
        assert_eq!(observed, slots(saved["items"].as_array().unwrap()));
        assert!(!observed.contains(&0), "{api:?} {mask}: {observed:?}");
        row.extend(observed);
        row.push(
            data.to_string()
                .matches("tool call(s) had no result")
                .count() as u64,
        );
    }
    let log = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
    let repairs: Vec<_> = log
        .lines()
        .map(|line| serde_json::from_str::<Value>(line).unwrap())
        .filter(|e| e["kind"] == "tool_result_repair")
        .collect();
    row.push(repairs.len() as u64);
    row.push(repairs.iter().map(|e| e["added"].as_u64().unwrap()).sum());
    row.push(u64::from(dir.join("replayed").exists()));
    assert!(!dir.join("replayed").exists());
    row
}

#[test]
fn interrupted_batches_reuse_ids() {
    let mut rows = Vec::new();
    for api in [Responses, Chat, Messages] {
        for mask in 0..16 {
            rows.push(run(api, mask));
        }
    }
    observe("pairs.json", &rows);
}

// A retained turn must contain the native calls and all parallel results.
// Existing results are in reverse order and both turns reuse IDs a and b.
fn compact(api: Api, case: u64) -> Vec<u64> {
    let f = Fixture::new();
    let dir = f.home.path().join("task");
    let mask = if case < 4 { 3 | (case << 2) } else { 15 };
    let mut history = setup(&f, api, mask, true);
    if case == 4 {
        // The first batch contains a duplicate output. Summarizing would hide evidence of
        // the corrupt input, so the whole history must reach the main request.
        let at = history
            .iter()
            .position(|item| item.to_string().contains("batch-1"))
            .unwrap();
        history.insert(at, history[at - 1].clone());
    }
    fs::write(
        dir.join("transcript.json"),
        json!({"items":history}).to_string(),
    )
    .unwrap();
    let child = f
        .cmd(&[
            "--allow-bash",
            "--timeout-s",
            "5",
            "run-session",
            "task",
            "--json",
        ])
        .spawn()
        .unwrap();
    let mut summaries = Vec::new();
    let wire = loop {
        let mut req = f.request(api.path());
        let body = body(&mut req);
        if !body["tools"].as_array().unwrap().is_empty() {
            reply(req, 200, api.answer("ok"));
            break body;
        }
        assert!(summaries.len() < 2);
        summaries.push(body.to_string());
        reply(req, 200, api.answer("checkpoint"));
    };
    success(child);
    let originals = fs::read_dir(dir.join("log/outputs"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| {
            p.file_name()
                .unwrap()
                .to_string_lossy()
                .starts_with("compaction-")
        })
        .collect::<Vec<_>>();
    assert_eq!(
        originals.len(),
        usize::from(case < 4),
        "{api:?} case {case}"
    );
    let data = wire.to_string();
    let mut row = vec![
        api as u64,
        case,
        summaries.len() as u64,
        originals.len() as u64,
        data.matches("batch-0").count() as u64,
        data.matches("batch-1").count() as u64,
        data.matches("touch replayed").count() as u64,
        data.matches("saved-").count() as u64,
        data.matches("Interrupted").count() as u64,
    ];
    if case < 4 {
        assert_eq!(summaries.len(), 2);
        assert!(summaries[0].contains("batch-0") && !summaries[0].contains("batch-1"));
        assert!(summaries[1].contains("batch-1") && !summaries[1].contains("touch replayed"));
        let archive: Value = serde_json::from_slice(&fs::read(&originals[0]).unwrap()).unwrap();
        let prefix = archive["items"].as_array().unwrap();
        let cut = prefix
            .iter()
            .position(|item| item.to_string().contains("batch-1"))
            .unwrap()
            + 1;
        let tail = &prefix[cut..];
        let saved = f.read("task/transcript.json");
        assert_eq!(&saved["items"].as_array().unwrap()[1..=tail.len()], tail);
        row.extend(slots(prefix));
    } else {
        assert!(data.contains("batch-0") && data.contains("batch-1"));
    }
    assert!(!dir.join("replayed").exists());
    row
}

#[test]
fn compaction_keeps_native_tool_groups() {
    let mut rows = Vec::new();
    for api in [Responses, Chat, Messages] {
        for case in 0..5 {
            rows.push(compact(api, case));
        }
    }
    observe("toolGroups.json", &rows);
}

// Edit an in-flight request's history. There is no process restart between
// the edit and the continuation, so startup repair alone cannot cover it.
#[test]
fn mid_turn_edit_repairs_missing_results() {
    let mut rows = Vec::new();
    for api in [Responses, Chat, Messages] {
        let f = Fixture::new();
        let child = f.task(&[
            "--provider",
            api.provider(),
            "--model",
            "local",
            "--allow-bash",
            "--max-turns",
            "2",
        ]);
        let first = f.request(api.path());
        let dir = super::runtime::session(&f);
        let mut items = vec![json!({"role":"user","content":"batch-0"})];
        api.batch(&mut items, 0, 2);
        fs::write(
            dir.join("transcript.json"),
            json!({"items":items}).to_string(),
        )
        .unwrap();
        let mut partial = api.answer("partial answer");
        match api {
            Responses => {
                partial["status"] = json!("incomplete");
                partial["incomplete_details"] = json!({"reason":"max_output_tokens"});
            }
            Chat => partial["choices"][0]["finish_reason"] = json!("length"),
            Messages => partial["stop_reason"] = json!("max_tokens"),
        }
        reply(first, 200, partial);
        let mut req = f.request(api.path());
        let data = body(&mut req);
        let wire = data
            .get("input")
            .unwrap_or(&data["messages"])
            .as_array()
            .unwrap();
        let mut row = vec![api as u64];
        row.extend(slots(wire));
        row.push(
            data.to_string()
                .matches("tool call(s) had no result")
                .count() as u64,
        );
        reply(req, 200, api.answer("ok"));
        success(child);
        let saved: Value =
            serde_json::from_slice(&fs::read(dir.join("transcript.json")).unwrap()).unwrap();
        assert_eq!(slots(saved["items"].as_array().unwrap()), [2, 1]);
        assert!(!f.home.path().join("replayed").exists());
        rows.push(row);
    }
    observe("pairEdits.json", &rows);
}

// Two calls in one provider reply with the same ID must never execute.
// The completed request still has usage and must count against the cap.
#[test]
fn duplicate_calls_are_billed_without_execution() {
    let mut rows = Vec::new();
    for api in [Responses, Chat, Messages] {
        let f = Fixture::new();
        let mut items = Vec::new();
        api.batch(&mut items, 0, 0);
        let mut data = match api {
            Responses => {
                items[1]["call_id"] = json!("a");
                json!({"status":"completed","output":items})
            }
            Chat => {
                items[0]["tool_calls"][1]["id"] = json!("a");
                json!({"choices":[{"finish_reason":"tool_calls","message":items[0]}]})
            }
            Messages => {
                items[0]["content"][1]["id"] = json!("a");
                json!({"stop_reason":"tool_use","content":items[0]["content"]})
            }
        };
        data["usage"] = json!({"input_tokens":18,"output_tokens":2,"cost_usd":0.02});
        let child = f.task(&[
            "--provider",
            api.provider(),
            "--model",
            "unpriced-local",
            "--allow-bash",
            "--max-turns",
            "1",
        ]);
        reply(f.request(api.path()), 200, data);
        let result = child.wait_with_output().unwrap();
        assert!(!result.status.success());
        assert!(String::from_utf8_lossy(&result.stderr).contains("Duplicate tool call"));
        let dir = super::runtime::session(&f);
        let meta: Value =
            serde_json::from_slice(&fs::read(dir.join(".state/meta.json")).unwrap()).unwrap();
        assert_eq!(meta["model_calls"], 1, "{api:?}");
        let next = f
            .cmd(&[
                "-c",
                "-p",
                "continue",
                "--timeout-s",
                "2",
                "--max-cost-usd",
                "0.02",
            ])
            .output()
            .unwrap();
        assert!(String::from_utf8_lossy(&next.stderr).contains("cost limit"));
        let ran = f.home.path().join("replayed").exists();
        let sent = f.server.try_recv().unwrap().is_some();
        assert!(!ran && !sent);
        rows.push(vec![
            api as u64,
            meta["model_calls"].as_u64().unwrap(),
            meta["tool_calls"].as_u64().unwrap_or(0),
            (meta["cost_usd"].as_f64().unwrap() * 100.).round() as u64,
            ran.into(),
            sent.into(),
        ]);
    }
    observe("duplicateCalls.json", &rows);
}
