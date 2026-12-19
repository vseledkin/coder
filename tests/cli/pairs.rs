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

    fn tool_reply(self, items: Vec<Value>) -> Value {
        match self {
            Responses => json!({"status":"completed","output":items}),
            Chat => json!({"choices":[{"finish_reason":"tool_calls","message":items[0]}]}),
            Messages => json!({"stop_reason":"tool_use","content":items[0]["content"]}),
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
        match api {
            Responses => items[1]["call_id"] = json!("a"),
            Chat => items[0]["tool_calls"][1]["id"] = json!("a"),
            Messages => items[0]["content"][1]["id"] = json!("a"),
        }
        let mut data = api.tool_reply(items);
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

fn interrupt_second_command(api: Api) -> Fixture {
    use std::time::{Duration, Instant};
    let f = Fixture::new();
    let mut child = f.task(&[
        "--allow-bash",
        "--provider",
        api.provider(),
        "--model",
        "local",
    ]);
    let mut items = Vec::new();
    api.batch(&mut items, 0, 0);
    // The previous reply accounts for a non-shell result. This makes
    // the tool count different from the Bash count.
    let mut prior = items.clone();
    match api {
        Responses => {
            prior.truncate(1);
            prior[0]["name"] = json!("unknown");
            prior[0]["call_id"] = json!("prior");
        }
        Chat => {
            let calls = &mut prior[0]["tool_calls"];
            calls.as_array_mut().unwrap().truncate(1);
            calls[0]["function"]["name"] = json!("unknown");
            calls[0]["id"] = json!("prior");
        }
        Messages => {
            let calls = &mut prior[0]["content"];
            calls.as_array_mut().unwrap().truncate(1);
            calls[0]["name"] = json!("unknown");
            calls[0]["id"] = json!("prior");
        }
    }
    reply(f.request(api.path()), 200, api.tool_reply(prior));
    for (i, command) in [
        "printf x >> done; printf saved-first",
        "printf x >> once; sleep 1",
    ]
    .into_iter()
    .enumerate()
    {
        let args = json!({"command":command});
        match api {
            Responses => items[i]["arguments"] = json!(args.to_string()),
            Chat => items[0]["tool_calls"][i]["function"]["arguments"] = json!(args.to_string()),
            Messages => items[0]["content"][i]["input"] = args,
        }
    }
    reply(f.request(api.path()), 200, api.tool_reply(items));
    let start = Instant::now();
    let once = f.home.path().join("once");
    while !fs::metadata(&once).is_ok_and(|m| m.len() > 0) {
        assert!(start.elapsed() < Duration::from_secs(4), "{api:?}");
        std::thread::sleep(Duration::from_millis(10));
    }
    child.kill().unwrap();
    child.wait().unwrap();
    f
}

fn recovered_results(api: Api, b: &Value) -> u64 {
    let input = b.get("input").unwrap_or(&b["messages"]).as_array().unwrap();
    let results: Vec<_> = input
        .iter()
        .flat_map(|item| match api {
            Responses if item["type"] == "function_call_output" => vec![&item["output"]],
            Chat if item["role"] == "tool" => vec![&item["content"]],
            Messages => item["content"]
                .as_array()
                .into_iter()
                .flatten()
                .filter(|block| block["type"] == "tool_result")
                .map(|block| {
                    assert_eq!(block["is_error"] == true, block["tool_use_id"] == "b");
                    &block["content"]
                })
                .collect(),
            _ => vec![],
        })
        .collect();
    assert_eq!(results.len(), 3);
    assert!(results[1].to_string().contains("saved-first"));
    assert!(results[2].to_string().contains("Interrupted"));
    results
        .iter()
        .filter(|r| r.to_string().contains("Interrupted"))
        .count() as u64
}

// A process dies inside the second command. Both the fork and its parent
// must recover the completed prefix, including the counters, exactly once.
#[test]
fn crash_during_bash_recovers_call_without_executing_it_twice() {
    let mut rows = Vec::new();
    for api in [Responses, Chat, Messages] {
        let f = interrupt_second_command(api);
        let once = f.home.path().join("once");
        let parent = super::runtime::session(&f);
        let pending = parent.join(".state/pending.json");
        let snapshot = fs::read(&pending).unwrap();
        for attempt in 0..4 {
            let children = || {
                fs::read_dir(parent.parent().unwrap())
                    .unwrap()
                    .map(|e| e.unwrap().path())
                    .collect::<Vec<_>>()
            };
            let before = children();
            if attempt == 0 {
                let mut checkpoint: Value = serde_json::from_slice(&snapshot).unwrap();
                // A legacy fork can recover the results, but cannot infer
                // which ones ran a shell from provider-specific output text.
                checkpoint.as_object_mut().unwrap().remove("tool_calls");
                checkpoint.as_object_mut().unwrap().remove("bash_calls");
                fs::write(&pending, checkpoint.to_string()).unwrap();
            } else if attempt == 1 {
                fs::write(&pending, &snapshot).unwrap();
            }
            let original = fs::read(&pending).ok();
            let mut cmd = f.cmd(&[
                "--resume",
                parent.file_name().unwrap().to_str().unwrap(),
                "-p",
                "recover",
            ]);
            if attempt < 2 {
                cmd.arg("--fork");
            } else if attempt == 3 {
                // Simulate a crash between commit and removing a stale checkpoint.
                let mut stale: Value = serde_json::from_slice(&snapshot).unwrap();
                stale["tool_calls"] = json!(91);
                stale["bash_calls"] = json!(70);
                fs::write(&pending, stale.to_string()).unwrap();
            }
            let child = cmd.spawn().unwrap();
            let mut req = f.request(api.path());
            let b = body(&mut req);
            reply(req, 200, api.answer("recovered"));
            success(child);
            let dir = if attempt < 2 {
                assert_eq!(fs::read(&pending).ok(), original);
                children()
                    .into_iter()
                    .find(|p| !before.contains(p))
                    .unwrap()
            } else {
                parent.clone()
            };
            assert!(!dir.join(".state/pending.json").exists());
            let meta: Value =
                serde_json::from_slice(&fs::read(dir.join(".state/meta.json")).unwrap()).unwrap();
            assert!(b["tools"].is_null() || b["tools"] == json!([]));
            assert_eq!(fs::read(&once).unwrap(), b"x");
            assert_eq!(fs::read(f.home.path().join("done")).unwrap(), b"x");
            assert_eq!(
                meta["tool_calls"],
                if attempt == 0 { 1 } else { 2 },
                "{api:?} attempt {attempt}"
            );
            assert_eq!(meta["bash_calls"], u64::from(attempt > 0));
            rows.push(vec![
                api as u64,
                attempt,
                b["tools"].as_array().map_or(0, Vec::len) as u64,
                recovered_results(api, &b),
                fs::metadata(&once).unwrap().len(),
                meta["tool_calls"].as_u64().unwrap(),
                meta["bash_calls"].as_u64().unwrap(),
                meta["model_calls"].as_u64().unwrap(),
            ]);
        }
    }
    observe("recovery.json", &rows);
}

// The same saved prefix can be consumed first by an editor or by a
// standalone task. The second interface must observe the commit too.
#[test]
fn interrupted_batch_moves_between_editor_and_standalone() {
    let mut rows = Vec::new();
    for api in [Responses, Chat, Messages] {
        for first_editor in [false, true] {
            let f = interrupt_second_command(api);
            let dir = super::runtime::session(&f);
            let sid = dir.file_name().unwrap().to_str().unwrap();
            let config = dir.join("config.json");
            let mut settings: Value = serde_json::from_slice(&fs::read(&config).unwrap()).unwrap();
            settings["workdir"] = json!(f.home.path());
            fs::write(config, settings.to_string()).unwrap();
            let mut row = vec![api as u64, first_editor.into()];
            for editor in [first_editor, !first_editor] {
                let data = if editor {
                    let mut p = super::acp::Peer::start(f.cmd(&[
                        "acp",
                        "--allow-bash",
                        "--api-base",
                        &f.base,
                    ]));
                    p.send(
                        2,
                        "session/load",
                        json!({"cwd":f.home.path(),"mcpServers":[],"sessionId":sid}),
                    );
                    let loaded = p.until(2);
                    assert_eq!(loaded["result"], json!({}), "{api:?} {loaded}");
                    let updates: Vec<_> = p
                        .events
                        .iter()
                        .filter(|e| e["sessionUpdate"] == "tool_call_update")
                        .collect();
                    let status: Vec<_> = updates
                        .iter()
                        .map(|e| e["status"].as_str().unwrap())
                        .collect();
                    assert_eq!(status, ["failed", "completed", "failed"]);
                    assert!(updates[1].to_string().contains("saved-first"));
                    row.extend(status.into_iter().map(|s| u64::from(s == "completed")));
                    p.send(
                        3,
                        "session/prompt",
                        json!({"sessionId":sid,"prompt":[{"type":"text","text":"editor"}]}),
                    );
                    let mut req = f.request(api.path());
                    let data = body(&mut req);
                    reply(req, 200, api.answer("answer"));
                    assert_eq!(p.until(3)["result"]["stopReason"], "end_turn");
                    data
                } else {
                    let child = f
                        .cmd(&[
                            "--allow-bash",
                            "run-session",
                            dir.to_str().unwrap(),
                            "--json",
                        ])
                        .spawn()
                        .unwrap();
                    let mut req = f.request(api.path());
                    let data = body(&mut req);
                    reply(req, 200, api.answer("answer"));
                    success(child);
                    data
                };
                assert!(!dir.join(".state/pending.json").exists());
                let meta: Value =
                    serde_json::from_slice(&fs::read(dir.join(".state/meta.json")).unwrap())
                        .unwrap();
                row.extend([
                    recovered_results(api, &data),
                    meta["model_calls"].as_u64().unwrap(),
                    meta["tool_calls"].as_u64().unwrap(),
                    meta["bash_calls"].as_u64().unwrap(),
                ]);
            }
            for file in ["done", "once"] {
                let bytes = fs::read(f.home.path().join(file)).unwrap();
                assert_eq!(bytes, b"x");
                row.push(bytes.len() as u64);
            }
            rows.push(row);
        }
    }
    observe("handoff.json", &rows);
}

#[test]
fn pending_usage_keeps_its_original_model_and_rates() {
    let f = interrupt_second_command(Responses);
    let dir = super::runtime::session(&f);
    let path = dir.join(".state/pending.json");
    let mut pending: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    // A pending response from a one-run model must not be repriced by
    // the saved model when the tool is recovered before launch overrides.
    assert_eq!(pending["billing"]["model"], "local");
    pending["billing"]["model"] = json!("temporary");
    pending["billing"]["pricing"] = json!({"per_million":[10,2,12,30]});
    pending["usage"] = json!({"input_tokens":10000,"output_tokens":1000,"input_tokens_details":{"cached_tokens":5000}});
    fs::write(path, pending.to_string()).unwrap();
    let child = f.cmd(&["-c", "-p", "continue"]).spawn().unwrap();
    reply(f.request("/responses"), 200, text("done"));
    success(child);
    let events: Vec<Value> = fs::read_to_string(dir.join("log/journal.jsonl"))
        .unwrap()
        .lines()
        .filter_map(|line| serde_json::from_str::<Value>(line).ok())
        .filter(|e| e["type"] == "usage")
        .collect();
    assert_eq!(events[1]["request_model"], "temporary");
    assert_eq!(events[1]["cost_usd"], 0.09);
    assert_eq!(events[2]["request_model"], "local");
}
