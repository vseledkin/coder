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

// Exercise actual checkpoint capture; the only legacy edit is removal of the
// optional billing object. Never manufacture a stamp, a charge or a transcript.
const BASIS_GATE: &str = "{ printf x >> entered; read -r release; } < basis-gate";

fn basis_model(v: &Value) -> u64 {
    match v.as_str().unwrap() {
        "temporary" => 1,
        "local" => 2,
        other => panic!("unexpected billing model {other}"),
    }
}

fn basis_micros(v: &Value) -> u64 {
    let dollars = v.as_f64().unwrap();
    let micros = (dollars * 1_000_000.0).round() as u64;
    assert_eq!(dollars, micros as f64 / 1_000_000.0);
    micros
}

fn basis_usage(cache: u64) -> Value {
    let mut usage = json!({"input_tokens":10000,"output_tokens":1000,
        "input_tokens_details":{"cache_write_tokens":1000}});
    if cache != 2 {
        usage["input_tokens_details"]["cached_tokens"] = json!(if cache == 0 { 5000 } else { 0 });
    }
    usage
}

fn basis_wait(mut child: std::process::Child) -> String {
    use wait_timeout::ChildExt;
    if child
        .wait_timeout(std::time::Duration::from_secs(12))
        .unwrap()
        .is_none()
    {
        let _ = child.kill();
        let _ = child.wait();
        panic!("stalled basis child or unexpected request");
    }
    success(child)
}

fn basis_post(f: &Fixture, wire: &mut Vec<Value>) -> tiny_http::Request {
    let mut req = f.request(Responses.path());
    assert_eq!(req.method(), &tiny_http::Method::Post);
    assert!(super::header(&req, "Authorization").is_none());
    let id = uuid::Uuid::parse_str(super::header(&req, "session_id").unwrap()).unwrap();
    let packet = body(&mut req);
    assert_eq!(packet["prompt_cache_key"], id.simple().to_string());
    assert_eq!(packet["stream"], false);
    if wire.is_empty() {
        assert_eq!(packet["model"], "temporary");
        assert_eq!(packet["tools"].as_array().unwrap().len(), 1);
        assert_eq!(packet["tools"][0]["name"], "bash");
    } else {
        assert_eq!(wire.len(), 1);
        assert_eq!(packet["model"], "local");
        assert_eq!(packet["tools"], json!([]));
        assert_eq!(packet["prompt_cache_key"], wire[0]["prompt_cache_key"]);
    }
    wire.push(packet);
    req
}

fn basis_interrupt(f: &Fixture, wire: &mut Vec<Value>, cache: u64) {
    use nix::{sys::stat::Mode, unistd::mkfifo};
    use std::{
        os::unix::{fs::OpenOptionsExt, process::ExitStatusExt},
        time::{Duration, Instant},
    };
    let root = f.home.path();
    fs::write(
        root.join("config.json"),
        json!({"provider":Responses.provider(),"model":"temporary",
        "api_base":f.base,"auth":"none","stream":false,"session_titles":"off",
        "project_instructions":false,"mid_turn_steering":false,"status_line":false,
        "request_max_retries":0,"stream_max_retries":0,"unbounded_connection_retries":false,
        "pricing_per_token":{"per_million":[10,2,12,30]}})
        .to_string(),
    )
    .unwrap();
    let mut child = f
        .cmd(&[
            "--context-policy",
            "full",
            "--allow-bash",
            "-p",
            "start billing",
        ])
        .spawn()
        .unwrap();
    let req = basis_post(f, wire);
    // The shell opens its read end before writing the marker. Keep a writer
    // open with no data until the CLI has died; no timed command race.
    let gate = root.join("basis-gate");
    mkfifo(&gate, Mode::S_IRUSR | Mode::S_IWUSR).unwrap();
    let reader = fs::OpenOptions::new()
        .read(true)
        .custom_flags(nix::libc::O_NONBLOCK)
        .open(&gate)
        .unwrap();
    let writer = fs::OpenOptions::new()
        .write(true)
        .custom_flags(nix::libc::O_NONBLOCK)
        .open(&gate)
        .unwrap();
    let mut response = super::bash(BASIS_GATE);
    response["usage"] = basis_usage(cache);
    reply(req, 200, response);
    let start = Instant::now();
    while !fs::metadata(root.join("entered")).is_ok_and(|m| m.len() > 0) {
        assert!(
            child.try_wait().unwrap().is_none(),
            "CLI exited before entering command"
        );
        if start.elapsed() > Duration::from_secs(12) {
            let _ = child.kill();
            let _ = child.wait();
            panic!("shell never reached the gate");
        }
        std::thread::sleep(Duration::from_millis(10));
    }
    child.kill().unwrap();
    assert_eq!(child.wait().unwrap().signal(), Some(nix::libc::SIGKILL));
    drop(writer);
    drop(reader);
    fs::remove_file(gate).unwrap();
    assert!(f.server.try_recv().unwrap().is_none());
}

struct BasisTrial {
    case: u64,
    keep: bool,
    cache: u64,
    early: bool,
    f: Fixture,
    dir: std::path::PathBuf,
    pending: Value,
    wire: Vec<Value>,
    log: Vec<Value>,
    items: Vec<Value>,
    rows: Vec<Vec<u64>>,
}

impl BasisTrial {
    fn read(&self, path: &str) -> Value {
        serde_json::from_slice(&fs::read(self.dir.join(path)).unwrap()).unwrap()
    }

    fn start(case: u64, keep: bool, cache: u64, early: bool) -> Self {
        let f = Fixture::new();
        let mut wire = Vec::new();
        basis_interrupt(&f, &mut wire, cache);
        let dir = super::runtime::session(&f);
        let mut trial = Self {
            case,
            keep,
            cache,
            early,
            f,
            dir,
            pending: Value::Null,
            wire,
            log: Vec::new(),
            items: Vec::new(),
            rows: Vec::new(),
        };
        let path = trial.dir.join(".state/pending.json");
        let raw = fs::read(&path).unwrap();
        let mut p: Value = serde_json::from_slice(&raw).unwrap();
        let meta = trial.read(".state/meta.json");
        assert_eq!(p["generation"], meta["generation"]);
        assert_eq!(p["usage"], basis_usage(cache));
        assert_eq!(p["tool_calls"], 0);
        assert_eq!(p["bash_calls"], 0);
        assert!(p["stamp"]["id"].as_str().is_some_and(|s| !s.is_empty()));
        assert!(p["stamp"]["ts"].is_number());
        assert_eq!(p["tail"].as_array().unwrap().len(), 2);
        assert_eq!(p["tail"][0], super::bash(BASIS_GATE)["output"][0]);
        assert_eq!(
            p["tail"][1],
            json!({"type":"function_call_output","call_id":"edit",
            "output":"[harness] Interrupted before a result was recorded. Check side effects before retrying."})
        );
        let mut config = trial.read("config.json");
        let origin = &p["billing"];
        assert_eq!(origin["provider"], Responses.provider());
        assert_eq!(origin["model"], "temporary");
        assert_eq!(origin["auth"], "none");
        assert_eq!(origin["fallback"], false);
        assert_eq!(origin["pricing"], json!({"per_million":[10,2,12,30]}));
        assert_eq!(origin["window"], meta["context_window"]);
        assert_eq!(config["model"], origin["model"]);
        assert_eq!(config["pricing_per_token"], origin["pricing"]);
        // Explicit offline preference change, NOT a model-switch transaction.
        config["model"] = json!("local");
        config["pricing_per_token"] = json!({"per_million":[20,5,27,40]});
        fs::write(trial.dir.join("config.json"), config.to_string()).unwrap();
        if keep {
            assert_eq!(fs::read(&path).unwrap(), raw);
        } else {
            p.as_object_mut().unwrap().remove("billing").unwrap();
            fs::write(&path, p.to_string()).unwrap();
        }
        trial.pending = p;
        trial.sample(0);
        trial
    }

    fn opens(&mut self) {
        for stage in [1, 2] {
            let before = self.read(".state/meta.json");
            let old = self.log.len();
            let id = self.dir.file_name().unwrap().to_str().unwrap();
            basis_wait(self.f.cmd(&["--plain", "--resume", id]).spawn().unwrap());
            self.sample(stage);
            if !self.early || stage == 2 {
                assert_eq!(self.read(".state/meta.json"), before);
                assert_eq!(self.log.len(), old + 1);
                assert_eq!(self.log[old]["type"], "session");
            }
        }
    }

    fn follow(&mut self) {
        let id = self.dir.file_name().unwrap().to_str().unwrap();
        let child = self
            .f
            .cmd(&["--resume", id, "-p", "continue billing"])
            .spawn()
            .unwrap();
        let req = basis_post(&self.f, &mut self.wire);
        self.sample(3);
        let mut answer = text("charged");
        answer["usage"] = json!({"input_tokens":2000,"output_tokens":100,
            "input_tokens_details":{"cached_tokens":800,"cache_write_tokens":200}});
        reply(req, 200, answer);
        assert_eq!(basis_wait(child), "charged\n");
        self.sample(4);
    }

    // Compare published usage deltas and stored cumulative totals separately.
    // Reads and ordinary writes are already included in total input.
    fn sample(&mut self, stage: u64) {
        let recovered = stage != 0;
        let submitted = stage >= 3 || (recovered && !self.early);
        let settled = submitted && stage != 3;
        let quiet = if stage < 3 {
            stage
        } else {
            2 * u64::from(self.early)
        };
        let first = u64::from(recovered);
        let second = u64::from(settled);
        let dir = &self.dir;
        assert_eq!(super::runtime::session(&self.f), *dir);
        assert_eq!(fs::read_dir(dir.parent().unwrap()).unwrap().count(), 1);
        assert_eq!(fs::read(self.f.home.path().join("entered")).unwrap(), b"x");
        assert!(self.f.server.try_recv().unwrap().is_none());
        assert_eq!(self.wire.len(), 1 + usize::from(submitted));
        let config = self.read("config.json");
        assert_eq!(config["model"], "local");
        assert_eq!(
            config["pricing_per_token"],
            json!({"per_million":[20,5,27,40]})
        );
        let meta = self.read(".state/meta.json");
        let number = |k: &str| meta[k].as_u64().unwrap();
        assert_eq!(meta["session_id"], self.wire[0]["prompt_cache_key"]);
        let present = dir.join(".state/pending.json").try_exists().unwrap();
        assert_eq!(present, !recovered);
        if present {
            assert_eq!(self.read(".state/pending.json"), self.pending);
            assert_eq!(self.pending.get("billing").is_some(), self.keep);
        }
        assert!(meta["billing_receipt"].is_null());
        // The command entered, but its blocked result never advanced either
        // counter. Recovery must not manufacture a tool end or a shell exit.
        assert_eq!(number("tool_calls"), 0);
        assert_eq!(number("bash_calls"), 0);
        assert_eq!(
            number("generation"),
            self.pending["generation"].as_u64().unwrap() + first + u64::from(submitted) + second
        );
        let items = self.read("transcript.json")["items"]
            .as_array()
            .unwrap()
            .clone();
        assert!(items.starts_with(&self.items));
        assert_eq!(
            items.len(),
            1 + 2 * usize::from(recovered) + usize::from(submitted) + usize::from(settled)
        );
        assert_eq!(items[0]["role"], "user");
        assert_eq!(self.wire[0]["input"], json!([items[0]]));
        if recovered {
            assert_eq!(
                &items[1..3],
                self.pending["tail"].as_array().unwrap().as_slice()
            );
        }
        if submitted {
            assert_eq!(items[3]["role"], "user");
            assert_eq!(items[3]["content"][0]["text"], "continue billing");
            assert_eq!(
                self.wire[1]["input"].as_array().unwrap().as_slice(),
                &items[..4]
            );
        }
        if settled {
            assert_eq!(items[4]["role"], "assistant");
            assert_eq!(items[4]["content"][0]["text"], "charged");
        }
        let log: Vec<Value> = fs::read_to_string(dir.join("log/journal.jsonl"))
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        assert!(log.starts_with(&self.log));
        let mut order = vec!["session", "user", "model_call", "tool_start"];
        if recovered {
            order.extend(["session", "usage", "recovery"]);
        }
        if self.early && submitted {
            order.extend(["session", "session"]);
        } else if self.early && stage == 2 {
            order.push("session");
        }
        if submitted {
            order.extend(["user", "model_call"]);
        }
        if settled {
            order.extend(["assistant", "usage", "result"]);
        }
        if !self.early {
            order.extend(std::iter::repeat_n("session", quiet as usize));
        }
        let kinds: Vec<_> = log.iter().map(|e| e["type"].as_str().unwrap()).collect();
        assert_eq!(kinds, order, "case={} stage={stage}", self.case);
        let count = |kind: &str| kinds.iter().filter(|&&k| k == kind).count() as u64;
        assert_eq!(count("session"), 1 + quiet + u64::from(submitted));
        let record = self.read("session.json");
        assert_eq!(record["id"], dir.file_name().unwrap().to_str().unwrap());
        for (i, e) in log.iter().filter(|v| v["type"] == "session").enumerate() {
            assert_eq!(e["id"], record["id"]);
            assert_eq!(e["resumed"], i != 0);
        }
        for (i, e) in log.iter().filter(|v| v["type"] == "model_call").enumerate() {
            assert_eq!(e["kind"], "request_start");
            assert_eq!(e["model"], self.wire[i]["model"]);
            assert_eq!(e["turn"], i + 1);
        }
        assert_eq!(log[3]["name"], "bash");
        assert_eq!(log[3]["call_id"], self.pending["tail"][0]["call_id"]);
        assert_eq!(log[3]["args"], self.pending["tail"][0]["arguments"]);
        if recovered {
            assert_eq!(log[6]["reason"], "interrupted tool call");
        }
        let usage: Vec<_> = log.iter().filter(|e| e["type"] == "usage").collect();
        assert_eq!(usage.len() as u64, first + second);
        let stamp = &self.pending["stamp"];
        let identity = |id: &Value| -> u64 {
            if id.is_null() {
                return 0;
            }
            assert!(id.as_str().is_some_and(|s| !s.is_empty()));
            if id == &stamp["id"] { 1 } else { 2 }
        };
        let reads = if self.cache == 0 { 5000 } else { 0 };
        let recovered_cost = match (self.keep, self.cache == 0) {
            (true, true) => 92_000,
            (true, false) => 132_000,
            (false, true) => 172_000,
            (false, false) => 247_000,
        };
        let mut sequence = 0;
        let mut latest = [0; 8];
        for (i, &e) in usage.iter().enumerate() {
            assert_eq!(e["kind"], "model_call");
            assert_eq!(e["turn"], i + 1);
            assert_eq!(e["usage_complete"], true);
            assert_eq!(e["cost_known"], true);
            assert!(e.get("provider_cost_usd").is_none() && e["purpose"].is_null());
            let id = identity(&e["billing_id"]);
            assert_eq!(id, i as u64 + 1);
            sequence = sequence * 10 + id;
            let value = |k: &str| e[k].as_u64().unwrap();
            latest = [
                basis_model(&e["request_model"]),
                basis_model(&e["model"]),
                e["cache_measured"].as_bool().unwrap().into(),
                value("input_tokens"),
                value("cached_tokens"),
                value("cache_write_tokens"),
                value("output_tokens"),
                basis_micros(&e["cost_usd"]),
            ];
            if i == 0 {
                assert_eq!(e["ts"], stamp["ts"]);
                assert!(e.get("request").is_none());
                let model = if self.keep { 1 } else { 2 };
                assert_eq!(
                    latest,
                    [
                        model,
                        model,
                        u64::from(self.cache != 2),
                        10000,
                        reads,
                        1000,
                        1000,
                        recovered_cost
                    ]
                );
            } else {
                assert_eq!(e["request"], 2);
                assert_eq!(latest, [2, 2, 1, 2000, 800, 200, 100, 33_400]);
            }
        }
        if let Some(last) = usage.last() {
            assert_eq!(meta["last_billing_id"], last["billing_id"]);
        } else {
            assert!(meta["last_billing_id"].is_null());
        }
        let scope = &meta["economics_scope"];
        assert_eq!(scope[0], Responses.provider());
        assert_eq!(scope[1], if recovered { "local" } else { "temporary" });
        let econ = &meta["economics"];
        assert_eq!(econ["calls"], meta["model_calls"]);
        assert_eq!(econ["input"], meta["input_tokens"]);
        assert_eq!(econ["read"], meta["cached_tokens"]);
        let totals = [
            number("turn"),
            number("model_calls"),
            number("input_tokens"),
            number("cached_tokens"),
            number("cache_write_tokens"),
            number("output_tokens"),
            econ["missing"].as_u64().unwrap(),
            meta["usage_complete"].as_bool().unwrap().into(),
            meta["cost_known"].as_bool().unwrap().into(),
            basis_micros(&meta["cost_usd"]),
        ];
        assert_eq!(
            totals,
            [
                first + second,
                first + second,
                10000 * first + 2000 * second,
                reads * first + 800 * second,
                1000 * first + 200 * second,
                1000 * first + 100 * second,
                10000 * first * u64::from(self.cache == 2),
                1,
                1,
                recovered_cost * first + 33_400 * second
            ]
        );
        if settled {
            let result = log.iter().find(|e| e["type"] == "result").unwrap();
            assert_eq!(result["session"], record["id"]);
            assert_eq!(result["model"], "local");
            assert_eq!(result["status"], "replied");
            for k in [
                "model_calls",
                "cost_usd",
                "input_tokens",
                "output_tokens",
                "cached_tokens",
                "cache_write_tokens",
                "economics_scope",
            ] {
                assert_eq!(result["usage"][k], meta[k]);
            }
        }
        let mut row = vec![
            self.case,
            self.pending.get("billing").is_some().into(),
            self.cache,
            self.early.into(),
            stage,
            self.wire.len() as u64,
            present.into(),
            count("session"),
            count("recovery"),
            count("model_call"),
            count("usage"),
            sequence,
            identity(&meta["last_billing_id"]),
            (!meta["billing_receipt"].is_null()).into(),
            basis_model(&config["model"]),
            basis_model(&scope[1]),
        ];
        row.extend(totals);
        row.extend(latest);
        assert_eq!(row.len(), 34);
        self.rows.push(row);
        self.items = items;
        self.log = log;
    }
}

#[test]
fn pending_billing_basis() {
    let mut rows = Vec::new();
    for (case, keep, cache, early) in [
        (0, true, 0, false),
        (1, true, 1, false),
        (2, true, 2, false),
        (3, false, 0, false),
        (4, false, 1, false),
        (5, false, 2, false),
        (6, true, 0, true),
        (7, true, 2, true),
    ] {
        let mut trial = BasisTrial::start(case, keep, cache, early);
        if early {
            trial.opens();
        }
        trial.follow();
        if !early {
            trial.opens();
        }
        assert_eq!(trial.rows.len(), 5);
        rows.extend(trial.rows);
    }
    assert_eq!(rows.len(), 40);
    observe("pendingBillingBasis.json", &rows);
}
