//! Startup failures must leave a runnable task and must respect the owner.

// Rust guideline compliant 2026-08-12

use super::{Fixture, body, design::observe, reply, success, text};
use serde_json::{Value, json};
use std::{fs, os::unix::fs::PermissionsExt};

#[test]
fn invalid_limits_record_one_failure_and_recover_the_first_task() {
    let mut rows = Vec::new();
    for structured in [false, true] {
        let f = Fixture::new();
        let dir = f.home.path().join("task");
        let state = dir.join(".state");
        fs::create_dir_all(&state).unwrap();
        let config = dir.join("config.json");
        let meta = state.join("meta.json");
        let diagnostic = state.join("last_error.txt");
        let transcript = dir.join("transcript.json");
        fs::write(dir.join("task.md"), "distinctive first task").unwrap();
        let set_limit = |limit: Value| {
            fs::write(
                &config,
                json!({"model":"custom","api_base":f.base,"workdir":"work","max_turns":limit})
                    .to_string(),
            )
            .unwrap();
        };
        let run = || {
            let mut cmd = f.cmd(&["run-session", "task"]);
            if structured {
                cmd.arg("--json");
            }
            cmd
        };
        let lock = fs::File::create(state.join("session.lock")).unwrap();
        lock.lock().unwrap();
        set_limit(json!({"private-invalid-value":true}));
        for (phase, expected) in [(0, 2), (1, 1), (2, 1), (3, 0), (4, 1)] {
            if phase == 1 {
                lock.unlock().unwrap();
            }
            if phase == 3 {
                set_limit(json!(" 2 "));
            }
            if phase == 4 {
                set_limit(json!(-1));
            }
            let before = fs::read(&transcript).ok();
            let child = run().spawn().unwrap();
            if expected == 0 {
                let mut req = f.request("/responses");
                let data = body(&mut req);
                assert_eq!(data["input"].as_array().unwrap().len(), 1);
                assert_eq!(
                    data["input"][0]["content"][0]["text"],
                    "distinctive first task"
                );
                let mut result = text("recovered");
                result["usage"] = json!({"input_tokens":27,"output_tokens":5});
                reply(req, 200, result);
            }
            let out = child.wait_with_output().unwrap();
            assert_eq!(out.status.code(), Some(expected), "{phase}: {out:?}");
            assert!(f.server.try_recv().unwrap().is_none());
            if structured {
                let events = String::from_utf8(out.stdout)
                    .unwrap()
                    .lines()
                    .map(|line| serde_json::from_str::<Value>(line).unwrap())
                    .collect::<Vec<_>>();
                assert_eq!(events.iter().filter(|e| e["type"] == "result").count(), 1);
                assert_eq!(
                    events.last().unwrap()["status"],
                    if expected == 0 { "done" } else { "error" }
                );
            }
            if expected != 0 {
                assert_eq!(fs::read(&transcript).ok(), before);
                let message = String::from_utf8(out.stderr).unwrap();
                assert!(message.contains(if phase == 0 {
                    "already in use"
                } else {
                    "max_turns"
                }));
                assert!(!message.contains("private-invalid-value"));
            }
            let crashes = if phase == 0 {
                assert!(!meta.exists() && !diagnostic.exists());
                0
            } else {
                let saved = f.read("task/.state/meta.json");
                assert_eq!(
                    saved["status"],
                    if expected == 0 { "done" } else { "error" }
                );
                if phase >= 3 {
                    assert_eq!(saved["model_calls"], 1);
                    assert_eq!(saved["input_tokens"], 27);
                }
                assert_eq!(
                    diagnostic.metadata().unwrap().permissions().mode() & 0o777,
                    0o600
                );
                let message = fs::read_to_string(&diagnostic).unwrap();
                assert!(
                    message.contains("max_turns") && !message.contains("private-invalid-value")
                );
                saved["crashes"].as_u64().unwrap()
            };
            assert_eq!(crashes, [0, 1, 2, 2, 3][phase]);
            rows.push(vec![
                structured as u64,
                phase as u64,
                out.status.code().unwrap() as u64,
                crashes,
                diagnostic.exists() as u64,
                transcript.exists() as u64,
            ]);
        }
    }
    observe("taskStart.json", &rows);
}

#[test]
fn busy_task_precedes_invalid_config_and_missing_task_can_be_retried() {
    let f = Fixture::new();
    let dir = f.home.path().join("task");
    let state = dir.join(".state");
    fs::create_dir_all(&state).unwrap();
    let lock = fs::File::create(state.join("session.lock")).unwrap();
    lock.lock().unwrap();
    for file in ["config.json", "task/config.json"] {
        let invalid = f.home.path().join(file);
        fs::write(&invalid, "{secret").unwrap();
        let out = f.cmd(&["run-session", "task", "--json"]).output().unwrap();
        assert_eq!(out.status.code(), Some(2));
        let msg: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert!(msg["summary"].as_str().unwrap().contains("already in use"));
        assert!(!state.join("last_error.txt").exists());
        fs::remove_file(invalid).unwrap();
    }
    lock.unlock().unwrap();
    fs::write(
        dir.join("config.json"),
        json!({"model":"custom","api_base":f.base,"workdir":"work"}).to_string(),
    )
    .unwrap();
    let missing = f.cmd(&["run-session", "task", "--json"]).output().unwrap();
    assert_eq!(missing.status.code(), Some(1));
    assert!(
        fs::read_to_string(state.join("last_error.txt"))
            .unwrap()
            .contains("task.md")
    );
    assert!(!dir.join("transcript.json").exists());
    fs::write(dir.join("task.md"), "ready now").unwrap();
    let child = f.cmd(&["run-session", "task"]).spawn().unwrap();
    let mut req = f.request("/responses");
    assert_eq!(
        body(&mut req)["input"][0]["content"][0]["text"],
        "ready now"
    );
    reply(req, 200, text("ok"));
    success(child);
}

fn task_with_result() -> Fixture {
    let f = Fixture::new();
    let dir = f.home.path().join("task");
    fs::create_dir_all(&dir).unwrap();
    fs::write(
        dir.join("config.json"),
        json!({"model":"custom","api_base":f.base,"workdir":"work","status_line":false})
            .to_string(),
    )
    .unwrap();
    fs::write(
        dir.join("transcript.json"),
        json!({"items":[
            {"type":"message","role":"user","content":[{"type":"input_text","text":"x".repeat(4000)}]},
            {"type":"function_call","call_id":"view","name":"bash","arguments":"{}"},
            {"type":"function_call_output","call_id":"view","output":[{"type":"input_text","text":"caption"}]}
        ]}).to_string()
    ).unwrap();
    f
}

fn transcript_edit(log: &str) -> Value {
    log.lines()
        .map(|line| serde_json::from_str::<Value>(line).unwrap())
        .find(|event| event["type"] == "context_edit")
        .expect("missing context edit")
}

#[test]
fn standalone_edits_chain_image_estimates_across_restarts() {
    let f = task_with_result();
    let transcript = f.home.path().join("task/transcript.json");
    let run = || f.cmd(&["run-session", "task", "--json"]).spawn().unwrap();
    let child = run();
    let req = f.request("/responses");
    let mut edited = f.read("task/transcript.json");
    let output = edited["items"][2]["output"].as_array_mut().unwrap();
    let image = json!({"type":"input_image","image_url":format!("data:image/png;base64,{}", "A".repeat(1_000_000))});
    output.extend([image.clone(), image]);
    fs::write(&transcript, edited.to_string()).unwrap();
    let mut answer = text("observed");
    answer["usage"] = json!({"input_tokens":10000,"output_tokens":1});
    reply(req, 200, answer);
    let log = success(child);
    assert!(log.len() < 20_000);
    let first = transcript_edit(&log);
    assert_eq!(first["images_before"], 0);
    assert_eq!(first["images_after"], 2);
    assert_eq!(first["tokens_before"], 10000);
    assert!((12350..=13650).contains(&first["tokens_after_est"].as_u64().unwrap()));
    let meta = f.read("task/.state/meta.json");
    assert_eq!(meta["input_tokens"], 10000);
    assert_eq!(meta["last_context_tokens"], 10000);
    assert!(meta.to_string().len() < 20_000);

    // Remove both images from the pending edit, retaining the completed turn.
    let mut edited = f.read("task/transcript.json");
    edited["items"][2]["output"]
        .as_array_mut()
        .unwrap()
        .truncate(1);
    fs::write(&transcript, edited.to_string()).unwrap();
    let child = run();
    let mut req = f.request("/responses");
    let input = body(&mut req)["input"].to_string();
    assert!(!input.contains("input_image") && input.contains("observed"));
    let mut answer = text("accepted");
    answer["usage"] = json!({"input_tokens":9200,"output_tokens":1});
    reply(req, 200, answer);
    let second = transcript_edit(&success(child));
    assert_eq!(second["images_before"], 2);
    assert_eq!(second["images_after"], 0);
    assert_eq!(second["tokens_before"], first["tokens_after_est"]);
    assert!((9500..=10500).contains(&second["tokens_after_est"].as_u64().unwrap()));
    let meta = f.read("task/.state/meta.json");
    assert_eq!(meta["transcript_edits"], 2);
    assert_eq!(meta["input_tokens"], 19200);
    assert_eq!(meta["last_context_tokens"], 9200);
    assert_eq!(meta["transcript_edit_pending"], false);
}

#[test]
fn rejected_tool_images_preserve_text_and_recover_malformed_restart() {
    let f = task_with_result();
    let path = f.home.path().join("task/transcript.json");
    let mut edited = f.read("task/transcript.json");
    edited["items"][2]["output"]
        .as_array_mut()
        .unwrap()
        .push(json!({"type":"input_image","image_url":"data:image/png;base64,QUJD"}));
    fs::write(&path, edited.to_string()).unwrap();
    let run = || f.cmd(&["run-session", "task", "--json"]).spawn().unwrap();
    let child = run();
    let mut req = f.request("/responses");
    assert_eq!(
        body(&mut req)["input"][2]["output"][1]["type"],
        "input_image"
    );
    super::events(
        req,
        json!({"type":"response.failed","response":{"error":{"code":"invalid_image","message":"invalid image data"}}}),
    );
    let mut req = f.request("/responses");
    let input = body(&mut req);
    let result = &input["input"][2];
    assert_eq!(result["call_id"], "view");
    assert_eq!(result["output"][0]["text"], "caption");
    assert_eq!(result["output"][1]["type"], "input_text");
    assert!(!input.to_string().contains("QUJD"));
    reply(req, 200, text("accepted"));
    let log = success(child);
    assert!(log.contains("image_recovery"));
    let mut good = f.read("task/transcript.json");
    // The Responses transport drops empty IDs before replay.
    good["items"][4].as_object_mut().unwrap().remove("id");
    fs::write(&path, r#"{"items":[null]}"#).unwrap();
    let child = run();
    let mut req = f.request("/responses");
    assert_eq!(body(&mut req)["input"], good["items"]);
    reply(req, 200, text("recovered"));
    success(child);
}

#[test]
fn interrupted_result_does_not_accept_a_later_transcript_edit() {
    let f = task_with_result();
    let run = || f.cmd(&["run-session", "task", "--json"]).spawn().unwrap();
    let child = run();
    reply(f.request("/responses"), 200, text("accepted"));
    success(child);

    // A tool finished and edited the transcript before its turn committed.
    let dir = f.home.path().join("task");
    let generation = f.read("task/.state/meta.json")["generation"].clone();
    let pending = json!({"generation":generation, "usage":{"input_tokens":1700,"output_tokens":1},
    "tail":[
        {"type":"function_call","call_id":"update","name":"bash","arguments":"{}"},
        {"type":"function_call_output","call_id":"update","output":"finished-once"}
    ]});
    fs::write(dir.join(".state/pending.json"), pending.to_string()).unwrap();
    fs::write(
        dir.join("transcript.json"),
        json!({"items":[{"role":"user","content":"invalid edit"}]}).to_string(),
    )
    .unwrap();
    let child = run();
    let mut req = f.request("/responses");
    let input = body(&mut req)["input"].to_string();
    assert!(input.contains("invalid edit") && input.contains("finished-once"));
    let safe = f.read("task/.state/transcript.last_good.json");
    assert!(!safe.to_string().contains("invalid edit"));
    reply(
        req,
        422,
        json!({"error":{"message":"input[0].content: unknown variant `bad`"}}),
    );
    let mut req = f.request("/responses");
    let input = body(&mut req)["input"].to_string();
    assert!(input.contains("accepted") && !input.contains("invalid edit"));
    assert_eq!(input.matches("finished-once").count(), 1);
    reply(req, 200, text("recovered"));
    success(child);
    assert!(!dir.join(".state/pending.json").exists());
    assert_eq!(f.read("task/.state/meta.json")["transcript_edits"], 1);
}
