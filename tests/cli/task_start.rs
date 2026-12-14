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
