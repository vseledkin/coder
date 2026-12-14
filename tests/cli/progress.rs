//! Drive progress instructions, reminder placement, and saved settings through the CLI.

// Rust guideline compliant 2026-08-12

use super::{Fixture, body, reply, success, text};
use serde_json::{Value, json};
use std::{fs, path::PathBuf};

const NOTE: &str = "The user hasn't heard from you in a while";

fn session(f: &Fixture) -> PathBuf {
    let mut entries = fs::read_dir(f.home.path().join("sessions")).unwrap();
    let dir = entries.next().unwrap().unwrap().path();
    assert!(entries.next().is_none());
    dir
}

fn response(provider: &str, step: usize) -> Value {
    let id = format!("tool-{step}");
    let args = json!({"command":"printf finished"});
    match (provider, step == 6) {
        ("anthropic", true) => {
            json!({"stop_reason":"end_turn","content":[{"type":"text","text":"done"}]})
        }
        ("anthropic", false) => {
            json!({"stop_reason":"tool_use","content":[{"type":"tool_use","id":id,"name":"bash","input":args}]})
        }
        ("openai-chat", true) => {
            json!({"choices":[{"finish_reason":"stop","message":{"role":"assistant","content":"done"}}]})
        }
        ("openai-chat", false) => {
            json!({"choices":[{"finish_reason":"tool_calls","message":{"role":"assistant","tool_calls":[
            {"id":id,"type":"function","function":{"name":"bash","arguments":args.to_string()}}]}}]})
        }
        (_, true) => text("done"),
        (_, false) => {
            json!({"status":"completed","output":[{"type":"function_call","name":"bash","call_id":id,"arguments":args.to_string()}]})
        }
    }
}

#[test]
fn six_silent_tools_produce_one_note_without_an_extra_call_on_each_api() {
    for (provider, path, model, role) in [
        (
            "openai-responses",
            "/responses",
            "gpt-6.3-astra",
            "developer",
        ),
        ("openai-chat", "/chat/completions", "custom", "user"),
        ("anthropic", "/v1/messages", "claude-opus-5-5", "system"),
        ("anthropic", "/v1/messages", "claude-haiku-4-5", "user"),
    ] {
        for enabled in [true, false] {
            let f = Fixture::new();
            let settings = json!({"progress_updates":enabled,"status_line":false,"stream":false});
            fs::write(f.home.path().join("config.json"), settings.to_string()).unwrap();
            let child = f.task(&[
                "--allow-bash",
                "--provider",
                provider,
                "--model",
                model,
                "--max-turns",
                "7",
            ]);
            for i in 0..7 {
                let mut req = f.request(path);
                let data = body(&mut req);
                let raw = data.to_string();
                assert_eq!(
                    raw.matches("## Progress updates").count(),
                    usize::from(enabled)
                );
                assert_eq!(
                    raw.matches(NOTE).count(),
                    usize::from(enabled && i >= 5),
                    "{provider}, step {i}"
                );
                if enabled && i == 5 {
                    let items = data["messages"]
                        .as_array()
                        .or_else(|| data["input"].as_array())
                        .unwrap();
                    assert_eq!(items.last().unwrap()["role"], role);
                    assert!(items.last().unwrap().to_string().contains(NOTE));
                    assert!(items[items.len() - 2].to_string().contains("finished"));
                }
                reply(req, 200, response(provider, i));
            }
            assert_eq!(success(child), "done\n");
            let dir = session(&f);
            assert!(
                !fs::read_to_string(dir.join("prompt.md"))
                    .unwrap()
                    .contains("## Progress updates")
            );
            let transcript = fs::read_to_string(dir.join("transcript.json")).unwrap();
            assert_eq!(transcript.matches(NOTE).count(), usize::from(enabled));
            let journal = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
            let entries: Vec<Value> = journal
                .lines()
                .map(|line| serde_json::from_str(line).unwrap())
                .collect();
            assert_eq!(
                entries
                    .iter()
                    .filter(|e| e["kind"] == "progress_reminder" && e["count"] == 1)
                    .count(),
                usize::from(enabled)
            );
            assert_eq!(
                entries
                    .iter()
                    .filter(|e| e["kind"] == "request_start")
                    .count(),
                7
            );
            assert_eq!(entries.iter().filter(|e| e["kind"] == "user").count(), 1);
        }
    }
}

#[test]
fn default_headless_and_old_sessions_keep_the_original_prompt() {
    let f = Fixture::new();
    let run = |extra: &[&str]| {
        let child = f.task(extra);
        let mut req = f.request("/responses");
        assert!(!body(&mut req).to_string().contains("## Progress updates"));
        reply(req, 200, text("done"));
        success(child);
    };
    run(&["--allow-bash"]);
    let dir = session(&f);
    let cfg: Value = serde_json::from_slice(&fs::read(dir.join("config.json")).unwrap()).unwrap();
    assert!(cfg.get("progress_updates").is_none());
    let file = dir.join("session.json");
    let mut info: Value = serde_json::from_slice(&fs::read(&file).unwrap()).unwrap();
    info["interactive"] = json!(true);
    fs::write(&file, info.to_string()).unwrap();
    fs::write(
        f.home.path().join("config.json"),
        r#"{"progress_updates":true}"#,
    )
    .unwrap();
    let child = f
        .cmd(&["--allow-bash", "-c", "-p", "continue"])
        .spawn()
        .unwrap();
    let mut req = f.request("/responses");
    assert!(!body(&mut req).to_string().contains("## Progress updates"));
    reply(req, 200, text("done"));
    success(child);
}

#[test]
fn invalid_progress_flag_fails_before_sending_a_prompt() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        r#"{"progress_updates":"true"}"#,
    )
    .unwrap();
    let out = f.task(&["--allow-bash"]).wait_with_output().unwrap();
    assert!(!out.status.success());
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("progress_updates must be true or false")
    );
    assert!(f.server.try_recv().unwrap().is_none());
}
