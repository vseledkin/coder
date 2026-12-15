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
        r#"{"progress_updates":true,"status_line":false}"#,
    )
    .unwrap();
    let child = f
        .cmd(&["--allow-bash", "-c", "-p", "continue"])
        .spawn()
        .unwrap();
    let mut req = f.request("/responses");
    assert!(!body(&mut req).to_string().contains("## Progress updates"));
    reply(req, 200, super::bash("printf completed"));
    let mut req = f.request("/responses");
    let input = body(&mut req)["input"].to_string();
    assert!(
        input.contains("[harness] turn 2 |"),
        "the saved session lost its default status line"
    );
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

fn interactive() -> (Fixture, super::terminal::Terminal) {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        json!({
            "api_base":f.base, "session_titles":"off", "mid_turn_steering":false,
            "projects":{(f.home.path().canonicalize().unwrap().to_str().unwrap()):"trusted"}
        })
        .to_string(),
    )
    .unwrap();
    let mut t = super::terminal::Terminal::open(&f, &["--allow-bash"]);
    t.wait("Ask anything");
    (f, t)
}

#[test]
fn busy_progress_settings_take_effect_on_the_next_submission() {
    let (f, mut t) = interactive();
    let dir = session(&f);
    let template = fs::read(dir.join("prompt.md")).unwrap();
    let path = dir.join("config.json");
    for (i, (enabled, status)) in [(true, true), (false, true), (false, false), (true, false)]
        .into_iter()
        .enumerate()
    {
        t.send(&format!("turn {i}\r"));
        let mut req = f.request("/responses");
        let initial = body(&mut req);
        assert_eq!(
            initial["instructions"]
                .as_str()
                .unwrap()
                .matches("## Progress updates")
                .count(),
            usize::from(enabled),
            "turn {i}"
        );
        let mut cfg: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        assert_eq!(cfg["progress_updates"], enabled);
        if i % 2 == 0 {
            cfg["progress_updates"] = json!(!enabled);
        } else {
            cfg["status_line"] = json!(!status);
        }
        fs::write(&path, cfg.to_string()).unwrap();
        reply(req, 200, response("openai-responses", i));
        let mut req = f.request("/responses");
        let followup = body(&mut req);
        assert_eq!(followup["instructions"], initial["instructions"]);
        assert_eq!(
            followup["input"]
                .to_string()
                .contains(&format!("[harness] turn {} |", 2 * i + 1)),
            status
        );
        let end = format!("turn complete {i}");
        reply(req, 200, text(&end));
        t.wait(&end);
        t.wait("shortcuts");
        assert_eq!(fs::read(dir.join("prompt.md")).unwrap(), template);
    }
    t.finish();
}

#[test]
fn only_visible_assistant_updates_reset_silent_tool_reminders() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        r#"{"progress_updates":true,"status_line":false}"#,
    )
    .unwrap();
    let child = f.task(&["--allow-bash", "--max-turns", "12"]);
    let mut delivered = Vec::new();
    for i in 0..12 {
        let mut req = f.request("/responses");
        let data = body(&mut req);
        let notes = data["input"].to_string().matches(NOTE).count();
        assert_eq!(
            notes,
            usize::from(i >= 5) + usize::from(i >= 11),
            "step {i}"
        );
        delivered.push(notes as u64);
        if i == 11 {
            reply(req, 200, text("done"));
            break;
        }
        let update = match i {
            3 => "\x1b[34m \x1b[0m",
            5 => "\x1b[34mChecked the first batch.\x1b[0m",
            8 => "\u{200b}\u{feff}",
            _ => "",
        };
        let mut call = super::bash("printf completed");
        call["output"][0]["call_id"] = json!(format!("tool-{i}"));
        if !update.is_empty() {
            call["output"]
                .as_array_mut()
                .unwrap()
                .insert(0, text(update)["output"][0].take());
        }
        reply(req, 200, call);
    }
    assert_eq!(success(child), "done\n");
    let log = fs::read_to_string(session(&f).join("log/journal.jsonl")).unwrap();
    let counts = log
        .lines()
        .map(|line| serde_json::from_str::<Value>(line).unwrap())
        .filter(|e| e["kind"] == "progress_reminder")
        .map(|e| e["count"].as_u64().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(counts, [1, 1]);
    super::design::observe("progressNotes.json", &[delivered, counts]);
}

#[test]
fn invisible_final_replies_retry_without_losing_formatted_answers() {
    for (provider, path) in [
        ("openai-responses", "/responses"),
        ("openai-chat", "/chat/completions"),
        ("anthropic", "/v1/messages"),
    ] {
        let f = Fixture::new();
        let child = f.task(&[
            "--allow-bash",
            "--provider",
            provider,
            "--model",
            "fixture",
            "--max-turns",
            "3",
        ]);
        let answer = "  調査完了\n    formatted answer  ";
        let mut first = None;
        for value in ["\u{200b}\u{feff}", "\x1b[31m\t\x1b[0m", answer] {
            let mut req = f.request(path);
            let data = body(&mut req);
            let input = data.get("input").unwrap_or(&data["messages"]);
            assert_eq!(first.get_or_insert_with(|| input.clone()), input);
            let payload = match provider {
                "anthropic" => {
                    json!({"content":[{"type":"text","text":value}],"stop_reason":"end_turn"})
                }
                "openai-chat" => {
                    json!({"choices":[{"message":{"role":"assistant","content":value},"finish_reason":"stop"}]})
                }
                _ => text(value),
            };
            reply(req, 200, payload);
        }
        assert_eq!(success(child), format!("{answer}\n"));
        let dir = session(&f);
        let meta: Value =
            serde_json::from_slice(&fs::read(dir.join(".state/meta.json")).unwrap()).unwrap();
        assert_eq!(meta["model_calls"], 3);
        let journal = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
        let replies = journal
            .lines()
            .map(|s| serde_json::from_str::<Value>(s).unwrap())
            .filter(|e| e["kind"] == "assistant")
            .collect::<Vec<_>>();
        assert_eq!(replies.len(), 1);
        assert_eq!(replies[0]["text"], answer);
    }
}

#[test]
fn terminal_stays_open_after_three_invisible_first_replies() {
    let (f, mut t) = interactive();
    t.send("hey\r");
    for _ in 0..3 {
        let req = f.request("/responses");
        super::events(
            req,
            json!({"type":"response.completed","response":text("\u{200b}")}),
        );
    }
    t.wait("3 consecutive responses");
    t.wait("shortcuts");
    t.send("still here?\r");
    let mut req = f.request("/responses");
    let input = body(&mut req)["input"].to_string();
    assert!(input.contains("still here?") && !input.contains('\u{200b}'));
    reply(req, 200, text("Ready for another question."));
    t.wait("Ready for another question.");
    t.finish();
}

#[test]
fn unsafe_or_invalid_session_config_blocks_submission_but_allows_help_and_repair() {
    use std::{os::unix::fs::symlink, process::Command};
    for kind in ["fifo", "link", "invalid", "compaction"] {
        let f = Fixture::new();
        let mut t =
            super::terminal::Terminal::sized(&f, &["--plain", "--api-base", &f.base], 30, 125);
        t.wait("coder>");
        let dir = session(&f);
        let config = dir.join("config.json");
        let backup = dir.join("saved-config.json");
        fs::rename(&config, &backup).unwrap();
        match kind {
            "fifo" => assert!(
                Command::new("mkfifo")
                    .arg(&config)
                    .status()
                    .unwrap()
                    .success()
            ),
            "link" => {
                let path = dir.join("unrelated");
                fs::write(&path, "malformed private data").unwrap();
                symlink(&path, &config).unwrap();
            }
            _ => {
                let mut cfg: Value = serde_json::from_slice(&fs::read(&backup).unwrap()).unwrap();
                if kind == "compaction" {
                    cfg["compaction"] = json!({"threshold_tokens":0});
                } else {
                    cfg["progress_updates"] = json!("no");
                }
                fs::write(&config, cfg.to_string()).unwrap();
            }
        }
        t.send("blocked request\r");
        t.wait(match kind {
            "invalid" => "progress_updates must be true or false",
            "compaction" => "Invalid compaction.threshold_tokens",
            _ => "regular session file at config.json",
        });
        t.send("/help\r");
        t.wait("/new /resume ID");
        assert!(!t.visible().contains("not valid JSON"));
        assert!(f.server.try_recv().unwrap().is_none());
        fs::rename(&backup, &config).unwrap();
        t.send("after repair\r");
        let mut req = f.request("/responses");
        let sent = body(&mut req)["input"].to_string();
        assert!(sent.contains("after repair") && !sent.contains("blocked request"));
        reply(req, 200, text("recovered"));
        t.wait("recovered");
        t.finish();
    }
}

#[test]
fn config_replaced_during_a_turn_preserves_the_unsent_draft() {
    let (f, mut t) = interactive();
    t.send("first question\r");
    let req = f.request("/responses");
    let dir = session(&f);
    let config = dir.join("config.json");
    let backup = dir.join("saved-config.json");
    fs::rename(&config, &backup).unwrap();
    let unrelated = dir.join("unrelated");
    fs::write(&unrelated, "malformed private data").unwrap();
    std::os::unix::fs::symlink(&unrelated, &config).unwrap();
    reply(req, 200, text("first answer"));
    t.wait("Worked for");
    t.send("unsent draft\r");
    t.wait("regular session file at config.json");
    assert!(!t.visible().contains("not valid JSON"));
    assert!(f.server.try_recv().unwrap().is_none());
    fs::rename(&backup, &config).unwrap();
    t.send(" after repair\r");
    let mut req = f.request("/responses");
    let sent = body(&mut req)["input"].to_string();
    assert_eq!(
        sent.matches("unsent draft after repair").count(),
        1,
        "{sent}"
    );
    reply(req, 200, text("second answer"));
    t.wait("second answer");
    t.finish();
}
