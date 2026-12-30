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

#[test]
fn repair_pick() {
    repair::capture();
}

mod repair {
    use super::*;
    use crate::{header, terminal::Terminal};
    use std::{
        env,
        os::unix::fs::MetadataExt,
        path::Path,
        process::{Command, Stdio},
        time::{Duration, Instant},
    };
    use wait_timeout::ChildExt;

    const CONFIG: &str = "config.json";
    const META: &str = ".state/meta.json";
    const LOCK: &str = ".state/session.lock";
    const FIX: &str = "Fix the configuration";
    const REMOVED: &str = "The previous session was removed";

    fn read(dir: &Path, file: &str) -> Value {
        serde_json::from_slice(&fs::read(dir.join(file)).unwrap()).unwrap()
    }

    fn inode(path: &Path) -> (u64, u64) {
        let m = fs::symlink_metadata(path).unwrap();
        assert!(!m.is_symlink());
        (m.dev(), m.ino())
    }

    fn idle(dir: &Path) -> fs::File {
        let path = dir.join(LOCK);
        let lock = fs::File::open(&path).unwrap();
        let deadline = Instant::now() + Duration::from_secs(5);
        loop {
            match lock.try_lock() {
                Ok(()) => break,
                Err(fs::TryLockError::WouldBlock) if Instant::now() < deadline => {
                    std::thread::yield_now()
                }
                _ => panic!("missing idle lock"),
            }
        }
        let m = lock.metadata().unwrap();
        assert!(inode(&path) == (m.dev(), m.ino()));
        lock
    }

    fn replace(dir: &Path, data: &[u8]) {
        let tmp = dir.join("repair.tmp");
        fs::write(&tmp, data).unwrap();
        fs::rename(tmp, dir.join(CONFIG)).unwrap();
    }

    fn model(v: &Value) -> u64 {
        match v["model"].as_str() {
            Some("base") => 1,
            Some("pick") => 2,
            Some("next") => 3,
            _ => panic!("unexpected native model"),
        }
    }

    fn history(dir: &Path) -> Vec<Value> {
        let mut items = read(dir, "transcript.json")["items"]
            .as_array()
            .unwrap()
            .clone();
        for item in &mut items {
            if item["role"] == "assistant" {
                assert!(item["id"].is_null());
                item.as_object_mut().unwrap().remove("id");
            }
        }
        items
    }

    fn user(s: &str) -> Value {
        json!({"type":"message","role":"user","content":[{"type":"input_text","text":s}]})
    }

    // The caller sends the keys. Never reconstruct a draft from a screen.
    fn exchange(
        f: &Fixture,
        t: &mut Terminal,
        dir: &Path,
        prior: &mut Vec<Value>,
        question: &str,
        answer: &str,
    ) -> Value {
        let mut r = f.request("/responses");
        assert!(r.method() == &tiny_http::Method::Post && header(&r, "Authorization").is_none());
        let id = uuid::Uuid::parse_str(header(&r, "session_id").unwrap())
            .unwrap()
            .simple()
            .to_string();
        let sent = body(&mut r);
        prior.push(user(question));
        assert!(
            sent["input"].as_array() == Some(&*prior)
                && sent["stream"] == false
                && sent["tools"] == json!([])
        );
        assert!(sent["prompt_cache_key"] == id && read(dir, META)["session_id"] == id);
        let mut response = text(answer);
        prior.push(response["output"][0].clone());
        response["usage"] = json!({"input_tokens":40,"input_tokens_details":{"cached_tokens":8,"cache_write_tokens":0},"output_tokens":2});
        reply(r, 200, response);
        t.wait(answer);
        t.wait("? for shortcuts");
        assert!(history(dir) == *prior && f.server.try_recv().unwrap().is_none());
        sent
    }

    fn pick(t: &mut Terminal, name: &str) -> bool {
        t.send("\x1bp");
        t.wait("/model base");
        t.wait("/model next");
        t.send(name);
        let query = format!("/model {name}");
        let row = format!("❯ {query}");
        t.wait_for(&format!("› {query}"), "/model base");
        t.wait(&row);
        t.wait("Local");
        let screen = t.visible();
        composer(&screen, &query).0
            && screen
                .lines()
                .any(|l| l.contains(&row) && l.contains("Local"))
    }

    // A substring anywhere in the transcript would also match the old bug:
    // the command, two newlines and the parked draft restored together.
    fn composer(view: &str, expected: &str) -> (bool, bool) {
        let mut rows = view
            .lines()
            .rev()
            .skip_while(|s| !s.starts_with("────"))
            .skip(1)
            .peekable();
        let mut lines = Vec::new();
        while let Some(line) = rows.next_if(|s| !s.starts_with("────")) {
            lines.push(line);
        }
        assert!(rows.next().is_some(), "missing composer boundary");
        (
            lines.len() == 1 && lines[0].trim() == format!("› {expected}"),
            lines.iter().any(|l| l.contains("/model pick")),
        )
    }

    fn exercise(cut: u64) -> Vec<u64> {
        let f = Fixture::new();
        let home = f.home.path();
        let route =
            json!({"model":"base","provider":"openai-responses","auth":"none","api_base":f.base});
        let mut profile = json!({
            "active_connection":"local", "stream":false, "session_titles":"off", "next_question":false,
            "progress_updates":true, "mid_turn_steering":false, "status_line":false, "prompt_cache_key":true,
            "connections":{"local":{"name":"Local","config":route,"models":["base","pick","next"]}}
        });
        profile
            .as_object_mut()
            .unwrap()
            .extend(route.as_object().unwrap().clone());
        fs::write(home.join(CONFIG), profile.to_string()).unwrap();
        let mut t = Terminal::sized(&f, &["--no-bash", "--context-policy", "full"], 32, 150);
        t.wait("Ask anything");
        t.wait("base · high");
        t.send("old question\r");
        let original = session(&f);
        let mut expected = Vec::new();
        let seed = model(&exchange(
            &f,
            &mut t,
            &original,
            &mut expected,
            "old question",
            "old answer",
        )) == 1;
        let id = original.file_name().unwrap().to_str().unwrap();
        let trash = home.join("trash").join(id);
        let provider = read(&original, META)["session_id"].clone();
        let old_lock = inode(&original.join(LOCK));
        let old_dir = inode(&original);
        let bytes = fs::read(original.join(CONFIG)).unwrap();
        let old_history = expected.clone();
        assert!(
            seed && provider.is_string() && read(&original, CONFIG)["progress_updates"] == true
        );
        t.send("redblue");
        t.wait("› redblue");
        t.send(&"\x1b[D".repeat(4));
        let selected = pick(&mut t, "pick");
        assert!(selected);
        let guard = idle(&original);
        let acquired = inode(&original.join(LOCK)) == old_lock;
        let mut bad: Value = serde_json::from_slice(&bytes).unwrap();
        bad["progress_updates"] = json!("no");
        if cut == 1 {
            replace(&original, bad.to_string().as_bytes());
        }
        let invalid = read(&original, CONFIG)["progress_updates"] == "no";
        drop(guard); // In particular, sessions rm must take its own lock.
        if cut == 2 {
            let mut rm = f
                .cmd(&["sessions", "rm", id, "--yes"])
                .stdout(Stdio::null())
                .spawn()
                .unwrap();
            let Some(status) = rm.wait_timeout(Duration::from_secs(6)).unwrap() else {
                let _ = rm.kill();
                let _ = rm.wait();
                panic!("rm timeout")
            };
            assert!(status.success());
        }
        let removed = !original.try_exists().unwrap() && inode(&trash.join(LOCK)) == old_lock;
        assert!(
            acquired && invalid == (cut == 1) && removed == (cut == 2) && f.read(CONFIG) == profile
        );
        t.send("\r");
        t.wait_for(["pick · high", FIX, REMOVED][cut as usize], "❯ /model");
        t.wait("? for shortcuts");
        t.wait("› redblue");
        let view = t.visible();
        let confirmed = view.contains("pick · high");
        let fix = view.contains(FIX);
        let replaced = view.contains(REMOVED);
        let diagnostic = view.contains("Cannot reload session:")
            && view.contains("progress_updates must be true or false");
        let closed = !["❯ /model", "Model list changed", "Session already in use"]
            .iter()
            .any(|s| view.contains(*s));
        let (parked, command) = composer(&view, "redblue");
        assert_eq!(
            (confirmed, diagnostic, fix, replaced),
            (cut == 0, cut == 1, cut == 1, cut == 2)
        );
        assert!(closed && parked && !command);
        let dir = session(&f);
        let guard = idle(&dir);
        let lock = inode(&dir.join(LOCK));
        let same_lock = lock == old_lock;
        let info = read(&dir, "session.json");
        assert!(
            info["id"] == dir.file_name().unwrap().to_str().unwrap()
                && info["cwd"] == home.canonicalize().unwrap().to_str().unwrap()
        );
        let same_chat = dir == original && inode(&dir) == old_dir && info["id"] == id;
        let live = read(&dir, META)["session_id"].clone();
        let same_provider = live == provider;
        assert!(live.is_string() && [same_chat, same_lock, same_provider] == [!removed; 3]);
        if removed {
            assert!(dir != original && inode(&dir) != old_dir && info["id"] != id);
            expected.clear();
        }
        if invalid {
            // Do not let the repair itself hide an intervening model write.
            assert!(read(&dir, CONFIG) == bad && f.read(CONFIG) == profile);
            replace(&dir, &bytes);
        }
        let repaired = invalid && fs::read(dir.join(CONFIG)).unwrap() == bytes;
        let current = model(&read(&dir, CONFIG));
        let saved = f.read(CONFIG);
        let default = model(&saved);
        let quiet = history(&dir) == expected
            && read(&dir, META)["model_calls"] == u64::from(!removed)
            && f.server.try_recv().unwrap().is_none();
        let m = guard.metadata().unwrap();
        let idle_after = lock == (m.dev(), m.ino());
        assert!(
            idle_after && repaired == invalid && quiet && current == if confirmed { 2 } else { 1 }
        );
        assert!(default == current && model(&saved["connections"]["local"]["config"]) == current);
        if !confirmed {
            assert!(saved == profile);
        }
        drop(guard);
        // Submit before another choice can hide a wrong initial model.
        t.send(" ");
        t.wait_for("› red blue", "/model pick");
        let cursor = composer(&t.visible(), "red blue") == (true, false);
        assert!(cursor && f.server.try_recv().unwrap().is_none());
        t.send("\r");
        let sent = exchange(&f, &mut t, &dir, &mut expected, "red blue", "draft answer");
        assert!(sent["prompt_cache_key"] == live);
        let draft_model = model(&sent);
        let input = sent["input"].as_array().unwrap();
        let old = input.iter().filter(|v| **v == old_history[1]).count() as u64;
        let draft = input.iter().filter(|v| **v == user("red blue")).count() as u64;
        let clean = input.as_slice() == &expected[..expected.len() - 1]
            && !sent["input"].to_string().contains("/model");
        assert!(draft_model == current && old == u64::from(!removed) && draft == 1 && clean);
        let highlighted = pick(&mut t, "next");
        assert!(highlighted);
        t.send("\r");
        t.wait_for("next · high", "❯ /model");
        t.wait("? for shortcuts");
        let guard = idle(&dir);
        let fresh = highlighted
            && t.visible().contains("next · high")
            && model(&read(&dir, CONFIG)) == 3
            && f.server.try_recv().unwrap().is_none();
        assert!(fresh);
        drop(guard);
        t.send("fresh question\r");
        let sent = exchange(
            &f,
            &mut t,
            &dir,
            &mut expected,
            "fresh question",
            "fresh answer",
        );
        assert!(sent["prompt_cache_key"] == live);
        let last = model(&sent);
        let continuity = sent["input"] == json!(&expected[..expected.len() - 1]);
        t.finish();
        let items = history(&dir);
        let messages = read(&dir, "messages.json");
        let users: Vec<_> = messages
            .as_array()
            .unwrap()
            .iter()
            .map(|m| &m["text"])
            .collect();
        let (pairs, rest) = expected.as_chunks::<2>();
        assert!(rest.is_empty());
        let intact = items == expected
            && users
                == pairs
                    .iter()
                    .map(|pair| &pair[0]["content"][0]["text"])
                    .collect::<Vec<_>>();
        let starts = fs::read_to_string(dir.join("log/journal.jsonl"))
            .unwrap()
            .lines()
            .map(|l| serde_json::from_str::<Value>(l).unwrap())
            .filter(|v| v["type"] == "model_call")
            .count() as u64;
        let meta = read(&dir, META);
        let settled = meta["model_calls"].as_u64().unwrap();
        profile["model"] = json!("next");
        profile["connections"]["local"]["config"]["model"] = json!("next");
        let durable = read(&dir, "session.json")["id"] == info["id"]
            && f.read(CONFIG) == profile
            && model(&read(&dir, CONFIG)) == 3
            && inode(&dir.join(LOCK)) == lock
            && meta["session_id"] == live;
        let archive = removed
            && !original.try_exists().unwrap()
            && inode(&trash) == old_dir
            && inode(&trash.join(LOCK)) == old_lock
            && history(&trash) == old_history
            && read(&trash, META)["session_id"] == provider
            && fs::read(trash.join(CONFIG)).unwrap() == bytes;
        let quiet_end = session(&f) == dir && f.server.try_recv().unwrap().is_none();
        assert!(
            last == 3
                && continuity
                && intact
                && starts == users.len() as u64
                && settled == starts
                && durable
                && archive == removed
                && quiet_end
        );
        vec![
            cut,
            seed.into(),
            selected.into(),
            acquired.into(),
            invalid.into(),
            removed.into(),
            confirmed.into(),
            diagnostic.into(),
            fix.into(),
            replaced.into(),
            closed.into(),
            parked.into(),
            command.into(),
            idle_after.into(),
            same_chat.into(),
            same_lock.into(),
            same_provider.into(),
            repaired.into(),
            current,
            default,
            quiet.into(),
            cursor.into(),
            draft_model,
            old,
            draft,
            clean.into(),
            fresh.into(),
            last,
            continuity.into(),
            items.len() as u64,
            intact.into(),
            starts,
            settled,
            durable.into(),
            archive.into(),
            quiet_end.into(),
        ]
    }

    pub(super) fn capture() {
        // Keep inherited PTY panic screens private; only the parent records.
        const CHILD: &str = "CODER_TEST_REPAIR_PICK";
        const RUN: [&str; 3] = ["--exact", "progress::repair_pick", "--nocapture"];
        const TAG: &str = "REPAIR_ROWS:";
        if env::var_os(CHILD).is_some() {
            assert!(
                env::var_os("CODER_TEST_RECEIPTS").is_none()
                    && env::args_os().skip(1).eq(RUN.map(std::ffi::OsString::from))
            );
            // Expose only the failing source line, never a PTY assertion payload.
            std::panic::set_hook(Box::new(|info| {
                if let Some(at) = info.location() {
                    println!("\nREPAIR_LINE:{}", at.line());
                }
            }));
            let rows: Vec<_> = (0..3).map(exercise).collect();
            println!("\n{TAG}{}", serde_json::to_string(&rows).unwrap());
            return;
        }
        let tmp = tempfile::tempdir().unwrap();
        let mut worker = Command::new(env::current_exe().unwrap())
            .args(RUN)
            .env_clear()
            .env(CHILD, "1")
            .env("HOME", tmp.path())
            .env("TMPDIR", tmp.path())
            .current_dir(tmp.path())
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .unwrap();
        let Some(status) = worker.wait_timeout(Duration::from_secs(60)).unwrap() else {
            let _ = worker.kill();
            let _ = worker.wait();
            panic!("repair timeout")
        };
        let out = worker.wait_with_output().unwrap();
        let output = std::str::from_utf8(&out.stdout).unwrap();
        if !status.success() {
            let line = output
                .lines()
                .find_map(|s| s.strip_prefix("REPAIR_LINE:")?.parse::<u32>().ok());
            panic!("repair picker failed at line {line:?}");
        }
        let mut packets = output.lines().filter_map(|s| s.strip_prefix(TAG));
        let rows: Vec<Vec<u64>> = serde_json::from_str(packets.next().unwrap()).unwrap();
        assert!(
            packets.next().is_none()
                && rows.len() == 3
                && rows
                    .iter()
                    .enumerate()
                    .all(|(i, r)| r.len() == 36 && r[0] == i as u64)
        );
        crate::design::observe("repairPick.json", &rows);
    }
}
