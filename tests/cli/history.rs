//! Exercise saved sessions created outside Coder, including hand-edited transcripts.

// Rust guideline compliant 2026-08-12

#[path = "history/links.rs"]
mod links;

use super::{Fixture, bash, body, reply, success, text};
use serde_json::{Value, json};
use std::{fs, path::PathBuf};

fn saved(f: &Fixture, id: &str, messages: Value, meta: Value, transcript: Value) -> PathBuf {
    let dir = f.home.path().join("sessions").join(id);
    fs::create_dir_all(dir.join(".state")).unwrap();
    fs::create_dir_all(dir.join("log")).unwrap();
    fs::write(dir.join("log/journal.jsonl"), b"{\"kind\":\"test\"}\n").unwrap();
    for (path, value) in [
        (
            "session.json",
            json!({"id":id,"cwd":f.home.path().canonicalize().unwrap(),"interactive":true,"agent":false}),
        ),
        ("config.json", json!({"model":"custom","api_base":f.base})),
        ("messages.json", messages),
        (".state/meta.json", meta),
        ("transcript.json", transcript),
    ] {
        fs::write(dir.join(path), value.to_string()).unwrap();
    }
    dir
}

#[test]
fn rejected_edit_after_restart_restores_accepted_input_and_unrepeated_tool_results() {
    let f = Fixture::new();
    let task = f.home.path().join("task");
    fs::create_dir(&task).unwrap();
    fs::write(
        task.join("config.json"),
        json!({"workdir":"workspace","api_base":f.base,"model":"test"}).to_string(),
    )
    .unwrap();
    fs::write(task.join("task.md"), "initial").unwrap();
    let first = f
        .cmd(&["--max-turns", "1", "run-session", "--allow-bash", "task"])
        .spawn()
        .unwrap();
    let mut req = f.request("/responses");
    let accepted = body(&mut req)["input"].clone();
    let command = r#"printf x >> executions
printf '%s' '{"items":[{"role":"user","content":"bad edit"}]}' > "$CODER_SESSION/transcript.json"
printf retained-result"#;
    reply(req, 200, bash(command));
    success(first);
    let checkpoint = f.read("task/.state/transcript.last_good.json");
    assert_eq!(checkpoint["items"], accepted);
    assert_eq!(checkpoint["tail"][1]["call_id"], "edit");
    let child = f
        .cmd(&[
            "run-session",
            "--allow-bash",
            "task",
            "--message",
            "follow-up",
        ])
        .spawn()
        .unwrap();
    let mut req = f.request("/responses");
    let edited = body(&mut req);
    assert_eq!(edited["input"][0]["content"], "bad edit");
    reply(
        req,
        422,
        json!({"error":{"message":"input[0].content: unknown variant `bad`"}}),
    );
    let mut req = f.request("/responses");
    let restored = body(&mut req);
    let input = &restored["input"];
    assert_eq!(input[0], accepted[0]);
    assert_eq!(input[1]["call_id"], "edit");
    assert_eq!(input[2]["call_id"], "edit");
    assert!(
        input[2]["output"]
            .as_str()
            .unwrap()
            .starts_with("retained-result")
    );
    assert_eq!(input.to_string().matches("follow-up").count(), 1);
    assert!(input.to_string().contains("HTTP 422"));
    reply(req, 200, text("finished"));
    assert_eq!(success(child), "finished\n");
    assert_eq!(fs::read(task.join("workspace/executions")).unwrap(), b"x");
    let meta = f.read("task/.state/meta.json");
    assert_eq!(meta["status"], "idle");
    assert_eq!(meta["transcript_edit_pending"], false);
    assert!(
        f.read("task/.state/transcript.last_good.json")
            .get("tail")
            .is_none()
    );
}

#[test]
fn empty_sessions_do_not_displace_conversations_and_untitled_rows_can_resume() {
    let f = Fixture::new();
    let older = saved(
        &f,
        "older",
        json!([]),
        json!({"turn":1}),
        json!([{
            "role":"user","content":[{"text":"<context>details</context>  你好 "},null,{},{"text":1},{"text":"world\nsecond line"}]
        }]),
    );
    let mut info = f.read("sessions/older/session.json");
    info["updated"] = json!(1);
    fs::write(older.join("session.json"), info.to_string()).unwrap();
    saved(
        &f,
        "recent",
        json!([{"time":10,"text":"private input"}]),
        json!(42),
        json!({"items":[{"role":"user","content":"<context>hidden</context>"}]}),
    );
    let empty = saved(
        &f,
        "empty",
        json!([]),
        json!({"turn":0}),
        json!({"items":[]}),
    );
    fs::write(empty.join("task.md"), "unused").unwrap();
    let bad = saved(
        &f,
        "invalid",
        json!([{"time":99}]),
        json!({"turn":42}),
        json!([]),
    );
    fs::write(bad.join("session.json"), "[]").unwrap();
    let listed = success(f.cmd(&["sessions"]).spawn().unwrap());
    let rows: Vec<_> = listed.lines().collect();
    assert_eq!(rows.len(), 2, "{listed}");
    assert!(rows[0].starts_with("recent ") && rows[0].ends_with("(untitled)"));
    assert!(rows[1].starts_with("older ") && rows[1].ends_with("你好 world"));
    assert!(!listed.contains("private input") && !listed.contains("hidden"));
    fs::write(f.home.path().join("sessions/recent/.state/meta.json"), "{}").unwrap();
    let child = f.cmd(&["-c", "-p", "next"]).spawn().unwrap();
    let mut req = f.request("/responses");
    let sent = body(&mut req);
    assert!(
        sent["input"]
            .to_string()
            .contains("<context>hidden</context>")
    );
    assert_ne!(sent["prompt_cache_key"], "recent");
    reply(req, 200, text("ok"));
    success(child);
    success(
        f.cmd(&["sessions", "rm", "empty", "--yes"])
            .spawn()
            .unwrap(),
    );
    assert!(!empty.exists());
}

#[test]
fn fork_tolerates_malformed_records_without_editing_the_parent() {
    for (transcript, meta, items, title) in [
        (json!(null), json!(42), json!([]), "Untitled"),
        (json!({"items":5}), json!([]), json!([]), "Untitled"),
        (json!({"items":[1]}), json!(null), json!([]), "Untitled"),
        (
            json!([{"role":"user","content":123}]),
            json!("broken"),
            json!([{"role":"user","content":123}]),
            "Untitled",
        ),
        (
            json!([false,{"role":"user","content":"Hello"}]),
            json!({}),
            json!([{"role":"user","content":"Hello"}]),
            "Hello",
        ),
    ] {
        let f = Fixture::new();
        let source = saved(
            &f,
            "original",
            json!([{"time":1,"text":"private input"}]),
            meta,
            transcript,
        );
        let files = [
            "session.json",
            "config.json",
            "transcript.json",
            "messages.json",
            ".state/meta.json",
            "log/journal.jsonl",
        ];
        let before = files.map(|p| fs::read(source.join(p)).unwrap());
        success(f.cmd(&["--resume", "original", "--fork"]).spawn().unwrap());
        let copy = fs::read_dir(source.parent().unwrap())
            .unwrap()
            .map(|e| e.unwrap().path())
            .find(|p| p != &source)
            .unwrap();
        let read =
            |name| serde_json::from_slice::<Value>(&fs::read(copy.join(name)).unwrap()).unwrap();
        assert_eq!(read("transcript.json"), json!({"items":items}));
        assert_eq!(read("session.json")["title"], format!("{title} (branch)"));
        assert_eq!(read("config.json")["progress_updates"], false);
        assert_eq!(before, files.map(|p| fs::read(source.join(p)).unwrap()));
    }
}

#[test]
fn an_idle_process_never_sends_a_draft_to_a_changed_connection() {
    use std::{
        io::{BufRead, BufReader, Write},
        process::Stdio,
        time::Duration,
    };
    let f = Fixture::new();
    let mut child = f
        .cmd(&["--plain", "--api-base", &f.base])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    let mut err = BufReader::new(child.stderr.take().unwrap());
    let mut prompt = vec![];
    err.read_until(b'>', &mut prompt).unwrap();
    assert!(prompt.ends_with(b"coder>"), "{prompt:?}");
    let dir = super::runtime::session(&f);
    let path = dir.join("config.json");
    let mut cfg: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    cfg["api_base"] = json!(format!("{}/changed", f.base));
    fs::write(path, cfg.to_string()).unwrap();
    writeln!(child.stdin.take().unwrap(), "hold this draft").unwrap();
    let mut error = String::new();
    std::io::Read::read_to_string(&mut err, &mut error).unwrap();
    assert!(!child.wait().unwrap().success());
    assert!(error.contains("session connection changed"), "{error}");
    assert!(
        f.server
            .recv_timeout(Duration::from_millis(100))
            .unwrap()
            .is_none()
    );
    assert!(
        !fs::read_to_string(dir.join("transcript.json"))
            .unwrap()
            .contains("hold this draft")
    );
}

#[test]
fn standalone_lock_precedes_loading_and_failed_loads_preserve_state() {
    use std::os::unix::fs::PermissionsExt;
    let mut rows = Vec::new();
    for busy in [false, true] {
        for valid in [false, true] {
            for json_mode in [false, true] {
                let f = Fixture::new();
                let metadata = if valid {
                    r#"{"turn":0}"#
                } else {
                    "{bad-metadata-private"
                };
                let dir = saved(
                    &f,
                    "standalone",
                    json!([]),
                    json!({}),
                    json!({"items":[{"type":"message","role":"user","content":"preserve me"}]}),
                );
                fs::write(
                    dir.join("config.json"),
                    json!({"model":"test","api_base":f.base,"workdir":".","auth":"none"})
                        .to_string(),
                )
                .unwrap();
                let state = dir.join(".state");
                fs::write(state.join("meta.json"), metadata).unwrap();
                let before = fs::read(dir.join("transcript.json")).unwrap();
                let lock = fs::File::create(state.join("session.lock")).unwrap();
                if busy {
                    lock.lock().unwrap();
                }
                let mut cmd = f.cmd(&["run-session", dir.to_str().unwrap()]);
                if json_mode {
                    cmd.arg("--json");
                }
                let child = cmd.spawn().unwrap();
                let sent = !busy && valid;
                if sent {
                    reply(f.request("/responses"), 200, text("accepted"));
                }
                let out = child.wait_with_output().unwrap();
                assert!(f.server.try_recv().unwrap().is_none());
                let code = out.status.code().unwrap();
                assert_eq!(
                    code,
                    if busy {
                        2
                    } else if valid {
                        0
                    } else {
                        1
                    }
                );
                if !sent {
                    assert_eq!(fs::read(dir.join("transcript.json")).unwrap(), before);
                    assert_eq!(
                        fs::read_to_string(state.join("meta.json")).unwrap(),
                        metadata
                    );
                    if json_mode {
                        let result: Value = serde_json::from_slice(&out.stdout).unwrap();
                        assert_eq!(result["type"], "result");
                        assert_eq!(result["status"], "error");
                    } else {
                        assert!(out.stdout.is_empty());
                    }
                }
                let diagnostic = state.join("last_error.txt");
                let written = diagnostic.try_exists().unwrap();
                assert_eq!(written, !busy && !valid);
                if written {
                    let message = fs::read_to_string(&diagnostic).unwrap();
                    assert!(message.contains("meta.json is not valid JSON"));
                    assert!(!message.contains("bad-metadata-private"));
                    assert_eq!(
                        fs::metadata(diagnostic).unwrap().permissions().mode() & 0o777,
                        0o600
                    );
                }
                let unchanged = fs::read(dir.join("transcript.json")).unwrap() == before
                    && fs::read_to_string(state.join("meta.json")).unwrap() == metadata;
                rows.push(vec![
                    u64::from(busy),
                    u64::from(valid),
                    u64::from(json_mode),
                    code as u64,
                    u64::from(written),
                    u64::from(unchanged),
                ]);
            }
        }
    }
    super::design::observe("startup.json", &rows);
}

#[test]
fn implicit_resume_updates_the_latest_eligible_session() {
    use super::terminal::Terminal;
    let mut rows = vec![];
    for mode in 0..4 {
        for chat in [false, true] {
            for task in [false, true] {
                let f = Fixture::new();
                let root = f.home.path().canonicalize().unwrap();
                fs::create_dir(root.join("other")).unwrap();
                fs::write(
                    root.join("config.json"),
                    json!({"api_base":f.base,"session_titles":"off"}).to_string(),
                )
                .unwrap();
                for (id, active, time) in [("away", true, 3), ("task", task, 2), ("chat", chat, 1)]
                {
                    let messages = if active {
                        json!([{"time":time,"text":id}])
                    } else {
                        json!([])
                    };
                    let dir = saved(&f, id, messages, json!({}), json!({"items":[]}));
                    let cwd = if id == "away" {
                        root.join("other")
                    } else {
                        root.clone()
                    };
                    fs::write(
                        dir.join("session.json"),
                        json!({"id":id,"cwd":cwd,"interactive":id!="task"}).to_string(),
                    )
                    .unwrap();
                }
                let answer = || reply(f.request("/responses"), 200, text("request completed"));
                if mode == 0 || mode == 3 {
                    let mut t = if mode == 0 {
                        Terminal::open(&f, &["-c", "continue here"])
                    } else {
                        let mut picker = Terminal::open(&f, &["--resume"]);
                        if chat {
                            picker.wait_for("/resume chat", "/resume task");
                            picker.send("\r");
                        }
                        picker.wait("Ask anything");
                        picker.send("continue here\r");
                        picker
                    };
                    answer();
                    t.wait("request completed");
                    t.finish();
                } else {
                    let flag = if mode == 1 { "-c" } else { "--resume" };
                    let child = f.cmd(&[flag, "-p", "continue here"]).spawn().unwrap();
                    answer();
                    success(child);
                }
                let mut ids = vec![];
                for entry in fs::read_dir(root.join("sessions")).unwrap() {
                    let path = entry.unwrap().path();
                    let messages: Value =
                        serde_json::from_slice(&fs::read(path.join("messages.json")).unwrap())
                            .unwrap();
                    if messages
                        .as_array()
                        .unwrap()
                        .last()
                        .is_some_and(|m| m["text"] == "continue here")
                    {
                        ids.push(match path.file_name().unwrap().to_str().unwrap() {
                            "chat" => 1,
                            "task" => 2,
                            "away" => 3,
                            _ => 0,
                        });
                    }
                }
                assert_eq!(ids.len(), 1);
                rows.push(vec![mode, chat.into(), task.into(), ids[0]]);
                assert_eq!(
                    ids[0],
                    if matches!(mode, 1 | 2) && task {
                        2
                    } else {
                        u64::from(chat)
                    },
                    "{rows:?}"
                );
            }
        }
    }
    super::design::observe("launch.json", &rows);
}

#[test]
fn print_resume_pins_the_endpoint_and_reads_trimmed_stdin_marker() {
    use std::{io::Write, process::Stdio};
    let f = Fixture::new();
    let initial = f
        .cmd(&[
            "--resume",
            "-p",
            "first",
            "--api-base",
            &f.base,
            "--api-key-env",
            "ORIGINAL",
        ])
        .env("ORIGINAL", "key-one")
        .spawn()
        .unwrap();
    reply(f.request("/responses"), 200, text("prior answer"));
    let out = initial.wait_with_output().unwrap();
    assert!(out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("No earlier session in this directory"));
    let mut child = f
        .cmd(&[
            "--resume",
            "--provider",
            "anthropic",
            "--api-base",
            "http://127.0.0.1:1",
            "--api-key-env",
            "REPLACEMENT",
            "-p",
            " - ",
        ])
        .env("ORIGINAL", "key-one")
        .env("REPLACEMENT", "key-two")
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    writeln!(child.stdin.take().unwrap(), "second question").unwrap();
    let mut req = f.request("/responses");
    assert_eq!(super::header(&req, "Authorization"), Some("Bearer key-one"));
    let input = body(&mut req)["input"].to_string();
    assert!(
        input.contains("prior answer") && input.contains("second question"),
        "{input}"
    );
    reply(req, 200, text("done"));
    let out = child.wait_with_output().unwrap();
    assert!(out.status.success());
    let err = String::from_utf8(out.stderr).unwrap();
    assert!(
        err.contains("Ignored for a resumed session: --provider, --api-base, --api-key-env."),
        "{err}"
    );
    assert!(!err.contains("key-one") && !err.contains("key-two"));
}

#[test]
fn long_named_branches_keep_their_title_across_resume_and_nested_forks() {
    let f = Fixture::new();
    let source = saved(
        &f,
        "original",
        json!([{"time":1,"text":"source"}]),
        json!({}),
        json!({"items":[{"role":"user","content":"source"}]}),
    );
    let title = format!("{} final paragraph", "茶".repeat(80));
    success(
        f.cmd(&["sessions", "rename", "original", &title])
            .spawn()
            .unwrap(),
    );
    let mut parent = source;
    for step in 0..2 {
        let all = || {
            fs::read_dir(f.home.path().join("sessions"))
                .unwrap()
                .map(|e| e.unwrap().path())
                .collect::<Vec<_>>()
        };
        let before = all();
        let id = parent.file_name().unwrap().to_str().unwrap();
        let child = f
            .cmd(&["--resume", id, "--fork", "-p", "branch turn"])
            .spawn()
            .unwrap();
        reply(f.request("/responses"), 200, text("done"));
        let out = child.wait_with_output().unwrap();
        assert!(out.status.success());
        let branch = all().into_iter().find(|p| !before.contains(p)).unwrap();
        let new_id = branch.file_name().unwrap().to_str().unwrap();
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(&format!("Forked {id} into {new_id}"))
        );
        assert_eq!(String::from_utf8(out.stdout).unwrap(), "done\n");
        let child = f
            .cmd(&["--resume", new_id, "-p", "continue branch"])
            .spawn()
            .unwrap();
        reply(f.request("/responses"), 200, text("continued"));
        success(child);
        let saved: Value =
            serde_json::from_slice(&fs::read(branch.join("session.json")).unwrap()).unwrap();
        assert_eq!(saved["title"], format!("{title} (branch)"), "step {step}");
        parent = branch;
    }
    assert_eq!(f.read("sessions/original/session.json")["title"], title);
}

#[test]
fn explicit_session_ids_require_one_matching_directory() {
    let mut rows = Vec::new();
    let id = "shared-first";
    for (i, (prefix, sibling, confirm, allowed)) in [
        ("", None, true, false),
        (" ", None, true, false),
        ("absent", None, true, false),
        ("shared", None, false, false),
        ("shared", None, true, true),
        ("shared", Some("valid"), true, false),
        ("shared", Some("damaged"), true, false),
        ("shared-second", Some("damaged"), true, false),
        ("shared-second", Some("mismatch"), true, false),
        (id, Some("damaged"), true, true),
    ]
    .into_iter()
    .enumerate()
    {
        let f = Fixture::new();
        let root = f.home.path();
        let first = saved(&f, id, json!([]), json!({}), json!([]));
        let trace = root.join("trace").join(id);
        fs::create_dir_all(&trace).unwrap();
        let trash = root.join("trash").join(id);
        if let Some(kind) = sibling {
            let second = saved(&f, "shared-second", json!([]), json!({}), json!([]));
            match kind {
                "damaged" => fs::write(second.join("session.json"), "{").unwrap(),
                "mismatch" => fs::copy(first.join("session.json"), second.join("session.json"))
                    .map(|_| ())
                    .unwrap(),
                _ => {}
            }
        }
        let args = if !confirm {
            vec!["sessions", "rm", prefix]
        } else if i % 2 == 0 {
            vec!["sessions", "--yes", "rm", prefix]
        } else {
            vec!["sessions", "rm", prefix, "-y"]
        };
        let result = f.cmd(&args).output().unwrap();
        assert_eq!(result.status.success(), allowed, "{args:?} {result:?}");
        assert_eq!(first.exists(), !allowed);
        assert_eq!(trace.exists(), !allowed);
        assert_eq!(trash.is_dir(), allowed);
        assert_eq!(trash.join(".archived-trace").is_dir(), allowed);
        assert_eq!(
            root.join("sessions/shared-second").exists(),
            sibling.is_some()
        );
        rows.push(vec![
            i as u64,
            result.status.success() as u64,
            first.exists() as u64,
            trash.is_dir() as u64,
            trace.exists() as u64,
        ]);
    }
    super::design::observe("sessionSelection.json", &rows);
}

#[test]
fn readable_exports_recover_saved_output_and_count_only_command_lines() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        r#"{"tool_output_max_chars":4}"#,
    )
    .unwrap();
    let child = f.task(&["--allow-bash"]);
    reply(
        f.request("/responses"),
        200,
        bash(":\nfor i in {1..401}; do printf 'row-%03d\\n' \"$i\"; done"),
    );
    let mut req = f.request("/responses");
    assert!(
        body(&mut req)["input"]
            .to_string()
            .contains("chars truncated")
    );
    reply(req, 200, text("done"));
    success(child);
    let dir = super::runtime::session(&f);
    let id = dir.file_name().unwrap().to_str().unwrap();
    let export = |html| {
        let mut cmd = f.cmd(&["sessions", "export", id]);
        if html {
            cmd.arg("--html");
        }
        success(cmd.spawn().unwrap())
    };
    for (html, half) in [(false, 30), (true, 200)] {
        let out = export(html);
        assert!(!out.contains("full output:") && !out.contains("chars truncated"));
        // The second line of the command belongs to the header, never its output.
        assert_eq!(out.matches("row-%03d").count(), 1);
        assert_eq!(out.matches("row-").count(), 2 * half + 1);
        assert!(out.contains(&format!("row-{half:03}")));
        assert!(!out.contains(&format!("row-{:03}", half + 1)));
        assert!(out.contains(&format!("row-{:03}", 402 - half)));
        assert!(!out.contains(&format!("row-{:03}", 401 - half)));
        assert!(out.contains("row-401") && out.contains("[exit 0,"));
    }
    // A removed log may be replaced with an unrelated file. Keep the
    // shortened journal entry, omitting its private storage location.
    let log = fs::read_dir(dir.join("log/outputs"))
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    fs::remove_file(&log).unwrap();
    let other = f.home.path().join("other");
    fs::write(&other, "private unrelated text").unwrap();
    fs::hard_link(other, log).unwrap();
    for html in [false, true] {
        let out = export(html);
        assert!(out.contains("chars truncated") && out.contains("[exit 0,"));
        assert!(!out.contains("full output:") && !out.contains("private unrelated text"));
    }
}

#[test]
fn session_exports_preserve_existing_files_and_allow_retry() {
    use std::os::unix::fs::PermissionsExt;
    let f = Fixture::new();
    let transcript = json!({"items":[{"role":"user","content":"question"}]});
    let dir = saved(&f, "saved", json!([]), json!({}), transcript.clone());
    let mut rows = Vec::new();
    for (i, (args, name, format)) in [
        (
            vec!["--html", "-o", "one.json", "export", "saved"],
            "one.json",
            1,
        ),
        (
            vec!["export", "saved", "--json", "--output=two.html"],
            "two.html",
            2,
        ),
        (
            vec!["--output", "three.HTM", "export", "saved"],
            "three.HTM",
            1,
        ),
        (vec!["export", "saved", "-o", "four.md"], "four.md", 0),
        (vec!["--json", "export", "saved", "-o", "five"], "five", 2),
        (vec!["export", "--html", "saved", "-o", "six"], "six", 1),
    ]
    .into_iter()
    .enumerate()
    {
        let path = f.home.path().join(name);
        let result = f.cmd(&["sessions"]).args(&args).output().unwrap();
        assert!(result.status.success(), "{args:?} {result:?}");
        let bytes = fs::read(&path).unwrap();
        assert_eq!(path.metadata().unwrap().permissions().mode() & 0o777, 0o600);
        let actual = if bytes.starts_with(b"<!doctype html>") {
            1
        } else if bytes.starts_with(b"# ") {
            0
        } else {
            assert_eq!(bytes, transcript.to_string().as_bytes());
            2
        };
        assert_eq!(actual, format);
        rows.push(vec![i as u64, actual]);
    }
    for args in [
        vec!["--html", "export", "saved", "--json"],
        vec!["--yes", "export", "saved"],
        vec!["--output", "bad", "rm", "saved", "--yes"],
        vec!["rm", "saved", "--yes", "--all"],
        vec!["--limit", "30", "rm", "saved", "--yes"],
    ] {
        assert_eq!(
            f.cmd(&["sessions"])
                .args(args)
                .output()
                .unwrap()
                .status
                .code(),
            Some(2)
        );
        assert!(dir.is_dir());
        assert!(!f.home.path().join("bad").exists());
    }
    let path = f.home.path().join("retry.json");
    let export = || {
        f.cmd(&["sessions", "export", "saved", "-o", "retry.json"])
            .output()
            .unwrap()
            .status
            .success()
    };
    fs::remove_file(dir.join("transcript.json")).unwrap();
    assert!(!export());
    assert!(!path.exists());
    rows.push(vec![6, path.exists() as u64]);
    fs::write(dir.join("transcript.json"), transcript.to_string()).unwrap();
    assert!(export());
    assert_eq!(f.read("retry.json"), transcript);
    rows.push(vec![7, path.exists() as u64]);
    fs::write(&path, b"keep").unwrap();
    assert!(!export());
    assert_eq!(fs::read(&path).unwrap(), b"keep");
    rows.push(vec![8, (fs::read(path).unwrap() == b"keep") as u64]);
    super::design::observe("sessionExports.json", &rows);
}

#[test]
fn exports_skip_aliased_images_and_escape_carriage_return_fences() {
    let f = Fixture::new();
    let dir = saved(&f, "saved", json!([]), json!({}), json!([]));
    let folder = dir.join("images");
    fs::create_dir(&folder).unwrap();
    let other = f.home.path().join("unrelated.png");
    fs::write(&other, b"\x89PNG\r\n\x1a\nprivate").unwrap();
    fs::hard_link(other, folder.join("0001.png")).unwrap();
    fs::write(folder.join("0002.png"), b"GIF89aallowed").unwrap();
    let events = [
        json!({"kind":"user","text":"question","images":2}),
        json!({"kind":"tool_call","tool":"bash","args":{"command":"example"}}),
        json!({"kind":"tool_result","tool":"bash","result":"term\r````\r# literal output"}),
        json!({"kind":"assistant","text":"done"}),
    ];
    fs::write(
        dir.join("log/journal.jsonl"),
        events.map(|e| e.to_string()).join("\n"),
    )
    .unwrap();
    let html = success(
        f.cmd(&["sessions", "export", "saved", "--html"])
            .spawn()
            .unwrap(),
    );
    assert!(html.contains("data:image/gif") && html.contains("[Image unavailable offline]"));
    assert!(!html.contains("data:image/png"));
    let md = success(f.cmd(&["sessions", "export", "saved"]).spawn().unwrap());
    assert!(
        md.contains("`````console\n$ example\nterm\r````\r# literal output\n`````\n\n## Model")
    );
}
