//! Process-level tests of session state, interactive turns, tools and Git isolation.

// Rust guideline compliant 2026-08-12

use super::{Fixture, bash, body, design::observe, events, header, reply, success, text};
use serde_json::{Value, json};
use std::{
    fs,
    io::{BufRead, BufReader, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::{Duration, Instant},
};
use tiny_http::{Header, Response};

pub(super) const PNG: &str =
    "iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAQAAAC1HAwCAAAAC0lEQVR42mNk+A8AAQUBAScY42YAAAAASUVORK5CYII=";

#[test]
fn rewind_previews_then_reverts_only_agent_changes_and_undo_restores_them() {
    let f = Fixture::new();
    let root = repo(&f);
    for (n, cmd) in ["echo first > file", "echo second > file; echo new > added"]
        .iter()
        .enumerate()
    {
        let mut c = f.cmd(&["--api-base", &f.base, "--allow-bash", "-p", "first"]);
        if n == 1 {
            fs::write(root.join("mine"), "keep").unwrap();
            c = f.cmd(&["-c", "--allow-bash", "-p", "second"]);
        }
        let child = c.current_dir(&root).spawn().unwrap();
        reply(f.request("/responses"), 200, bash(cmd));
        reply(f.request("/responses"), 200, text("ok"));
        success(child);
    }
    let run = |line: &str| {
        let mut child = f
            .cmd(&["-c"])
            .current_dir(&root)
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        writeln!(child.stdin.take().unwrap(), "{line}\n/quit").unwrap();
        success(child)
    };
    let preview = run("/undo\n/rewind 1 files");
    assert!(
        preview.contains("added") && preview.contains("--yes"),
        "{preview}"
    );
    assert_eq!(fs::read_to_string(root.join("file")).unwrap(), "second\n");
    let before = git(&root, &["write-tree"]);
    run("/rewind 1 files --yes");
    assert_eq!(fs::read_to_string(root.join("file")).unwrap(), "original\n");
    assert!(!root.join("added").exists());
    assert_eq!(fs::read_to_string(root.join("mine")).unwrap(), "keep");
    assert_eq!(git(&root, &["write-tree"]), before);
    let items: Value =
        serde_json::from_slice(&fs::read(session(&f).join("transcript.json")).unwrap()).unwrap();
    assert_eq!(items["items"], json!([]));
    run("/undo --yes");
    assert_eq!(fs::read_to_string(root.join("file")).unwrap(), "second\n");
    assert!(root.join("added").exists());
}

#[test]
fn deduplicated_image_export_and_rejected_stream_recovery() {
    use base64::Engine;
    let f = Fixture::new();
    fs::write(
        f.home.path().join("a.png"),
        base64::engine::general_purpose::STANDARD
            .decode(PNG)
            .unwrap(),
    )
    .unwrap();
    let mut child = f
        .cmd(&["--api-base", &f.base, "--plain"])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    writeln!(stdin, "@a.png @\"./a.png\" <script>bad</script>").unwrap();
    let mut req = f.request("/responses");
    assert_eq!(
        body(&mut req)["input"][0]["content"]
            .as_array()
            .unwrap()
            .len(),
        2
    );
    reply(req, 200, text("first"));
    writeln!(stdin, "/export view.html\nnext\n/quit").unwrap();
    events(
        f.request("/responses"),
        json!({"type":"response.failed","response":{"error":{"code":"invalid_image","message":"invalid image data"}}}),
    );
    let mut req = f.request("/responses");
    let input = body(&mut req)["input"].to_string();
    assert!(
        !input.contains("input_image") && input.contains("Image removed") && input.contains("next"),
        "{input}"
    );
    reply(req, 200, text("recovered"));
    success(child);
    let html = fs::read_to_string(f.home.path().join("view.html")).unwrap();
    assert!(
        html.contains("<img ")
            && html.contains(PNG)
            && html.contains("&lt;script&gt;")
            && !html.contains("<script>")
    );
}

#[test]
fn websocket_continuation_consumes_a_steer_once_and_records_both_requests() {
    verify_steered_turn(false);
    verify_steered_turn(true);
}

fn verify_steered_turn(cutoff: bool) {
    use tokio_tungstenite::tungstenite::{Message, accept};
    use wait_timeout::ChildExt;
    let f = Fixture::new();
    let server = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    fs::write(
        f.home.path().join("config.json"),
        r#"{"mid_turn_steering":true}"#,
    )
    .unwrap();
    let pty = nix::pty::openpty(None, None).unwrap();
    let mut keys = fs::File::from(pty.master);
    let mut child = f
        .cmd(&[
            "--api-base",
            &format!("http://{}", server.local_addr().unwrap()),
        ])
        .stdin(Stdio::from(pty.slave))
        .spawn()
        .unwrap();
    writeln!(keys, "first").unwrap();
    let (tcp, _) = server.accept().unwrap();
    tcp.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
    let mut ws = accept(tcp).unwrap();
    let create: Value = serde_json::from_str(ws.read().unwrap().to_text().unwrap()).unwrap();
    assert_eq!(create["type"], "response.create");
    assert!(create.get("stream").is_none());
    let msg = |v: Value| Message::text(v.to_string());
    ws.send(msg(
        json!({"type":"response.created","response":{"id":"r1"}}),
    ))
    .unwrap();
    ws.send(msg(
        json!({"type":"response.output_text.delta","delta":"partial"}),
    ))
    .unwrap();
    writeln!(keys, "steer this").unwrap();
    let steer: Value = serde_json::from_str(ws.read().unwrap().to_text().unwrap()).unwrap();
    assert_eq!(
        steer,
        json!({"type":"response.steer","previous_response_id":"r1","input":"steer this"})
    );
    let mut first = measured("partial");
    if cutoff {
        first["status"] = json!("incomplete");
        first["incomplete_details"] = json!({"reason":"max_output_tokens"});
    }
    for packet in [
        json!({"type":"response.steer.accepted"}),
        json!({"type":if cutoff {"response.incomplete"} else {"response.completed"},"response":first}),
        json!({"type":"response.created","response":{"id":"r2"}}),
        json!({"type":"response.completed","response":measured("steered")}),
    ] {
        ws.send(msg(packet)).unwrap();
    }
    writeln!(keys, "/quit").unwrap();
    assert!(
        child
            .wait_timeout(Duration::from_secs(5))
            .unwrap()
            .unwrap()
            .success()
    );
    let data: Value =
        serde_json::from_slice(&fs::read(session(&f).join("transcript.json")).unwrap()).unwrap();
    let offset = usize::from(cutoff);
    if cutoff {
        assert!(
            data["items"][2]["content"][0]["text"]
                .as_str()
                .unwrap()
                .contains("max_output_tokens")
        );
    }
    assert_eq!(
        data["items"][2 + offset]["content"][0]["text"],
        "steer this"
    );
    assert_eq!(data["items"][3 + offset]["content"][0]["text"], "steered");
    assert_eq!(data["items"].as_array().unwrap().len(), 4 + offset);
    let meta: Value =
        serde_json::from_slice(&fs::read(session(&f).join(".state/meta.json")).unwrap()).unwrap();
    assert_eq!(meta["model_calls"], 2);
}

pub(super) fn session(f: &Fixture) -> PathBuf {
    fs::read_dir(f.home.path().join("sessions"))
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path()
}

fn measured(s: &str) -> Value {
    let mut v = text(s);
    v["usage"] = json!({"input_tokens":100,"output_tokens":50,"cost_usd":0.01});
    v
}

#[test]
fn resume_is_locked_forks_are_independent_and_journal_tracks_usage() {
    let f = Fixture::new();
    let child = f.task(&["--json"]);
    let mut req = f.request("/responses");
    let id = session(&f)
        .file_name()
        .unwrap()
        .to_str()
        .unwrap()
        .to_owned();
    let key = body(&mut req)["prompt_cache_key"]
        .as_str()
        .unwrap()
        .to_owned();
    assert_ne!(key, id);
    let uuid = uuid::Uuid::parse_str(&key).unwrap();
    assert_eq!(key, uuid.simple().to_string());
    assert_eq!(header(&req, "session_id"), Some(uuid.to_string().as_str()));
    let locked = f.cmd(&["--resume", &id, "-p", "racing"]).output().unwrap();
    assert!(!locked.status.success());
    assert!(String::from_utf8_lossy(&locked.stderr).contains("already in use"));
    reply(req, 200, measured("first"));
    let out = success(child);
    let events: Vec<Value> = out
        .lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect();
    assert_eq!(events[0]["type"], "session");
    assert_eq!(events.last().unwrap()["summary"], "first");
    let child = f.cmd(&["-c", "-p", "second"]).spawn().unwrap();
    let mut req = f.request("/responses");
    let b = body(&mut req);
    assert_eq!(b["prompt_cache_key"], key);
    assert_eq!(b["input"][1]["content"][0]["text"], "first");
    assert_eq!(b["input"][2]["content"][0]["text"], "second");
    reply(req, 200, measured("done"));
    success(child);
    let path = session(&f);
    let meta: Value =
        serde_json::from_slice(&fs::read(path.join(".state/meta.json")).unwrap()).unwrap();
    assert_eq!(meta["input_tokens"], 200);
    let original = fs::read(path.join("transcript.json")).unwrap();
    let child = f
        .cmd(&["--resume", &id[..8], "--fork", "-p", "third"])
        .spawn()
        .unwrap();
    let mut req = f.request("/responses");
    let b = body(&mut req);
    assert_ne!(b["prompt_cache_key"], key);
    assert_eq!(b["input"][4]["content"][0]["text"], "third");
    reply(req, 200, measured("forked"));
    success(child);
    let fork = fs::read_dir(path.parent().unwrap())
        .unwrap()
        .map(|e| e.unwrap().path())
        .find(|p| p != &path)
        .unwrap();
    let meta: Value =
        serde_json::from_slice(&fs::read(fork.join(".state/meta.json")).unwrap()).unwrap();
    assert_eq!(meta["input_tokens"], 300);
    assert_eq!(b["prompt_cache_key"], meta["session_id"]);
    assert_eq!(fs::read(path.join("transcript.json")).unwrap(), original);
    assert!(success(f.cmd(&["stats"]).spawn().unwrap()).contains("3 calls · 300 input"));
    success(
        f.cmd(&["sessions", "rename", &id, "story"])
            .spawn()
            .unwrap(),
    );
    assert!(success(f.cmd(&["sessions"]).spawn().unwrap()).contains("story"));
    success(
        f.cmd(&["sessions", "export", &id, "-o", "page.html"])
            .spawn()
            .unwrap(),
    );
    assert!(
        fs::read_to_string(f.home.path().join("page.html"))
            .unwrap()
            .contains("first")
    );
    success(
        f.cmd(&["sessions", "export", &id, "-o", "notes.md"])
            .spawn()
            .unwrap(),
    );
    let notes = fs::read_to_string(f.home.path().join("notes.md")).unwrap();
    assert!(notes.starts_with("# story\n"));
    assert!(notes.contains("## Model\n\nfirst"));
    assert!(notes.contains("## You\n\nsecond"));
    assert!(!notes.contains("forked"));
    assert!(notes.contains("2 model calls · 0 tool calls · input 200 tokens"));
    assert_eq!(
        success(f.cmd(&["sessions", "export", &id]).spawn().unwrap()),
        notes
    );
    assert_eq!(
        success(
            f.cmd(&["sessions", "export", &id, "--json"])
                .spawn()
                .unwrap()
        )
        .as_bytes(),
        original
    );
    assert!(
        !f.cmd(&["sessions", "rm", &id])
            .output()
            .unwrap()
            .status
            .success()
    );
    success(f.cmd(&["sessions", "rm", &id, "--yes"]).spawn().unwrap());
    assert!(f.home.path().join("trash").join(id).is_dir());
}

#[test]
fn retries_do_not_execute_incomplete_tools_and_assembled_items_survive() {
    let f = Fixture::new();
    let child = f.task(&["--allow-bash", "--json"]);
    reply(f.request("/responses"), 503, json!({}));
    events(
        f.request("/responses"),
        json!({"type":"response.output_item.done","item":bash("touch bad")["output"][0]}),
    );
    let req = f.request("/responses");
    let packets = [
        json!({"type":"response.output_item.done","output_index":0,"item":bash("printf x >> once")["output"][0]}),
        json!({"type":"response.completed","response":{"status":"completed","output":[]}}),
    ];
    req.respond(Response::from_string(format!(
        "data: {}\n\ndata: {}\n\n",
        packets[0], packets[1]
    )))
    .unwrap();
    let mut req = f.request("/responses");
    assert_eq!(body(&mut req)["input"][2]["type"], "function_call_output");
    reply(req, 200, text("ok"));
    let out = success(child);
    assert_eq!(out.matches("\"type\":\"retry\"").count(), 2);
    assert_eq!(fs::read(f.home.path().join("once")).unwrap(), b"x");
    assert!(!f.home.path().join("bad").exists());
}

// Identify the observed message order independently of native JSON layout.
fn compacted_history(f: &Fixture, input: &Value, labels: &[&str]) -> Vec<u64> {
    let dir = session(f);
    let meta: Value =
        serde_json::from_slice(&fs::read(dir.join(".state/meta.json")).unwrap()).unwrap();
    let archives = fs::read_dir(dir.join("log/outputs"))
        .unwrap()
        .filter(|entry| {
            entry
                .as_ref()
                .unwrap()
                .file_name()
                .to_string_lossy()
                .starts_with("compaction-")
        })
        .count();
    let mut row = vec![
        meta["turn"].as_u64().unwrap(),
        meta["model_calls"].as_u64().unwrap(),
        archives as u64,
    ];
    for item in input.as_array().unwrap() {
        let contents = item["content"].to_string();
        for (i, label) in labels.iter().enumerate() {
            if contents.contains(label) {
                row.push(i as u64);
            }
        }
    }
    row
}

#[test]
fn context_overflow_archives_history_and_retains_the_latest_task() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        r#"{"compaction":{"keep_recent_tokens":1}}"#,
    )
    .unwrap();
    let child = f.task(&[]);
    reply(f.request("/responses"), 200, text(&"x".repeat(30000)));
    success(child);
    let child = f.cmd(&["-c", "-p", "new instruction"]).spawn().unwrap();
    reply(
        f.request("/responses"),
        400,
        json!({"error":{"code":"context_length_exceeded"}}),
    );
    let mut summary = f.request("/responses");
    let prompt = body(&mut summary);
    assert_eq!(prompt["tools"], json!([]));
    assert!(
        prompt["instructions"]
            .as_str()
            .unwrap()
            .contains("summarization")
    );
    assert!(!prompt["input"].to_string().contains("new instruction"));
    reply(summary, 200, measured("old task summarized"));
    let mut req = f.request("/responses");
    let b = body(&mut req);
    let input = b["input"].to_string();
    assert!(input.contains("old task summarized"));
    assert!(input.contains("new instruction") && input.len() < 3000);
    reply(req, 200, text("ok"));
    success(child);
    let row = compacted_history(
        &f,
        &b["input"],
        &["old task summarized", "new instruction", &"x".repeat(500)],
    );
    assert_eq!(row[2], 1);
    observe("overflow.json", &[row]);
}

#[test]
fn spending_limit_and_interrupt_stop_before_another_request() {
    let f = Fixture::new();
    let child = f.task(&["--allow-bash", "--max-cost-usd", "0.01"]);
    let mut tool = bash("true");
    tool["usage"] = json!({"input_tokens":100,"output_tokens":20,"cost_usd":0.02});
    reply(f.request("/responses"), 200, tool);
    let out = child.wait_with_output().unwrap();
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("cost limit"));
    let child = f.task(&[]);
    let _held = f.request("/responses");
    nix::sys::signal::kill(
        nix::unistd::Pid::from_raw(child.id() as i32),
        nix::sys::signal::Signal::SIGINT,
    )
    .unwrap();
    assert_eq!(child.wait_with_output().unwrap().status.code(), Some(130));
}

#[test]
fn interactive_input_streams_before_completion_and_supports_commands() {
    let f = Fixture::new();
    let mut child = f
        .cmd(&["--api-base", &f.base])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    writeln!(stdin, "/effort low\nquestion").unwrap();
    let mut req = f.request("/responses");
    assert_eq!(body(&mut req)["reasoning"]["effort"], "low");
    let mut stdout = BufReader::new(child.stdout.take().unwrap());
    let mut line = String::new();
    stdout.read_line(&mut line).unwrap();
    assert!(line.contains("low"));
    let packet = json!({"type":"response.output_text.delta","delta":"live\n"});
    let done = json!({"type":"response.completed","response":text("live\n")});
    req.respond(
        Response::from_string(format!("data: {packet}\n\ndata: {done}\n\n")).with_header(
            tiny_http::Header::from_bytes("Content-Type", "text/event-stream").unwrap(),
        ),
    )
    .unwrap();
    line.clear();
    stdout.read_line(&mut line).unwrap();
    assert_eq!(line, "live\n");
    writeln!(stdin, "follow up\n/quit").unwrap();
    let mut req = f.request("/responses");
    assert_eq!(
        body(&mut req)["input"][2]["content"][0]["text"],
        "follow up"
    );
    reply(req, 200, text("done"));
    success(child);
}
pub(super) fn git(dir: &Path, args: &[&str]) -> String {
    let out = Command::new("git")
        .current_dir(dir)
        .env_clear()
        .env("PATH", "/usr/bin:/bin")
        .env("HOME", dir)
        .args([
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.invalid",
        ])
        .args(args)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap().trim().to_string()
}

fn repo(f: &Fixture) -> PathBuf {
    let root = f.home.path().join("repo");
    fs::create_dir(&root).unwrap();
    git(&root, &["init", "-b", "main"]);
    git(&root, &["config", "user.email", "test@example.invalid"]);
    git(&root, &["config", "user.name", "Test"]);
    fs::write(root.join("file"), "original\n").unwrap();
    git(&root, &["add", "file"]);
    git(&root, &["commit", "-m", "initial"]);
    root
}

#[test]
fn worktree_merge_requires_clean_main_and_keeps_the_branch_on_removal() {
    let f = Fixture::new();
    let root = repo(&f);
    let checkout = success(
        f.cmd(&["worktree", "add", "task/a"])
            .current_dir(&root)
            .spawn()
            .unwrap(),
    );
    let branch = Path::new(checkout.trim());
    fs::write(branch.join("file"), "from task\n").unwrap();
    git(branch, &["commit", "-am", "task"]);
    fs::write(root.join("untracked"), "mine").unwrap();
    assert!(
        !f.cmd(&["worktree", "merge"])
            .current_dir(branch)
            .status()
            .unwrap()
            .success()
    );
    assert_eq!(fs::read_to_string(root.join("file")).unwrap(), "original\n");
    fs::remove_file(root.join("untracked")).unwrap();
    success(
        f.cmd(&["worktree", "merge"])
            .current_dir(branch)
            .spawn()
            .unwrap(),
    );
    assert_eq!(
        fs::read_to_string(root.join("file")).unwrap(),
        "from task\n"
    );
    success(
        f.cmd(&["worktree", "remove", checkout.trim()])
            .current_dir(&root)
            .spawn()
            .unwrap(),
    );
    assert!(!branch.exists());
    assert!(git(&root, &["branch", "--list"]).contains("task/a"));
}

#[test]
fn fork_inherits_a_legacy_private_snapshot_repository_without_sharing_undo() {
    let f = Fixture::new();
    let root = repo(&f);
    let child = f
        .cmd(&["--api-base", &f.base, "--allow-bash", "-p", "edit"])
        .current_dir(&root)
        .spawn()
        .unwrap();
    reply(f.request("/responses"), 200, bash("echo changed > file"));
    reply(f.request("/responses"), 200, text("ok"));
    success(child);
    let parent = session(&f);
    let original_index = fs::read(parent.join("snapshots.json")).unwrap();
    let shared = fs::read_dir(f.home.path().join("snapshots"))
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    fs::rename(shared, parent.join("snapshots.git")).unwrap();

    let mut fork = f
        .cmd(&["-c", "--fork"])
        .current_dir(&root)
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    writeln!(fork.stdin.take().unwrap(), "/diff\n/undo --yes\n/quit").unwrap();
    let out = success(fork);
    assert!(out.contains("+changed"), "{out}");
    assert_eq!(fs::read_to_string(root.join("file")).unwrap(), "original\n");
    assert_eq!(
        fs::read(parent.join("snapshots.json")).unwrap(),
        original_index
    );
    assert!(parent.join("snapshots.git/HEAD").is_file());
}

#[test]
fn snapshots_keep_the_index_and_refuse_conflicting_later_edits() {
    let f = Fixture::new();
    let root = repo(&f);
    fs::write(root.join("file"), "staged\n").unwrap();
    git(&root, &["add", "file"]);
    fs::write(root.join("file"), "unstaged\n").unwrap();
    let child = f
        .cmd(&["--api-base", &f.base, "--allow-bash", "-p", "edit"])
        .current_dir(&root)
        .spawn()
        .unwrap();
    reply(
        f.request("/responses"),
        200,
        bash("echo changed > file; touch added"),
    );
    reply(f.request("/responses"), 200, text("ok"));
    success(child);
    let undo = || {
        let mut child = f
            .cmd(&["-c"])
            .current_dir(&root)
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        writeln!(child.stdin.take().unwrap(), "/diff\n/undo --yes\n/quit").unwrap();
        child.wait_with_output().unwrap()
    };
    fs::write(root.join("file"), "later edit\n").unwrap();
    let out = undo();
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("Undo refused"),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(root.join("added").exists());
    fs::write(root.join("file"), "changed\n").unwrap();
    let out = undo();
    assert!(String::from_utf8_lossy(&out.stdout).contains("+changed"));
    assert_eq!(fs::read_to_string(root.join("file")).unwrap(), "unstaged\n");
    assert_eq!(git(&root, &["show", ":file"]), "staged");
    assert!(!root.join("added").exists());
}

#[test]
fn trusted_skills_override_personal_and_commands_expand_arguments() {
    let f = Fixture::new();
    let repo = repo(&f);
    for (path, name, desc) in [
        (f.home.path().join("skills/foo"), "foo", "personal"),
        (repo.join(".agents/skills/foo"), "foo", "repository"),
        (
            repo.join(".freehand/skills/manual"),
            "manual",
            "private-description",
        ),
    ] {
        fs::create_dir_all(&path).unwrap();
        fs::write(path.join("SKILL.md"),format!("---\nname: {name}\ndescription: >\n  {desc}\ndisable-model-invocation: {}\n---\nprivate skill body",name=="manual")).unwrap();
    }
    let commands = repo.join(".coder/commands");
    fs::create_dir_all(&commands).unwrap();
    fs::write(
        commands.join("fix.md"),
        "---\ndescription: test\n---\nSolve $ARGUMENTS",
    )
    .unwrap();
    let before = success(f.cmd(&["skills"]).current_dir(&repo).spawn().unwrap());
    assert!(before.contains("personal") && !before.contains("repository"));
    success(f.cmd(&["trust"]).current_dir(&repo).spawn().unwrap());
    for (task, needle) in [
        ("/fix issue 34", "Solve issue 34"),
        ("/manual now", "manual/SKILL.md"),
    ] {
        let child = f
            .cmd(&["--api-base", &f.base, "--allow-bash", "-p", task])
            .current_dir(&repo)
            .spawn()
            .unwrap();
        let mut req = f.request("/responses");
        let b = body(&mut req);
        let message = b["input"][0]["content"][0]["text"].as_str().unwrap();
        assert!(message.contains(needle) && message.contains("foo: repository"));
        assert!(
            !message.contains("private-description") && !message.contains("private skill body")
        );
        reply(req, 200, text("ok"));
        success(child);
    }
}

#[test]
fn stdio_mcp_expands_env_declines_sampling_and_paginates() {
    let f = Fixture::new();
    let script = r#"read -r init
echo '{"jsonrpc":"2.0","id":1,"result":{"protocolVersion":"2025-06-18"}}'
read -r ready
read -r list
echo '{"jsonrpc":"2.0","id":99,"method":"sampling/createMessage"}'
read -r rejection
case "$rejection" in *-32601*) ;; *) exit 1;; esac
echo '{"jsonrpc":"2.0","id":2,"result":{"tools":[{"name":"one"}],"nextCursor":"page2"}}'
read -r next
case "$next" in *page2*) ;; *) exit 2;; esac
echo '{"jsonrpc":"2.0","id":3,"result":{"tools":[{"name":"'"$VALUE"'"}]}}'"#;
    success(
        f.cmd(&[
            "mcp",
            "add",
            "local",
            "--env",
            "VALUE=${SERVER_NAME}",
            "--",
            "/bin/sh",
            "-c",
            script,
        ])
        .spawn()
        .unwrap(),
    );
    let out = success(
        f.cmd(&["mcp", "tools", "local", "--json"])
            .env("SERVER_NAME", "two")
            .spawn()
            .unwrap(),
    );
    let list: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(list, json!([{"name":"one"},{"name":"two"}]));
    success(f.cmd(&["mcp", "remove", "local"]).spawn().unwrap());
    assert!(!success(f.cmd(&["mcp"]).spawn().unwrap()).contains("local"));
}

#[test]
fn http_mcp_preserves_session_and_protocol_and_keeps_secrets_out_of_context() {
    let f = Fixture::new();
    success(
        f.cmd(&[
            "mcp",
            "add",
            "calendar",
            "--url",
            &format!("{}/mcp", f.base),
            "--header",
            "Authorization=Bearer ${CAL_TOKEN}",
        ])
        .spawn()
        .unwrap(),
    );
    let child = f
        .cmd(&["mcp", "call", "calendar", "day", r#"{"day":1}"#])
        .env("CAL_TOKEN", "dummy")
        .spawn()
        .unwrap();
    let mut req = f.request("/mcp");
    assert_eq!(header(&req, "Authorization"), Some("Bearer dummy"));
    assert_eq!(body(&mut req)["method"], "initialize");
    req.respond(
        Response::from_string(
            r#"{"jsonrpc":"2.0","id":1,"result":{"protocolVersion":"2025-06-18"}}"#,
        )
        .with_header(tiny_http::Header::from_bytes("Mcp-Session-Id", "test-session").unwrap()),
    )
    .unwrap();
    let mut req = f.request("/mcp");
    assert_eq!(body(&mut req)["method"], "notifications/initialized");
    req.respond(Response::empty(202)).unwrap();
    let mut req = f.request("/mcp");
    assert_eq!(header(&req, "Mcp-Session-Id"), Some("test-session"));
    assert_eq!(header(&req, "MCP-Protocol-Version"), Some("2025-06-18"));
    assert_eq!(
        body(&mut req)["params"],
        json!({"name":"day","arguments":{"day":1}})
    );
    events(
        req,
        json!({"id":2,"result":{"content":[{"type":"text","text":"meeting"}]}}),
    );
    assert_eq!(success(child), "meeting\n");
    let child = f.task(&["--allow-bash"]);
    let mut req = f.request("/responses");
    let b = body(&mut req);
    assert_eq!(b["tools"].as_array().unwrap().len(), 1);
    assert!(b.to_string().contains("calendar") && !b.to_string().contains("CAL_TOKEN"));
    reply(req, 200, text("ok"));
    success(child);
}
#[test]
#[ignore = "requires the reference checkout and Python 3"]
fn reference_parity_for_streamed_bash_turn() {
    let f = Fixture::new();
    let reference =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("external/FreeHand-main/src/freehand");
    let copy = f.home.path().join("python");
    let runtime = copy.join("src");
    fs::create_dir_all(&runtime).unwrap();
    for entry in fs::read_dir(reference.join("runtime")).unwrap() {
        let file = entry.unwrap().path();
        if file.extension().is_some_and(|ext| ext == "py") {
            fs::copy(&file, runtime.join(file.file_name().unwrap())).unwrap();
        }
    }
    fs::copy(reference.join("prompt.md"), copy.join("prompt.md")).unwrap();
    fs::write(
        copy.join("config.json"),
        json!({
            "model":"gpt-6.3-astra","reasoning_effort":"high","api_base":f.base,
            "workdir":copy,"request_max_retries":0,"stream_max_retries":0,"status_line":false
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        f.home.path().join("config.json"),
        r#"{"status_line":false}"#,
    )
    .unwrap();
    let run = |child: std::process::Child| {
        let mut requests = Vec::new();
        for (index, item) in [
            bash("printf proof | tee once"),
            text("half a"),
            text("verified"),
        ]
        .into_iter()
        .enumerate()
        {
            let mut req = f.request("/responses");
            requests.push(body(&mut req));
            let mut envelope = json!({"status":"completed","output":[],"usage":{"input_tokens":110,"output_tokens":5}});
            if index <= 1 {
                envelope["status"] = json!("incomplete");
                envelope["incomplete_details"] = json!({"reason":"max_output_tokens"});
            }
            let packets = [
                json!({"type":"response.output_item.done","output_index":0,"item":item["output"][0]}),
                json!({"type":if index <= 1 {"response.incomplete"} else {"response.completed"},"response":envelope}),
            ];
            req.respond(
                Response::from_string(format!("data: {}\n\ndata: {}\n\n", packets[0], packets[1]))
                    .with_header(
                        tiny_http::Header::from_bytes("Content-Type", "text/event-stream").unwrap(),
                    ),
            )
            .unwrap();
        }
        (requests, success(child))
    };
    let (rust, answer) = run(f.task(&["--allow-bash"]));
    let dir = session(&f).canonicalize().unwrap();
    fs::write(
        copy.join("task.md"),
        rust[0]["input"][0]["content"][0]["text"].as_str().unwrap(),
    )
    .unwrap();
    let python = Command::new("python3")
        .env_clear()
        .env("PATH", std::env::var_os("PATH").unwrap())
        .env("HOME", f.home.path())
        .env("FREEHAND_SESSION", &copy)
        .current_dir(&copy)
        .args(["-B", "src/agent.py"])
        .stdin(Stdio::null())
        .stderr(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let (original, _) = run(python);
    let read = |dir: &Path, name: &str| -> Value {
        serde_json::from_slice(&fs::read(dir.join(name)).unwrap()).unwrap()
    };
    let expected = read(&copy, ".state/meta.json");
    let actual = read(&dir, ".state/meta.json");
    assert_eq!(expected["finish_summary"], answer.trim());
    for key in ["input_tokens", "output_tokens", "turn", "status"] {
        assert_eq!(actual[key], expected[key], "{key}");
    }
    for (a, b) in rust.iter().zip(&original) {
        for key in ["model", "stream", "store", "parallel_tool_calls"] {
            assert_eq!(a[key], b[key], "{key}");
        }
        assert_eq!(a["reasoning"]["effort"], b["reasoning"]["effort"]);
        assert_eq!(a["tools"][0]["name"], b["tools"][0]["name"]);
        assert_eq!(
            a["instructions"]
                .as_str()
                .unwrap()
                .trim()
                .replace(dir.to_str().unwrap(), "<session>"),
            b["instructions"]
                .as_str()
                .unwrap()
                .trim()
                .replace(copy.to_str().unwrap(), "<session>")
        );
        assert_eq!(
            a["input"][0]["content"][0]["text"],
            b["input"][0]["content"][0]["text"]
        );
    }
    let actual = read(&dir, "transcript.json");
    let expected = read(&copy, "transcript.json");
    for (a, b) in [
        (&rust[1]["input"], &original[1]["input"]),
        (&actual["items"], &expected["items"]),
    ] {
        assert_eq!(a.as_array().unwrap().len(), b.as_array().unwrap().len());
        assert_eq!(a[1], b[1]);
        assert_eq!(a[2]["call_id"], b[2]["call_id"]);
        for items in [a, b] {
            assert!(items[2]["output"].as_str().unwrap().contains("proof"));
        }
    }
    // The partial response and cutoff note must reach the next request in order.
    assert_eq!(
        rust[2]["input"].as_array().unwrap()[3..],
        original[2]["input"].as_array().unwrap()[3..]
    );
    assert_eq!(
        actual["items"].as_array().unwrap()[3..],
        expected["items"].as_array().unwrap()[3..]
    );
    assert_eq!(
        fs::read(copy.join("once")).unwrap(),
        fs::read(f.home.path().join("once")).unwrap()
    );
}
#[test]
fn terminal_steering_live_output_and_interrupt() {
    use nix::{
        pty::openpty,
        sys::signal::{Signal, kill},
        unistd::Pid,
    };
    use std::sync::mpsc;
    use wait_timeout::ChildExt;
    let f = Fixture::new();
    let terminal = openpty(None, None).unwrap();
    let mut keys = fs::File::from(terminal.master);
    let mut child = f
        .cmd(&["--api-base", &f.base, "--allow-bash"])
        .stdin(Stdio::from(terminal.slave))
        .spawn()
        .unwrap();
    let (tx, rx) = mpsc::channel();
    let stdout = child.stdout.take().unwrap();
    std::thread::spawn(move || {
        for line in BufReader::new(stdout).lines().map_while(Result::ok) {
            if tx.send(line).is_err() {
                break;
            }
        }
    });
    let (tx, stderr) = mpsc::channel();
    let err = child.stderr.take().unwrap();
    std::thread::spawn(move || {
        for line in BufReader::new(err).lines().map_while(Result::ok) {
            if tx.send(line).is_err() {
                break;
            }
        }
    });
    writeln!(keys, "initial").unwrap();
    let mut req = f.request("/responses");
    let _ = body(&mut req);
    let mut stream = req.into_writer();
    let timeout = Duration::from_secs(4);
    let packet = json!({"type":"response.output_text.delta","delta":"first delta\n"});
    write!(stream,"HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nConnection: close\r\n\r\ndata: {packet}\n\n").unwrap();
    stream.flush().unwrap();
    assert_eq!(rx.recv_timeout(timeout).unwrap(), "first delta");
    writeln!(keys, "please double-check").unwrap();
    let done = json!({"type":"response.completed","response":bash("sleep 0.1")});
    write!(stream, "data: {done}\n\n").unwrap();
    stream.flush().unwrap();
    drop(stream);
    let mut req = f.request("/responses");
    let b = body(&mut req);
    assert!(b["input"].to_string().contains("please double-check"));
    let mut tool = bash("echo running; sleep 15; touch late");
    tool["output"][0]["call_id"] = json!("second");
    reply(req, 200, tool);
    while stderr.recv_timeout(timeout).unwrap() != "running" {}
    kill(Pid::from_raw(child.id() as i32), Signal::SIGINT).unwrap();
    while !stderr
        .recv_timeout(timeout)
        .unwrap()
        .contains("Interrupted")
    {}
    writeln!(keys, "resume now").unwrap();
    let mut req = f.request("/responses");
    let b = body(&mut req);
    assert!(b["input"].to_string().contains("resume now"));
    reply(req, 200, text("ok"));
    writeln!(keys, "/quit").unwrap();
    assert!(child.wait_timeout(timeout).unwrap().unwrap().success());
    assert!(!f.home.path().join("late").exists());
}
#[test]
fn timeout_while_waiting_for_headers_and_retry_budget() {
    let f = Fixture::new();
    let child = f.task(&["--timeout-s", "1"]);
    let _held = f.request("/responses");
    let start = Instant::now();
    let out = child.wait_with_output().unwrap();
    assert!(!out.status.success());
    assert!(start.elapsed() < Duration::from_secs(4));
    assert!(String::from_utf8_lossy(&out.stderr).contains("time limit"));
    fs::write(
        f.home.path().join("config.json"),
        r#"{"retry_budget_s":0.5}"#,
    )
    .unwrap();
    let child = f.task(&[]);
    f.request("/responses")
        .respond(
            Response::empty(429)
                .with_header(tiny_http::Header::from_bytes("Retry-After", "5").unwrap()),
        )
        .unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(String::from_utf8_lossy(&out.stderr).contains("429"));
    assert!(!out.status.success());
}

#[test]
fn stream_chat_and_anthropic_tool_arguments_in_fragments() {
    for provider in ["openai-chat", "anthropic"] {
        let f = Fixture::new();
        let chat = provider == "openai-chat";
        let path = if chat {
            "/chat/completions"
        } else {
            "/v1/messages"
        };
        let child = f.task(&["--allow-bash", "--provider", provider, "--model", "local"]);
        let stream = |req: tiny_http::Request, events: Vec<Value>| {
            let mut text = String::new();
            for e in events {
                text.push_str(&format!("data: {e}\r\n\r\n"));
            }
            if chat {
                text.push_str("data: [DONE]\n\n");
            }
            req.respond(Response::from_string(text).with_header(
                tiny_http::Header::from_bytes("Content-Type", "text/event-stream").unwrap(),
            ))
            .unwrap();
        };
        let mut req = f.request(path);
        assert_eq!(body(&mut req)["stream"], true);
        let start =
            json!({"type":"message_start","message":{"content":[],"usage":{"input_tokens":25}}});
        let stop = json!({"type":"message_stop"});
        let first = r#"{"command":"printf "#;
        let last = r#"fragments"}"#;
        if chat {
            stream(
                req,
                vec![
                    json!({"choices":[{"delta":{"tool_calls":[{"index":0,"id":"1","function":{"name":"bash","arguments":first}}]}}]}),
                    json!({"choices":[{"delta":{"tool_calls":[{"index":0,"function":{"arguments":last}}]},"finish_reason":"tool_calls"}]}),
                    json!({"choices":[],"usage":{"prompt_tokens":25,"completion_tokens":7}}),
                ],
            );
        } else {
            stream(
                req,
                vec![
                    start.clone(),
                    json!({"type":"content_block_start","content_block":{"type":"tool_use","id":"1","name":"bash","input":{}}}),
                    json!({"type":"content_block_delta","delta":{"partial_json":first}}),
                    json!({"type":"content_block_delta","delta":{"partial_json":last}}),
                    json!({"type":"content_block_stop"}),
                    json!({"type":"message_delta","delta":{"stop_reason":"tool_use"},"usage":{"output_tokens":7}}),
                    stop.clone(),
                ],
            );
        }
        let mut req = f.request(path);
        let messages = body(&mut req)["messages"].take();
        let output = if chat {
            &messages[3]["content"]
        } else {
            &messages[2]["content"][0]["content"]
        };
        assert!(output.as_str().unwrap().starts_with("fragments\n[exit 0"));
        if chat {
            stream(
                req,
                vec![
                    json!({"choices":[{"delta":{"content":"okay"},"finish_reason":"stop"}]}),
                    json!({"choices":[],"usage":{"prompt_tokens":25,"completion_tokens":7}}),
                ],
            );
        } else {
            stream(
                req,
                vec![
                    start,
                    json!({"type":"content_block_start","content_block":{"type":"text","text":""}}),
                    json!({"type":"content_block_delta","delta":{"text":"okay"}}),
                    json!({"type":"content_block_stop"}),
                    json!({"type":"message_delta","delta":{"stop_reason":"end_turn"},"usage":{"output_tokens":7}}),
                    stop,
                ],
            );
        }
        assert_eq!(success(child), "okay\n");
        let meta: Value =
            serde_json::from_slice(&fs::read(session(&f).join(".state/meta.json")).unwrap())
                .unwrap();
        assert_eq!(meta["input_tokens"], 50);
        assert_eq!(meta["output_tokens"], 14);
    }
}

#[test]
fn worktree_task_resumes_from_main_without_changing_main_files() {
    let f = Fixture::new();
    let root = repo(&f);
    let child = f
        .cmd(&[
            "--api-base",
            &f.base,
            "--worktree",
            "task/temp",
            "--allow-bash",
            "-p",
            "change",
        ])
        .current_dir(&root)
        .spawn()
        .unwrap();
    reply(f.request("/responses"), 200, bash("echo modified > file"));
    reply(f.request("/responses"), 200, text("done"));
    success(child);
    let record: Value =
        serde_json::from_slice(&fs::read(session(&f).join("session.json")).unwrap()).unwrap();
    let path = Path::new(record["cwd"].as_str().unwrap());
    assert_eq!(git(path, &["branch", "--show-current"]), "task/temp");
    assert_eq!(fs::read_to_string(path.join("file")).unwrap(), "modified\n");
    assert_eq!(fs::read_to_string(root.join("file")).unwrap(), "original\n");
    let child = f
        .cmd(&["-c", "--allow-bash", "-p", "verify"])
        .current_dir(&root)
        .spawn()
        .unwrap();
    let mut command = bash("cat file");
    command["output"][0]["call_id"] = json!("verify");
    reply(f.request("/responses"), 200, command);
    let mut req = f.request("/responses");
    assert!(
        body(&mut req)["input"]
            .to_string()
            .contains("modified\\n[exit 0")
    );
    reply(req, 200, text("verified"));
    success(child);
}
#[test]
fn persistent_mcp_reuses_stdio_and_shuts_down_after_removal() {
    use std::os::unix::net::UnixStream;
    // Keep the worker in a short, discoverable home on both macOS and Linux.
    let f = Fixture {
        home: tempfile::tempdir_in("/tmp").unwrap(),
        ..Fixture::new()
    };
    let mut rows = vec![];
    let script = r#"echo $$ >> starts
read -r init
echo '{"jsonrpc":"2.0","id":1,"result":{"protocolVersion":"2025-06-18"}}'
read -r ready
id=1
while read -r request; do
    id=$((id+1))
    case "$request" in *hello*) ;; *) exit 1;; esac
    echo '{"jsonrpc":"2.0","id":'"$id"',"result":{"content":[{"type":"text","text":"run '"$id"'"}]}}'
done"#;
    success(
        f.cmd(&[
            "mcp",
            "add",
            "reuse",
            "--persistent",
            "--",
            "/bin/sh",
            "-c",
            script,
        ])
        .spawn()
        .unwrap(),
    );
    for i in 2..=3 {
        let mut child = f
            .cmd(&["mcp", "call", "reuse", "hello", "-", "--timeout", "3"])
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        writeln!(child.stdin.take().unwrap(), r#"{{"msg":"hello"}}"#).unwrap();
        assert_eq!(success(child), format!("run {i}\n"));
        if i == 2 {
            let path = fs::read_dir(f.home.path().join("mcp"))
                .unwrap()
                .map(|e| e.unwrap().path())
                .find(|p| p.extension().is_some_and(|ext| ext == "sock"))
                .unwrap();
            let ping = b"{\"op\":\"ping\"}\n";
            for (split, delay) in [(0, 0), (0, 120), (6, 120), (ping.len() - 1, 120)] {
                let attempt = || -> std::io::Result<bool> {
                    let mut conn = UnixStream::connect(&path)?;
                    conn.set_read_timeout(Some(Duration::from_secs(2)))?;
                    conn.write_all(&ping[..split])?;
                    std::thread::sleep(Duration::from_millis(delay));
                    conn.write_all(&ping[split..])?;
                    // The newline must suffice while our write side remains open.
                    let mut line = String::new();
                    BufReader::new(conn).read_line(&mut line)?;
                    Ok(serde_json::from_str::<Value>(&line).ok() == Some(json!({"ok":true})))
                };
                rows.push(vec![
                    split as u64,
                    delay,
                    u64::from(
                        attempt().unwrap_or_else(|e| {
                            panic!("ping split at {split} after {delay} ms: {e}")
                        }),
                    ),
                ]);
            }
        }
    }
    let starts = fs::read_to_string(f.home.path().join("starts")).unwrap();
    assert_eq!(starts.lines().count(), 1);
    let pid = nix::unistd::Pid::from_raw(starts.trim().parse().unwrap());
    success(f.cmd(&["mcp", "remove", "reuse"]).spawn().unwrap());
    let start = Instant::now();
    while nix::sys::signal::kill(pid, None).is_ok() {
        assert!(start.elapsed() < Duration::from_secs(4));
        std::thread::sleep(Duration::from_millis(50));
    }
    assert!(fs::read_dir(f.home.path()).unwrap().all(|e| {
        !e.unwrap()
            .file_name()
            .to_string_lossy()
            .ends_with(".socket")
    }));
    assert!(rows.iter().all(|r| r[2] == 1), "{rows:?}");
    super::design::observe("framing.json", &rows);
}
fn reference_command(f: &Fixture, script: &str) -> Command {
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("external/FreeHand-main/src/freehand");
    let dst = f.home.path().join("freehand");
    fs::create_dir_all(dst.join("runtime")).unwrap();
    for name in [
        "__init__.py",
        "session.py",
        "prompt.md",
        "modelmetadata.py",
        "model-metadata.json",
        "snapshots.py",
        "export.py",
    ] {
        fs::copy(src.join(name), dst.join(name)).unwrap();
    }
    for entry in fs::read_dir(src.join("runtime")).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_some_and(|v| v == "py") {
            fs::copy(&path, dst.join("runtime").join(path.file_name().unwrap())).unwrap();
        }
    }
    let mut command = Command::new("python3");
    command
        .env_clear()
        .env("HOME", f.home.path())
        .env("PATH", std::env::var_os("PATH").unwrap())
        .env("BASE", &f.base)
        .current_dir(f.home.path())
        .args(["-B", "-c"])
        .arg(format!(
            "from pathlib import Path\nfrom freehand.runtime import auth\nauth.home = Path.cwd\n{script}"
        ))
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    command
}

#[test]
#[ignore = "requires the reference checkout and Python 3"]
fn reference_parity_round_trip_and_shared_lock() {
    let f = Fixture::new();
    let py=reference_command(&f,r#"
from pathlib import Path
from freehand import session
from freehand.runtime.agent import Agent
import os
d=session.create(Path.cwd(),interactive=True,overrides={"model":"gpt-6.3-astra","api_base":os.environ["BASE"],"progress_updates":False})
agent=Agent(d)
agent.start()
assert agent.submit("from python")[1]=="first answer"
print(d.name)
"#).spawn().unwrap();
    let mut req = f.request("/responses");
    let affinity = header(&req, "session_id").unwrap().to_string();
    let first = body(&mut req);
    let prompt = first["instructions"].clone();
    events(
        req,
        json!({"type":"response.completed","response":measured("first answer")}),
    );
    let id = success(py);
    let id = id.trim();
    let child = f
        .cmd(&["--resume", id, "--allow-bash", "-p", "from rust"])
        .spawn()
        .unwrap();
    let mut req = f.request("/responses");
    let b = body(&mut req);
    assert_eq!(b["instructions"], prompt);
    assert_eq!(header(&req, "session_id"), Some(affinity.as_str()));
    assert_eq!(b["prompt_cache_key"], first["prompt_cache_key"]);
    assert!(b["input"].to_string().contains("first answer"));
    success(
        reference_command(
            &f,
            r#"
from freehand import session
from freehand.runtime.agent import Agent,SessionBusy
a=Agent(session.all_sessions()[0]["path"])
try:
    with a._session_lock(): raise AssertionError("shared lock not held")
except SessionBusy: pass
"#,
        )
        .spawn()
        .unwrap(),
    );
    reply(req, 200, measured("second answer"));
    success(child);
    let py = reference_command(
        &f,
        r#"
from freehand import session
from freehand.runtime.agent import Agent,sha
d=session.all_sessions()[0]["path"]
assert not (d/".state/checkpoint.json").exists()
a=Agent(d)
assert a.start()
assert a.meta["transcript_sha"]==sha((d/"transcript.json").read_bytes())
assert a.meta["model_calls"]==2 and a.meta["input_tokens"]==200
assert a.submit("back to python")[1]=="third answer"
"#,
    )
    .spawn()
    .unwrap();
    let mut req = f.request("/responses");
    let b = body(&mut req);
    assert!(b["input"].to_string().contains("second answer"));
    events(
        req,
        json!({"type":"response.completed","response":measured("third answer")}),
    );
    success(py);
    let child = f
        .cmd(&["-c", "--allow-bash", "-p", "again"])
        .spawn()
        .unwrap();
    let mut req = f.request("/responses");
    assert!(body(&mut req)["input"].to_string().contains("third answer"));
    reply(req, 200, measured("fourth answer"));
    success(child);
    assert!(success(f.cmd(&["trace", id, "--verify"]).spawn().unwrap()).contains("4 of 4"));
    success(
        reference_command(
            &f,
            r#"
from freehand import session
from freehand.runtime import calltrace
d=session.all_sessions()[0]["path"]
reader=calltrace.Reader(calltrace.trace_dir(d))
assert list(reader.requests)==[1,2,3,4]
assert all(reader.check(n) for n in reader.requests)
assert reader.output(2)[0]["content"][0]["text"]=="second answer"
"#,
        )
        .spawn()
        .unwrap(),
    );
    assert_eq!(
        f.read(&format!("sessions/{id}/.state/meta.json"))["input_tokens"],
        400
    );
}

#[test]
#[ignore = "requires the reference checkout and Python 3"]
fn reference_parity_freehand_can_send_a_turn_in_a_rust_created_session() {
    let f = Fixture::new();
    let child = f.task(&["--allow-bash"]);
    let mut req = f.request("/responses");
    let affinity = header(&req, "session_id").unwrap().to_owned();
    let first = body(&mut req);
    reply(req, 200, measured("created by coder"));
    success(child);
    let py = reference_command(
        &f,
        r#"
from freehand import session
from freehand.runtime.agent import Agent
d=session.all_sessions()[0]["path"]
agent=Agent(d)
assert agent.start()
assert agent.submit("continue in freehand")[1]=="returned"
"#,
    )
    .spawn()
    .unwrap();
    let mut req = f.request("/responses");
    let next = body(&mut req);
    assert_eq!(header(&req, "session_id"), Some(affinity.as_str()));
    assert_eq!(next["prompt_cache_key"], first["prompt_cache_key"]);
    assert!(next["input"].to_string().contains("created by coder"));
    events(
        req,
        json!({"type":"response.completed","response":measured("returned")}),
    );
    success(py);
    let child = f
        .cmd(&["-c", "--allow-bash", "-p", "back"])
        .spawn()
        .unwrap();
    let mut req = f.request("/responses");
    let resumed = body(&mut req);
    assert_eq!(header(&req, "session_id"), Some(affinity.as_str()));
    assert_eq!(resumed["prompt_cache_key"], first["prompt_cache_key"]);
    assert!(resumed["input"].to_string().contains("returned"));
    reply(req, 200, measured("ok"));
    success(child);
    assert!(success(f.cmd(&["trace", "--verify"]).spawn().unwrap()).contains("3 of 3"));
}

#[test]
#[ignore = "requires the reference checkout and Python 3"]
fn reference_parity_rust_created_session_and_summary() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        r#"{"compaction":{"enabled":true,"threshold_tokens":1200,"keep_recent_tokens":1}}"#,
    )
    .unwrap();
    let child = f.task(&["--allow-bash"]);
    reply(f.request("/responses"), 200, measured(&"abc".repeat(3200)));
    success(child);
    let d = session(&f);
    let id = d.file_name().unwrap().to_str().unwrap();
    let py = reference_command(
        &f,
        r#"
from freehand import session
from freehand.runtime import compaction
from freehand.runtime.agent import Agent
import json
d=session.all_sessions()[0]["path"]
a=Agent(d)
assert a.start()
a.items.append(a.provider.user([{"type":"input_text","text":"continue"}]))
p=compaction.prepare(a.items,1)
print(json.dumps([compaction.SYSTEM,compaction.prompt(p["history"],a.provider),p["kept"]]))
"#,
    )
    .spawn()
    .unwrap();
    let expected: Value = serde_json::from_str(&success(py)).unwrap();
    let child = f
        .cmd(&["--resume", id, "--allow-bash", "-p", "continue"])
        .spawn()
        .unwrap();
    let mut req = f.request("/responses");
    let b = body(&mut req);
    assert_eq!(b["instructions"], expected[0]);
    assert_eq!(b["input"][0]["content"][0]["text"], expected[1]);
    assert_eq!(b["tools"], json!([]));
    reply(req, 200, measured("summary"));
    let mut req = f.request("/responses");
    let b = body(&mut req);
    assert_eq!(
        &b["input"].as_array().unwrap()[1..],
        expected[2].as_array().unwrap()
    );
    reply(req, 200, measured("answer"));
    success(child);
    let meta = f.read(&format!("sessions/{id}/.state/meta.json"));
    assert_eq!(meta["model_calls"], 3);
    assert_eq!(meta["turn"], 2);
    assert_eq!(meta["input_tokens"], 300);
}
#[test]
fn file_completion_and_drops_keep_literal_paths_and_image_bytes() {
    use base64::Engine;
    let f = Fixture::new();
    let root = f.home.path();
    git(root, &["init", "-q"]);
    fs::write(root.join("config.json"), r#"{"session_titles":"off"}"#).unwrap();
    let bytes = base64::engine::general_purpose::STANDARD
        .decode(PNG)
        .unwrap();
    let mut rows = Vec::new();
    let mut record = |parts: &Value, from: &str, to: &str| {
        let content = parts[0]["text"].as_str().unwrap();
        let completed = content
            .strip_prefix(from)
            .unwrap()
            .strip_suffix(to)
            .unwrap();
        let mut row = vec![
            (parts.as_array().unwrap().len() - 1) as u64,
            (parts[1]["image_url"] == format!("data:image/png;base64,{PNG}")).into(),
        ];
        row.extend(
            completed
                .replace(&format!("{}/", root.display()), "")
                .chars()
                .map(|c| c as u64),
        );
        rows.push(row);
    };
    let cases = [
        ("tabbed", "tabbed\tname.png"),
        ("linebreak", "linebreak\nname.png"),
        ("unicode", "unicode中文.png"),
        ("backslash", "backslash\\name.png"),
        ("quoted", "quoted\"name.png"),
        ("mixed", "mixed'\"name.png"),
    ];
    for (i, (_, name)) in cases.iter().enumerate() {
        fs::write(root.join(name), &bytes).unwrap();
        if i % 2 == 0 {
            git(root, &["add", "--", name]);
        }
    }
    fs::create_dir(root.join("folder name")).unwrap();
    fs::write(root.join("folder name/a@b.png"), &bytes).unwrap();
    let mut t = super::terminal::Terminal::open(&f, &["--api-base", &f.base]);
    t.wait("Ask anything");
    for (i, (prefix, name)) in cases
        .into_iter()
        .chain([("folder\t", "folder name/a@b.png")])
        .enumerate()
    {
        t.send(&format!("look @{prefix}\tplease\r"));
        let mut req = f.request("/responses");
        let request = body(&mut req);
        let parts = &request["input"].as_array().unwrap().last().unwrap()["content"];
        let expected = if name.contains('"') && !name.contains('\'') {
            format!("@'{name}'")
        } else if name.contains(['\t', '\n', '\\', ' ', '"']) {
            format!("@\"{}\"", name.replace('"', "\\\""))
        } else {
            format!("@{name}")
        };
        record(parts, "look ", " please");
        assert_eq!(parts[0]["text"], format!("look {expected} please"));
        assert_eq!(parts.as_array().unwrap().len(), 2);
        assert_eq!(
            parts[1]["image_url"],
            format!("data:image/png;base64,{PNG}")
        );
        let answer = format!("accepted {i}");
        reply(req, 200, text(&answer));
        t.wait(&answer);
        t.wait("shortcuts");
    }
    let path = root.join("mixed'\"name.png");
    let escaped = path
        .to_str()
        .unwrap()
        .replace('\'', "\\'")
        .replace('"', "\\\"");
    t.send(&format!("capture \x1b[200~{escaped} \x1b[201~"));
    t.wait("capture @[Image #1]");
    fs::write(path, "replaced").unwrap();
    t.send("now\r");
    let mut req = f.request("/responses");
    let request = body(&mut req);
    let parts = &request["input"].as_array().unwrap().last().unwrap()["content"];
    assert_eq!(
        parts[1]["image_url"],
        format!("data:image/png;base64,{PNG}")
    );
    record(parts, "capture ", " now");
    observe("fileCompletion.json", &rows);
    reply(req, 200, text("drop accepted"));
    t.wait("drop accepted");
    t.finish();
}

#[test]
fn finder_drops_survive_split_reads_without_selecting_path_suffixes() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        r#"{"session_titles":"off"}"#,
    )
    .unwrap();
    let bytes = base64::Engine::decode(&base64::engine::general_purpose::STANDARD, PNG).unwrap();
    let path = f.home.path().join("Screenshot 界 at 1.23.45.png");
    let escaped = path.to_str().unwrap().replace(' ', "\\ ");
    let quoted = format!("\"{}\"", path.display());
    let short = f.home.path().join("shot.png");
    fs::write(&short, &bytes).unwrap();
    let mut t = super::terminal::Terminal::sized(&f, &["--api-base", &f.base], 26, 180);
    t.wait("Ask anything");
    let mut rows = Vec::new();
    for (i, (left, right, expected)) in [
        (
            String::new(),
            format!("link https://example.invalid{0}", short.display()),
            None,
        ),
        (format!("backup {}", short.display()), ".bak".into(), None),
        (
            "see /".into(),
            format!("{} now", &escaped[1..]),
            Some("see"),
        ),
        (
            format!(
                "look {}\\",
                path.parent().unwrap().join("Screenshot").display()
            ),
            " 界\\ at\\ 1.23.45.png now".into(),
            Some("look"),
        ),
        (
            format!("read {}", quoted.trim_end_matches(".png\"")),
            ".png\" now".into(),
            Some("read"),
        ),
        (format!("check {escaped}"), " now".into(), Some("check")),
        (
            String::new(),
            format!("review {escaped} now"),
            Some("review"),
        ),
    ]
    .into_iter()
    .enumerate()
    {
        fs::write(&path, &bytes).unwrap();
        if !left.is_empty() {
            t.send(&left);
            // Observing the first fragment on screen ensures two separate reads.
            t.wait(&left);
        }
        t.send(&right);
        let want = match expected {
            Some(prefix) => {
                t.wait(&format!("{prefix} @[Image #1] now"));
                fs::write(&path, b"replacement").unwrap();
                format!("{prefix} @\"{}\" now", path.display())
            }
            None => {
                // The URL and .bak cases must remain literal through the end
                // of the second read, before Enter can trigger submission.
                let literal = format!("{left}{right}");
                t.wait(&literal);
                literal
            }
        };
        t.send("\r");
        let mut req = f
            .server
            .recv_timeout(Duration::from_secs(5))
            .unwrap()
            .unwrap_or_else(|| t.missing_drop(i));
        assert_eq!(req.url(), "/responses");
        let data = body(&mut req);
        let parts = data["input"].as_array().unwrap().last().unwrap()["content"]
            .as_array()
            .unwrap();
        let prompt = parts[0]["text"].as_str().unwrap();
        let retained = parts
            .get(1)
            .is_some_and(|p| p["image_url"] == format!("data:image/png;base64,{PNG}"));
        rows.push(vec![
            i as u64,
            prompt.matches('@').count() as u64,
            (parts.len() - 1) as u64,
            retained.into(),
        ]);
        assert_eq!(prompt, want, "case {i}");
        assert_eq!(parts.len(), 1 + usize::from(expected.is_some()));
        assert_eq!(retained, expected.is_some());
        let answer = format!("checked case {i}");
        reply(req, 200, text(&answer));
        t.wait(&answer);
        t.wait("shortcuts");
    }
    t.finish();
    observe("finder.json", &rows);
}

#[test]
fn full_screen_terminal_edits_multiline_streams_and_restores_state() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        r#"{"session_titles":"off"}"#,
    )
    .unwrap();
    let mut t = super::terminal::Terminal::sized(&f, &["--api-base", &f.base], 24, 100);
    t.wait("gpt-6.3-astra");
    t.send("/eff");
    t.wait("/effort");
    t.send("\t low\r");
    // Ratatui redraws just the changed cells. The next request checks the applied effort.
    t.wait("low");
    t.send("hiX\u{7f}\u{1b}[200~\n世界\u{1b}[201~\r");
    let mut req = f.request("/responses");
    let b = body(&mut req);
    assert_eq!(b["input"][0]["content"][0]["text"], "hi\n世界");
    assert_eq!(b["reasoning"]["effort"], "low");
    t.wait("esc to interrupt");
    reply(req, 200, measured("reply received"));
    t.wait("reply received");
    t.send("\x1b[A\r");
    let mut req = f.request("/responses");
    assert_eq!(body(&mut req)["input"][2]["content"][0]["text"], "hi\n世界");
    t.send("\x03");
    t.wait("Interrupted");
    let path = f.home.path().join("Screenshot 2026-12-13 at 13.25.12.png");
    fs::write(
        &path,
        base64::Engine::decode(&base64::engine::general_purpose::STANDARD, PNG).unwrap(),
    )
    .unwrap();
    let escaped = path.to_str().unwrap().replace(' ', "\\ ");
    t.send(&format!("explain \x1b[200~{escaped} \x1b[201~"));
    t.wait("@[Image #1]");
    // A screenshot application can overwrite the file while the user is typing.
    fs::write(&path, b"replacement").unwrap();
    t.send("this part of ui\r");
    let mut req = f.request("/responses");
    let b = body(&mut req);
    let parts = &b["input"].as_array().unwrap().last().unwrap()["content"];
    assert_eq!(
        parts[0]["text"],
        format!("explain @\"{}\" this part of ui", path.display())
    );
    assert_eq!(parts[1]["type"], "input_image");
    assert_eq!(
        parts[1]["image_url"],
        format!("data:image/png;base64,{PNG}")
    );
    reply(req, 200, measured("got the screenshot"));
    t.wait("got the screenshot");
    t.wait("shortcuts");
    fs::write(
        &path,
        base64::Engine::decode(&base64::engine::general_purpose::STANDARD, PNG).unwrap(),
    )
    .unwrap();
    // Some terminals omit bracketed paste markers for a Finder drop.
    t.send(&format!("{escaped} \r"));
    let mut req = f.request("/responses");
    let b = body(&mut req);
    let parts = &b["input"].as_array().unwrap().last().unwrap()["content"];
    assert_eq!(
        parts[0]["text"].as_str().unwrap().trim_end(),
        format!("@\"{}\"", path.display())
    );
    assert_eq!(
        parts[1]["image_url"],
        format!("data:image/png;base64,{PNG}")
    );
    reply(req, 200, measured("received again"));
    t.wait("received again");
    t.wait("shortcuts");
    t.send(&format!(
        "\x1b[200~explain {escaped} this part of ui for context\x1b[201~\r"
    ));
    let mut req = f.request("/responses");
    let b = body(&mut req);
    let parts = &b["input"].as_array().unwrap().last().unwrap()["content"];
    assert_eq!(
        parts[1]["image_url"],
        format!("data:image/png;base64,{PNG}")
    );
    reply(req, 200, measured("sentence attached"));
    t.wait("sentence attached");
    t.send(" /quit\r");
    let mut req = f.request("/responses");
    let b = body(&mut req);
    assert_eq!(
        b["input"].as_array().unwrap().last().unwrap()["content"][0]["text"],
        " /quit"
    );
    reply(req, 200, measured("literal sent"));
    t.wait("literal sent");
    // A streamed reply is visible before the turn releases the model picker.
    t.wait("shortcuts");
    // A model available only from the current provider replaces the bundled suggestions.
    t.send("\x1bp");
    let req = f.request("/models");
    reply(req, 200, json!({"data":[{"id":"local-picker-test"}]}));
    t.wait("local-picker-test");
    t.send("\r");
    t.send("test busy\r");
    let mut held = f.request("/responses");
    assert_eq!(body(&mut held)["model"], "local-picker-test");
    t.wait("esc to interrupt");
    t.send("withdraw this\x1bp");
    t.wait("Alt-P switches");
    t.send("\r");
    t.wait("take back");
    t.send("\x1b[A");
    t.wait_for("withdraw this", "take back");
    t.send("\x03");
    // An old "Interrupted" receipt can be redrawn as queued rows disappear.
    // Wait for the idle footer before submitting the edited draft.
    t.wait("shortcuts");
    t.send(" and resend\r");
    let mut req = f.request("/responses");
    let input = body(&mut req)["input"].clone();
    assert_eq!(
        input.as_array().unwrap().last().unwrap()["content"][0]["text"],
        "withdraw this and resend"
    );
    assert_eq!(input.to_string().matches("withdraw this").count(), 1);
    reply(req, 200, measured("queue verified"));
    t.wait("queue verified");
    t.finish();
}
#[test]
#[ignore = "requires the reference checkout and Python 3"]
fn reference_parity_shared_snapshots_and_replay() {
    let f = Fixture::new();
    let root = repo(&f);
    let child = f
        .cmd(&["--allow-bash", "--api-base", &f.base, "-p", "edit"])
        .current_dir(&root)
        .spawn()
        .unwrap();
    reply(
        f.request("/responses"),
        200,
        bash("echo edited > file; echo proof"),
    );
    reply(f.request("/responses"), 200, text("done"));
    success(child);
    let py = reference_command(
        &f,
        r#"
import json
from pathlib import Path
from freehand import session,snapshots,export
s=session.all_sessions()[0]
d=s["path"]
snap=snapshots.Snapshots(d,Path(s["cwd"]))
entry=snap.entries()[0]
assert entry["commit"]==json.loads((d/"messages.json").read_text())[0]["commit"]
assert "edited" in str(snap.diff(entry["commit"],entry["end"]))
timeline=export.timeline(d)
bash=next(e for e in timeline if e["kind"]=="bash")
assert bash["result"]["exit_code"]==0
assert "proof" in Path(bash["result"]["output"]).read_text()
assert s["meta"]["bash_calls"]==1
before=snap.checkpoint("python edit")
(Path(s["cwd"])/"file").write_text("edited from python\n")
snap.finish(before,snap.diff(before,max_chars=0)["to"])
"#,
    )
    .spawn()
    .unwrap();
    success(py);
    let mut child = f
        .cmd(&["-c"])
        .current_dir(&root)
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    writeln!(child.stdin.take().unwrap(), "/diff\n/undo --yes\n/quit").unwrap();
    let out = success(child);
    assert!(out.contains("+edited from python"), "{out}");
    assert_eq!(fs::read_to_string(root.join("file")).unwrap(), "edited\n");
}

#[test]
fn summary_rejects_tools_and_preserves_a_concurrent_edit() {
    let mut rows = Vec::new();
    for scenario in ["edit", "tool", "cutoff", "large"] {
        let f = Fixture::new();
        fs::write(
            f.home.path().join("config.json"),
            r#"{"compaction":{"keep_recent_tokens":1,"enabled":true,"threshold_tokens":1300}}"#,
        )
        .unwrap();
        let child = f.task(&["--allow-bash"]);
        reply(f.request("/responses"), 200, measured(&"ab".repeat(5000)));
        success(child);
        let child = f
            .cmd(&["-c", "--allow-bash", "-p", "next"])
            .spawn()
            .unwrap();
        let mut req = f.request("/responses");
        let b = body(&mut req);
        assert_eq!(b["tools"], json!([]));
        let path = session(&f).join("transcript.json");
        if scenario == "edit" {
            fs::write(&path,r#"{"items":[{"role":"user","content":[{"type":"input_text","text":"editor wins"}]}]}"#).unwrap();
            reply(req, 200, measured("discard this"));
        } else if scenario == "large" {
            reply(req, 200, measured(&"oversized".repeat(3000)));
        } else if scenario == "cutoff" {
            let mut partial = measured("incomplete summary");
            partial["status"] = json!("incomplete");
            partial["incomplete_details"] = json!({"reason":"max_output_tokens"});
            reply(req, 200, partial);
        } else {
            reply(req, 200, bash("touch forbidden"));
        }
        let mut req = f.request("/responses");
        let b = body(&mut req);
        let input = b["input"].to_string();
        assert!(!input.contains("incomplete summary"));
        if scenario == "edit" {
            assert!(input.contains("editor wins") && !input.contains("discard this"));
        } else {
            assert!(input.contains("next") && input.contains(&"ab".repeat(1000)));
        }
        reply(req, 200, measured("safe"));
        success(child);
        assert!(!f.home.path().join("forbidden").exists());
        rows.push(compacted_history(
            &f,
            &b["input"],
            &[
                "editor wins",
                &"ab".repeat(500),
                "next",
                "discard this",
                "touch forbidden",
                "incomplete summary",
                "oversized",
            ],
        ));
    }
    observe("discarded.json", &rows);
}
#[test]
fn terminal_image_attachment_and_rewind_preserve_usage() {
    use base64::Engine;
    let f = Fixture::new();
    fs::write(
        f.home.path().join("example image.png"),
        base64::engine::general_purpose::STANDARD
            .decode(PNG)
            .unwrap(),
    )
    .unwrap();
    let mut child = f
        .cmd(&["--api-base", &f.base, "--plain"])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = child.stdin.take().unwrap();
    writeln!(input, "look @\"example image.png\"").unwrap();
    let mut req = f.request("/responses");
    let data = body(&mut req);
    assert_eq!(
        data["input"][0]["content"][1]["image_url"],
        format!("data:image/png;base64,{PNG}")
    );
    reply(req, 200, measured("first"));
    writeln!(input, "another").unwrap();
    reply(f.request("/responses"), 200, measured("second"));
    writeln!(input, "/rewind 2\ninstead\n/quit").unwrap();
    let mut req = f.request("/responses");
    let data = body(&mut req);
    assert_eq!(data["input"][2]["content"][0]["text"], "instead");
    assert_eq!(data["input"].as_array().unwrap().len(), 3);
    reply(req, 200, measured("third"));
    success(child);
    let path = session(&f);
    assert!(path.join("images/0001.png").exists());
    let meta: Value =
        serde_json::from_slice(&fs::read(path.join(".state/meta.json")).unwrap()).unwrap();
    assert_eq!(meta["model_calls"], 3);
}

#[test]
fn legacy_rust_checkpoint_migrates_and_unpaired_calls_are_repaired() {
    use sha2::{Digest, Sha256};
    let f = Fixture::new();
    let id = uuid::Uuid::new_v4().to_string();
    let dir = f.home.path().join("sessions").join(&id);
    fs::create_dir_all(dir.join(".state")).unwrap();
    let cwd = f.home.path().canonicalize().unwrap();
    fs::write(dir.join("session.json"),json!({"id":id,"title":"old","cwd":cwd,"project":cwd,"created":1200,"updated":1300,
       "route":{"provider":"openai-responses","model":"gpt-6.3-astra","base":f.base,"mode":"auto","key":null,"effort":"high"},"agent":true}).to_string()).unwrap();
    let transcript = json!({"items":[{"type":"message","role":"user","content":[{"type":"input_text","text":"before"}]},bash("touch must-not-run")["output"][0]]});
    let hash: [u8; 32] = Sha256::digest(transcript.to_string()).into();
    fs::write(dir.join("transcript.json"), transcript.to_string()).unwrap();
    fs::write(dir.join(".state/checkpoint.json"),json!({"generation":3,"previous_hash":hash,"hash":hash,"items":transcript["items"],"rollback":null,"meta":{"turn":1,"model_calls":1,"input_tokens":11,"cost_usd":0.02}}).to_string()).unwrap();
    let child = f
        .cmd(&["--resume", &id, "--allow-bash", "-p", "continue"])
        .spawn()
        .unwrap();
    let mut req = f.request("/responses");
    let data = body(&mut req);
    assert_eq!(data["input"][2]["type"], "function_call_output");
    assert!(
        data["input"][2]["output"]
            .as_str()
            .unwrap()
            .contains("Interrupted")
    );
    reply(req, 200, measured("ok"));
    success(child);
    let checkpoint = dir.join(".state/checkpoint.json").exists();
    let ran = cwd.join("must-not-run").exists();
    let meta = f.read(&format!("sessions/{id}/.state/meta.json"));
    assert!(!checkpoint && !ran);
    assert_eq!(meta["input_tokens"], 111);
    let wire = data["input"].to_string();
    observe(
        "legacyRepair.json",
        &[vec![
            wire.matches("Interrupted").count() as u64,
            wire.matches("tool call(s) had no result").count() as u64,
            checkpoint.into(),
            ran.into(),
            meta["model_calls"].as_u64().unwrap(),
            meta["input_tokens"].as_u64().unwrap(),
        ]],
    );
}

#[test]
fn double_bang_keeps_the_command_and_result_out_of_the_model_request() {
    let f = Fixture::new();
    let mut child = f
        .cmd(&["--api-base", &f.base, "--allow-bash"])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    writeln!(
        child.stdin.take().unwrap(),
        "!!echo private-marker\n!echo shared-marker\ncheck\n/quit"
    )
    .unwrap();
    let mut req = f.request("/responses");
    let payload = body(&mut req).to_string();
    assert!(payload.contains("shared-marker"));
    assert!(!payload.contains("private-marker"));
    reply(req, 200, text("done"));
    success(child);
    let transcript = fs::read_to_string(session(&f).join("transcript.json")).unwrap();
    assert!(transcript.contains("shared-marker"));
    assert!(!transcript.contains("private-marker"));
}

#[test]
fn refusing_websocket_falls_back_once_for_the_connection() {
    use wait_timeout::ChildExt;
    let f = Fixture::new();
    let proxy = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        r#"{"mid_turn_steering":true}"#,
    )
    .unwrap();
    let pty = nix::pty::openpty(None, None).unwrap();
    let mut keys = fs::File::from(pty.master);
    let mut child = f
        .cmd(&["--api-base", &f.base])
        .env("HTTP_PROXY", &proxy.base)
        .stdin(Stdio::from(pty.slave))
        .spawn()
        .unwrap();
    writeln!(keys, "first").unwrap();
    let handshake = f.request("/responses");
    assert_eq!(handshake.method().as_str(), "GET");
    let mut methods = vec![u64::from(handshake.method().as_str() == "POST")];
    handshake.respond(Response::empty(404)).unwrap();
    let first = f.request("/responses");
    assert_eq!(first.method().as_str(), "POST");
    methods.push(u64::from(first.method().as_str() == "POST"));
    reply(first, 200, text("first"));
    writeln!(keys, "second").unwrap();
    let second = f.request("/responses");
    assert_eq!(second.method().as_str(), "POST");
    methods.push(u64::from(second.method().as_str() == "POST"));
    reply(second, 200, text("ok"));
    assert!(proxy.server.try_recv().unwrap().is_none());
    super::design::observe("fallback.json", &[methods]);
    writeln!(keys, "/quit").unwrap();
    assert!(
        child
            .wait_timeout(Duration::from_secs(5))
            .unwrap()
            .unwrap()
            .success()
    );
}

#[test]
fn literal_commands_and_image_paths_reach_the_model_in_interactive_mode() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        json!({"api_base":f.base,"service_tier":"priority"}).to_string(),
    )
    .unwrap();
    let bytes = base64::Engine::decode(&base64::engine::general_purpose::STANDARD, PNG).unwrap();
    for name in ["shot.png", "Screen shot.png"] {
        fs::write(f.home.path().join(name), &bytes).unwrap();
    }
    let mut child = f
        .cmd(&["--allow-bash", "hello", "there"])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let mut rows = Vec::new();
    for (i, line) in [
        "hello there",
        " !touch should-not-exist",
        " /quit",
        "/usr/local/bin is missing",
        "explain shot.png",
        "explain Screen\\ shot.png here",
        "compare 'Screen shot.png' and @shot.png",
        "explain @'Screen shot.png'",
        r"explain @Screen\ shot.png",
        r#"compare @Screen\ shot.png and @"Screen shot.png""#,
        "ignore shot.png.bak",
        "ignore @shot.png.bak",
        "ignore shot.png?width=200",
        "ignore @shot.png/child",
        "ignore Screen\\ shot.png.example",
        "explain shot.png.",
        "explain @shot.png?!",
        "explain shot.png, please",
        "ignore shot.png:8080",
        "ignore @shot.png#fragment",
        "ignore shot.png-other",
        "explain shot.png)",
        "ignore shot.png\u{202f}backup",
        "ignore @shot.png\u{a0}backup",
        "ignore @shot.png?width=200",
        "explain @shot.png",
    ]
    .iter()
    .enumerate()
    {
        if i > 0 {
            writeln!(stdin, "{line}").unwrap();
        }
        let mut req = f.request("/responses");
        let b = body(&mut req);
        assert_eq!(b["service_tier"], "priority");
        let parts = b["input"].as_array().unwrap().last().unwrap()["content"]
            .as_array()
            .unwrap();
        assert!(parts[0]["text"].as_str().unwrap().ends_with(line));
        rows.push(vec![i as u64, (parts.len() - 1) as u64]);
        assert_eq!(
            parts.len(),
            match i {
                6 => 3,
                4 | 5 | 7..=9 | 15..=17 | 21 | 25 => 2,
                _ => 1,
            }
        );
        reply(req, 200, measured("fine"));
    }
    writeln!(stdin, "/quit").unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("coder --resume "));
    assert!(!f.home.path().join("should-not-exist").exists());
    observe("imageMentions.json", &rows);
}

#[test]
fn call_trace_verifies_resumed_requests_and_detects_changes() {
    let f = Fixture::new();
    let first = f.task(&[]);
    let mut req = f.request("/responses");
    let original = body(&mut req);
    reply(req, 200, measured("one"));
    success(first);
    let path = session(&f);
    let id = path.file_name().unwrap().to_str().unwrap();
    let mut second = f
        .cmd(&["--plain", "--resume"])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    writeln!(second.stdin.take().unwrap(), "{id}\nnext\n/quit").unwrap();
    reply(f.request("/responses"), 200, measured("two"));
    success(second);
    let trace = success(f.cmd(&["trace", "--verify"]).spawn().unwrap());
    assert!(trace.contains("2 of 2"));
    let got = success(f.cmd(&["trace", id, "--request", "1"]).spawn().unwrap());
    assert_eq!(serde_json::from_str::<Value>(&got).unwrap(), original);
    let dir = f.home.path().join("trace").join(id);
    let log = fs::read_to_string(dir.join("requests.jsonl")).unwrap();
    let record: Value = serde_json::from_str(log.lines().next().unwrap()).unwrap();
    let blobs = fs::read_to_string(dir.join("blobs.jsonl")).unwrap();
    assert!(blobs.contains(record["frame"].as_str().unwrap()));
    fs::write(dir.join("blobs.jsonl"), blobs.replace("test", "modified")).unwrap();
    assert!(!f.cmd(&["trace", "--verify"]).status().unwrap().success());
}

#[test]
fn catalog_sync_controls_efforts_and_stats_group_by_requested_model() {
    let f = Fixture::new();
    let child = f
        .cmd(&[
            "models",
            "--sync",
            "--catalog-url",
            &format!("{}/catalog", f.base),
        ])
        .spawn()
        .unwrap();
    let req = f.request("/catalog");
    assert!(header(&req, "authorization").is_none());
    reply(
        req,
        200,
        json!({"service":{"api":f.base,"models":{"org/demo":{"limit":{"context":8192,"output":1024},"cost":{"input":2,"output":5},"reasoning_options":[{"type":"effort","values":["medium","max"]}]}}}}),
    );
    success(child);
    let cache = f.read("models.json");
    assert_eq!(cache["models"]["demo"]["context_window"], 8192);
    assert_eq!(cache["models"]["demo"]["pricing"]["input"], 0.000002);
    let mut child = f
        .cmd(&["--api-base", &f.base, "--model", "start"])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    writeln!(
        child.stdin.take().unwrap(),
        "first\n/model org/demo\n/effort low\nsecond\n/quit"
    )
    .unwrap();
    reply(f.request("/responses"), 200, measured("one"));
    let mut req = f.request("/responses");
    let data = body(&mut req);
    assert_eq!(data["reasoning"]["effort"], "medium");
    reply(req, 200, measured("two"));
    success(child);
    let result = success(f.cmd(&["stats", "--by-model"]).spawn().unwrap());
    for model in ["org/demo", "start"] {
        assert!(
            result.contains(&format!("{model} · 7 days · 1 call")),
            "{result}"
        );
    }
}

#[test]
fn doctor_is_offline_and_gc_preserves_live_and_trashed_traces() {
    let f = Fixture::new();
    let home = f.home.path();
    fs::write(
        home.join("config.json"),
        json!({"api_base":f.base,"auth":"none"}).to_string(),
    )
    .unwrap();
    let output = success(
        f.cmd(&["doctor"])
            .env("HTTPS_PROXY", "http://secret@proxy.example")
            .spawn()
            .unwrap(),
    );
    assert!(!output.contains("secret"));
    assert!(f.server.try_recv().unwrap().is_none());
    for name in [
        "trash/kept",
        "trace/kept",
        "trace/live",
        "trace/orphan",
        "sessions/live/log/outputs",
        "safe",
    ] {
        fs::create_dir_all(home.join(name)).unwrap();
        fs::write(home.join(name).join("file"), b"data").unwrap();
    }
    std::os::unix::fs::symlink(home.join("safe"), home.join("trace/link")).unwrap();
    let mut rows = Vec::new();
    for (stage, args) in [&["gc", "--dry-run"][..], &["gc"], &["gc", "--days", "0"]]
        .into_iter()
        .enumerate()
    {
        let report = success(f.cmd(args).spawn().unwrap());
        for (i, id) in ["live", "kept", "orphan"].iter().enumerate() {
            let path = format!("trace/{id}");
            let present = home.join(&path).join("file").is_file();
            let listed = report.contains(&path);
            assert_eq!(
                present,
                match *id {
                    "live" => true,
                    "kept" => stage < 2,
                    _ => stage == 0,
                },
                "{path} at stage {stage}"
            );
            rows.push(vec![stage as u64, i as u64, listed as u64, present as u64]);
        }
        assert!(home.join("safe/file").is_file());
        assert!(home.join("trace/link").is_symlink());
        assert_eq!(home.join("sessions/live/log/outputs").exists(), stage < 2);
        assert_eq!(home.join("trash/kept").exists(), stage < 2);
    }
    observe("gcTraces.json", &rows);
}

#[test]
fn check_runs_only_the_known_probe_in_a_temporary_directory() {
    let f = Fixture::new();
    let start = || f.cmd(&["check", "--api-base", &f.base]).spawn().unwrap();
    for (command, ok) in [
        ("echo freehand-check && cat check_token.txt", true),
        ("touch must-not-exist", false),
    ] {
        let child = start();
        reply(f.request("/models"), 200, json!({"data":[{"id":"demo"}]}));
        events(
            f.request("/responses"),
            json!({"type":"response.completed","response":bash(command)}),
        );
        let mut req = f.request("/responses");
        assert_eq!(
            body(&mut req).to_string().contains("freehand-check\\nok"),
            ok
        );
        reply(req, 200, measured("done"));
        let out = child.wait_with_output().unwrap();
        assert_eq!(
            out.status.success(),
            ok,
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    for name in ["must-not-exist", "trace", "sessions", "check_token.txt"] {
        assert!(!f.home.path().join(name).exists());
    }
}

#[test]
fn update_rebuilds_the_recorded_checkout_with_cargo() {
    use std::os::unix::fs::PermissionsExt;
    let f = Fixture::new();
    let root = f.home.path().canonicalize().unwrap();
    let bin = root.join("bin");
    let source = root.join("source with spaces");
    fs::create_dir(&source).unwrap();
    fs::create_dir(&bin).unwrap();
    fs::write(source.join("Cargo.toml"), "").unwrap();
    let coder = bin.join("coder");
    fs::copy(env!("CARGO_BIN_EXE_coder"), &coder).unwrap();
    let key = format!(
        "coder {} (path+{})",
        env!("CARGO_PKG_VERSION"),
        reqwest::Url::from_file_path(&source).unwrap()
    );
    fs::write(
        root.join(".crates2.json"),
        json!({"installs":{(key):{}}}).to_string(),
    )
    .unwrap();
    let cargo = bin.join("cargo");
    fs::write(&cargo, "#!/bin/sh\nprintf '%s\\n' \"$@\"\n").unwrap();
    fs::set_permissions(&cargo, fs::Permissions::from_mode(0o700)).unwrap();
    let result = success(
        Command::new(coder)
            .arg("update")
            .env_clear()
            .env("PATH", bin)
            .env("CODER_HOME", &root)
            .stdout(Stdio::piped())
            .spawn()
            .unwrap(),
    );
    assert!(result.contains(&format!(
        "install\n--locked\n--path\n{}\n--root\n{}",
        source.display(),
        root.display()
    )));
}

#[test]
fn reasoning_levels_follow_the_target_service() {
    let f = Fixture::new();
    let bad = f
        .cmd(&[
            "--provider",
            "openai-chat",
            "--api-base",
            "https://api.mistral.ai/v1",
            "--model",
            "mistral-medium-3.5",
            "--effort",
            "medium",
            "--plain",
        ])
        .output()
        .unwrap();
    assert_eq!(bad.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&bad.stderr).contains("none, high"));
    let child = f.task(&[
        "--provider",
        "openai-chat",
        "--model",
        "deepseek-v4",
        "--effort",
        "max",
    ]);
    let mut req = f.request("/chat/completions");
    let b = body(&mut req);
    assert_eq!(b["thinking"]["type"], "enabled");
    assert_eq!(b["reasoning_effort"], "max");
    reply(
        req,
        200,
        json!({"choices":[{"finish_reason":"stop","message":{"role":"assistant","content":"ok"}}]}),
    );
    success(child);
}

#[test]
fn lifecycle_hooks_block_tools_and_filter_only_the_child_environment() {
    let f = Fixture::new();
    let home = f.home.path();
    fs::write(home.join("config.json"),json!({
        "hooks":{
            "on_session_start":"cat >> events",
            "pre_bash":"if grep -q forbidden; then echo rejected; exit 2; fi",
            "post_bash":"cat >> events",
            "post_turn":"cat >> events"
        },
        "shell_environment_policy":{"inherit":"all","ignore_default_excludes":false,"exclude":["sample_*"],"set":{"FIXED":"set"}}
    }).to_string()).unwrap();
    let child = f
        .cmd(&["--api-base", &f.base, "--allow-bash", "-p", "probe"])
        .env("SAMPLE_VAR", "forbidden-value")
        .env("PARITY_TOKEN", "secret")
        .env("UNRELATED", "kept")
        .spawn()
        .unwrap();
    let mut req = f.request("/responses");
    let data = body(&mut req);
    assert_eq!(
        data["tools"][0]["parameters"]["required"],
        json!(["command", "description"])
    );
    reply(req, 200, bash("touch forbidden"));
    let mut req = f.request("/responses");
    assert!(
        body(&mut req)
            .to_string()
            .contains("blocked by hook: rejected")
    );
    assert!(!home.join("forbidden").exists());
    let mut tool = bash("unused");
    tool["output"][0]["call_id"] = json!("other");
    tool["output"][0]["arguments"]=json!(json!({"command":r#"echo "$SAMPLE_VAR:$PARITY_TOKEN:$FIXED:$UNRELATED""#,"description":"Check inherited environment"}).to_string());
    reply(req, 200, tool);
    let mut req = f.request("/responses");
    let request = body(&mut req).to_string();
    assert!(request.contains("::set:kept"), "{request}");
    reply(req, 200, measured("done"));
    success(child);
    let log = fs::read_to_string(home.join("events")).unwrap();
    let rows = log
        .lines()
        .map(|s| serde_json::from_str::<Value>(s).unwrap())
        .collect::<Vec<_>>();
    assert_eq!(
        rows.iter()
            .map(|e| e["event"].as_str().unwrap())
            .collect::<Vec<_>>(),
        ["on_session_start", "post_bash", "post_turn"]
    );
    assert_eq!(rows[1]["exit_code"], 0);
    assert_eq!(rows[2]["status"], "done");
}

#[test]
fn plan_requests_omit_the_unsupported_output_cap() {
    let f = Fixture::new();
    f.seed(4102444800);
    fs::write(
        f.home.path().join("config.json"),
        json!({"api_base":f.base, "max_output_tokens":321}).to_string(),
    )
    .unwrap();
    let child = f
        .cmd(&["--auth", "chatgpt", "-p", "hello"])
        .spawn()
        .unwrap();
    let mut req = f.request("/responses");
    assert_eq!(header(&req, "Authorization"), Some("Bearer old"));
    assert!(body(&mut req).get("max_output_tokens").is_none());
    reply(req, 200, measured("done"));
    success(child);
}

#[test]
fn model_switch_resets_overrides_and_recovers_encrypted_reasoning_once() {
    let f = Fixture::new();
    fs::write(f.home.path().join("config.json"),json!({"api_base":f.base,"model":"a","service_tier":"default","max_output_tokens":1234,
        "model_options":{"a":{"service_tier":"priority","max_output_tokens":321,"reasoning_effort":"medium"}}}).to_string()).unwrap();
    let first = f.cmd(&["-p", "first"]).spawn().unwrap();
    let mut req = f.request("/responses");
    let b = body(&mut req);
    assert_eq!(b["service_tier"], "priority");
    assert_eq!(b["max_output_tokens"], 321);
    assert_eq!(b["reasoning"]["effort"], "medium");
    let mut data = measured("one");
    data["output"]
        .as_array_mut()
        .unwrap()
        .insert(0, json!({"type":"reasoning","encrypted_content":"old"}));
    reply(req, 200, data);
    success(first);
    let next = f
        .cmd(&["-c", "--model", "b", "--max-turns", "1", "-p", "second"])
        .spawn()
        .unwrap();
    let mut req = f.request("/responses");
    let b = body(&mut req);
    assert_eq!(b["service_tier"], "default");
    assert_eq!(b["max_output_tokens"], 1234);
    assert!(b["input"].to_string().contains("encrypted_content"));
    reply(
        req,
        400,
        json!({"error":{"code":"invalid_encrypted_content","param":"input"}}),
    );
    let mut req = f.request("/responses");
    let input = body(&mut req)["input"].to_string();
    assert!(
        input.contains("first")
            && input.contains("second")
            && input.contains("one")
            && !input.contains("encrypted_content")
    );
    reply(req, 200, measured("two"));
    success(next);
    assert!(
        !fs::read_to_string(session(&f).join("transcript.json"))
            .unwrap()
            .contains("encrypted_content")
    );
}

#[test]
fn chat_completion_extra_fields_and_session_cli_options() {
    let f = Fixture::new();
    fs::write(f.home.path().join("config.json"),json!({"api_base":f.base,"provider":"openai-chat","model":"sample","request_extra":{"temperature":0.35,"tools":[{}]}}).to_string()).unwrap();
    for args in [
        vec!["-p", "first"],
        vec!["-c", "--fork-session", "-p", "second"],
    ] {
        let child = f.cmd(&args).spawn().unwrap();
        let mut req = f.request("/chat/completions");
        let b = body(&mut req);
        assert_eq!(b["temperature"], 0.35);
        // Match the explicit empty list even when request_extra tries to add a tool.
        assert_eq!(b["tools"], json!([]));
        reply(
            req,
            200,
            json!({"choices":[{"finish_reason":"stop","message":{"role":"assistant","content":"OK"}}]}),
        );
        success(child);
    }
    let list = success(f.cmd(&["sessions", "--limit", "1"]).spawn().unwrap());
    assert_eq!(list.lines().count(), 1);
    let id = list.split_whitespace().next().unwrap();
    assert!(
        success(
            f.cmd(&["sessions", "export", id, "--html"])
                .spawn()
                .unwrap()
        )
        .starts_with("<!doctype html>")
    );
    assert_eq!(
        success(
            f.cmd(&["sessions", "list", "--limit", "2"])
                .spawn()
                .unwrap()
        )
        .lines()
        .count(),
        2
    );
}

#[test]
fn screenshot_meridiem_spacing_uses_literal_path_first_and_deduplicates() {
    let f = Fixture::new();
    let actual = "Screenshot 2026-11-03 at 11.27.50\u{202f}AM.png";
    let typed = actual.replace('\u{202f}', " ");
    fs::write(
        f.home.path().join(actual),
        base64::Engine::decode(&base64::engine::general_purpose::STANDARD, PNG).unwrap(),
    )
    .unwrap();
    let mut p = f
        .cmd(&["--api-base", &f.base])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = p.stdin.take().unwrap();
    for line in [
        format!("look {}", typed.replace(' ', "\\ ")),
        format!("@\"{typed}\" '{actual}'"),
    ] {
        writeln!(input, "{line}").unwrap();
        let mut req = f.request("/responses");
        let b = body(&mut req);
        let parts = &b["input"].as_array().unwrap().last().unwrap()["content"];
        assert_eq!(parts.as_array().unwrap().len(), 2);
        assert_eq!(parts[1]["type"], "input_image");
        reply(req, 200, measured("seen"));
    }
    writeln!(input, "/quit").unwrap();
    success(p);
}

#[test]
fn slash_command_hints_preserve_the_deployment_and_hide_private_expansions() {
    let f = Fixture::new();
    let root = f.home.path();
    fs::create_dir(root.join("commands")).unwrap();
    fs::write(
        root.join("commands/audit.md"),
        "PRIVATE template $ARGUMENTS",
    )
    .unwrap();
    fs::write(
        root.join("config.json"),
        json!({
            "api_base":f.base,"model":"team-demo","accounts":{"team-":"work"},
            "prompt_cache_key":false,"stream":false,"next_question":true,"mid_turn_steering":false
        })
        .to_string(),
    )
    .unwrap();
    let mut term = super::terminal::Terminal::open(&f, &[]);
    term.wait("Ask anything");
    term.send("/audit exports --token PRIVATE-KEY\r");
    let mut req = f.request("/responses");
    let main = body(&mut req);
    assert_eq!(main["model"], "team/demo@work");
    assert!(
        main["input"]
            .to_string()
            .contains("PRIVATE template exports --token PRIVATE-KEY")
    );
    let info = session(&f).join("session.json");
    let saved = || serde_json::from_slice::<Value>(&fs::read(&info).unwrap()).unwrap();
    let fallback = saved()["title"].as_str().unwrap().to_owned();
    assert!(
        fallback.starts_with("/audit exports") && !fallback.contains("PRIVATE"),
        "{fallback}"
    );
    reply(req, 200, measured("Checked exports"));
    let mut titles = 0;
    for _ in 0..2 {
        let mut request = f.request("/responses");
        let hint = body(&mut request);
        assert_eq!(hint["tools"], json!([]));
        assert_eq!(hint["model"], main["model"]);
        assert_eq!(hint["stream"], false);
        assert!(hint.get("prompt_cache_key").is_none() && header(&request, "session_id").is_none());
        let packed = hint["input"][0]["content"][0]["text"].as_str().unwrap();
        assert!(packed.contains("/audit exports") && packed.contains("Checked exports"));
        assert!(!packed.contains("PRIVATE"), "{packed}");
        if hint["instructions"].as_str().unwrap().starts_with("Name") {
            titles += 1;
            reply(request, 200, text("Export audit"));
        } else {
            reply(request, 200, text("Check imports next?"));
        }
    }
    assert_eq!(titles, 1);
    term.wait("Check imports next?");
    let start = Instant::now();
    while saved()["title"] != "Export audit" {
        assert!(start.elapsed() < Duration::from_secs(4));
        std::thread::sleep(Duration::from_millis(20));
    }
    term.finish();
    let printed = f
        .cmd(&["-p", "/audit reports --password=PRIVATE-ARGUMENT"])
        .spawn()
        .unwrap();
    let mut req = f.request("/responses");
    assert!(
        body(&mut req)["input"]
            .to_string()
            .contains("PRIVATE template reports")
    );
    reply(req, 200, measured("Checked reports"));
    success(printed);
    let rows = success(f.cmd(&["sessions", "list", "--all"]).spawn().unwrap());
    assert!(
        rows.contains("/audit reports") && !rows.contains("PRIVATE"),
        "{rows}"
    );
    assert!(f.server.try_recv().unwrap().is_none());
}

#[test]
fn suggestions_bound_history_and_reject_tool_calls() {
    let f = Fixture::new();
    let root = f.home.path();
    fs::write(
        root.join("config.json"),
        json!({
            "api_base":f.base,"next_question":true,"session_titles":"off","mid_turn_steering":false,
            "projects":{(root.canonicalize().unwrap().to_str().unwrap()):"trusted"}
        })
        .to_string(),
    )
    .unwrap();
    let mut term = super::terminal::Terminal::open(&f, &["--allow-bash"]);
    term.wait("Ask anything");
    for i in 0..9 {
        term.send(&format!("question-{i}\r"));
        let padding = if i < 5 {
            String::new()
        } else {
            "x".repeat(3200)
        };
        reply(
            f.request("/responses"),
            200,
            measured(&format!("{padding}answer-{i}")),
        );
        let mut request = f.request("/responses");
        let hint = body(&mut request);
        assert_eq!(hint["tools"], json!([]));
        let packed = hint["input"][0]["content"][0]["text"].as_str().unwrap();
        assert!(packed.chars().count() <= 10000);
        let context: Vec<Value> = serde_json::from_str(packed).unwrap();
        assert!((1..=8).contains(&context.len()));
        assert!(
            context
                .iter()
                .all(|e| e["text"].as_str().unwrap().chars().count() <= 3000)
        );
        assert!(packed.contains(&format!("answer-{i}")));
        if i >= 4 {
            assert!(!packed.contains("question-0"));
        }
        if i == 8 {
            let mut response = bash("touch UNEXPECTED");
            response["output"]
                .as_array_mut()
                .unwrap()
                .push(text("Run suggested tool?")["output"][0].clone());
            reply(request, 200, response);
        } else {
            let next = format!("Try step {i}?");
            reply(request, 200, text(&next));
            term.wait(&next);
        }
    }
    term.wait("shortcuts");
    std::thread::sleep(Duration::from_millis(250));
    let raw = term.finish();
    assert!(!raw.contains("Run suggested tool?") && !root.join("UNEXPECTED").exists());
    assert!(f.server.try_recv().unwrap().is_none());
    let dir = session(&f);
    let meta: Value =
        serde_json::from_slice(&fs::read(dir.join(".state/meta.json")).unwrap()).unwrap();
    assert_eq!(meta["model_calls"], 9);
    assert_eq!(meta["tool_calls"], 0);
    let history = fs::read_to_string(dir.join("transcript.json")).unwrap();
    assert!(!history.contains("UNEXPECTED") && !history.contains("Try step"));
}

#[test]
fn rewind_picker_drops_deleted_turns_from_followup_suggestions() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        json!({
            "api_base":f.base,"next_question":true,"session_titles":"off","mid_turn_steering":false
        })
        .to_string(),
    )
    .unwrap();
    let mut t = super::terminal::Terminal::open(&f, &[]);
    t.wait("Ask anything");
    t.send("old request\r");
    reply(f.request("/responses"), 200, measured("Discarded answer"));
    reply(f.request("/responses"), 200, text("Do more?"));
    t.wait("Do more?");
    t.send("/rewind\r");
    t.wait("❯ 1  old request");
    t.send("\r");
    t.wait("Restore conversation");
    t.send("\x1b[B\r");
    t.wait("Rewound to before");
    t.wait("› old request");
    t.send(" revised\r");
    reply(f.request("/responses"), 200, measured("Current answer"));
    let mut req = f.request("/responses");
    let hint = body(&mut req)["input"].to_string();
    assert!(
        hint.contains("Current answer") && !hint.contains("Discarded answer"),
        "{hint}"
    );
    reply(req, 200, text("What next?"));
    t.wait("What next?");
    t.finish();
}

#[test]
fn dismissing_a_suggestion_closes_the_outstanding_request() {
    use std::io::Read;
    let f = Fixture::new();
    let server = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    fs::write(
        f.home.path().join("config.json"),
        json!({
            "api_base":format!("http://{}",server.local_addr().unwrap()),
            "next_question":true,"session_titles":"off","mid_turn_steering":false
        })
        .to_string(),
    )
    .unwrap();
    let request = || {
        let mut reader = BufReader::new(steering_connection(&server));
        let mut len = 0;
        for line in reader.by_ref().lines() {
            let line = line.unwrap().to_ascii_lowercase();
            if line.is_empty() {
                break;
            }
            if let Some(size) = line.strip_prefix("content-length:") {
                len = size.trim().parse::<usize>().unwrap();
            }
        }
        let mut data = vec![0; len];
        reader.read_exact(&mut data).unwrap();
        (
            reader.into_inner(),
            serde_json::from_slice::<Value>(&data).unwrap(),
        )
    };
    let mut t = super::terminal::Terminal::open(&f, &[]);
    t.wait("Ask anything");
    t.send("first request\r");
    let (mut tcp, _) = request();
    let data = measured("First answer").to_string();
    write!(tcp,"HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{data}",data.len()).unwrap();
    drop(tcp);
    let (mut pending, body) = request();
    assert!(
        body["instructions"]
            .as_str()
            .unwrap()
            .starts_with("Predict")
    );
    t.wait("shortcuts");
    t.send("/help\r");
    t.wait("show shortcuts");
    assert_eq!(pending.read(&mut [0]).unwrap(), 0);
    t.finish();
}

#[test]
fn fullscreen_title_suggestion_correction_and_scrollback() {
    let f = Fixture::new();
    let config = f.home.path().join("config.json");
    fs::write(
        &config,
        json!({"next_question":true,"api_base":f.base,"mid_turn_steering":false,
            "projects":{(f.home.path().canonicalize().unwrap().to_str().unwrap()):"trusted"}})
        .to_string(),
    )
    .unwrap();
    let mut t = super::terminal::Terminal::sized(&f, &["--allow-bash"], 26, 120);
    t.wait("Ask");
    t.send("/quitt now\r");
    t.wait("Unknown");
    // A leading space turns the restored draft into a literal message.
    t.send("\x01 \r");
    let mut req = f.request("/responses");
    let b = body(&mut req);
    assert!(
        b["input"][0]["content"][0]["text"]
            .as_str()
            .unwrap()
            .ends_with(" /quitt now")
    );
    reply(req, 200, bash("printf private-output"));
    reply(f.request("/responses"), 200, measured("First-answer"));
    let mut kinds = vec![];
    for _ in 0..2 {
        let mut req = f.request("/responses");
        let b = body(&mut req);
        assert_eq!(b["tools"], json!([]));
        assert!(!b.to_string().contains("private-output") && !b.to_string().contains("<context>"));
        assert!(b.to_string().contains("First-answer"));
        let title = b["instructions"].as_str().unwrap().starts_with("Name");
        kinds.push(title);
        reply(
            req,
            200,
            text(if title {
                "**Title: Session testing**"
            } else {
                "Suggest more tests?"
            }),
        );
    }
    assert!(kinds.contains(&true) && kinds.contains(&false));
    t.wait("Suggest");
    let path = session(&f).join("session.json");
    let start = Instant::now();
    while !fs::read_to_string(&path)
        .unwrap()
        .contains("Session testing")
    {
        assert!(start.elapsed() < Duration::from_secs(4));
        std::thread::sleep(Duration::from_millis(25));
    }
    fs::write(&config, b"{}").unwrap();
    t.send("\t please\r");
    let mut req = f.request("/responses");
    let b = body(&mut req);
    assert_eq!(
        b["input"].as_array().unwrap().last().unwrap()["content"][0]["text"],
        "Suggest more tests? please"
    );
    assert!(!b.to_string().contains("Session testing"));
    reply(req, 200, measured("Second-answer"));
    t.wait("Second-answer");
    let raw = t.finish();
    let restored = raw.split_once("\x1b[?1049l").unwrap().1;
    assert!(restored.contains("Resume with coder"), "{restored:?}");
    assert!(restored.contains("First-answer") && restored.contains("Second-answer"));
}

fn chat_events(req: tiny_http::Request, events: &[Value]) {
    let mut wire = String::new();
    for event in events {
        wire.push_str(&format!("data: {event}\n\n"));
    }
    wire.push_str("data: [DONE]\n\n");
    req.respond(
        Response::from_string(wire).with_header(
            tiny_http::Header::from_bytes("Content-Type", "text/event-stream").unwrap(),
        ),
    )
    .unwrap();
}

#[test]
fn chat_stream_requires_completion_and_pairs_unindexed_calls() {
    let f = Fixture::new();
    let child = f.task(&[
        "--allow-bash",
        "--provider",
        "openai-chat",
        "--model",
        "local",
        "--max-turns",
        "3",
    ]);
    let path = "/chat/completions";
    let call = |command: &str| json!({"function":{"name":"bash","arguments":json!({"command":command}).to_string()}});
    // EOF alone must not release a tool, even when its JSON is complete.
    events(
        f.request(path),
        json!({"choices":[{"delta":{"tool_calls":[call("touch unexpected")]}}]}),
    );
    chat_events(
        f.request(path),
        &[
            json!({"choices":[{"delta":{"tool_calls":[call("printf first"),call("printf second")]}}]}),
            json!({"usage":{"prompt_tokens":25,"completion_tokens":7}}),
        ],
    );
    let mut req = f.request(path);
    assert!(!f.home.path().join("unexpected").exists());
    let messages = body(&mut req)["messages"].take();
    for (n, output) in ["first", "second"].iter().enumerate() {
        let id = format!("call_{n}");
        assert_eq!(messages[2]["tool_calls"][n]["id"], id);
        assert_eq!(messages[3 + n]["tool_call_id"], id);
        assert!(
            messages[3 + n]["content"]
                .as_str()
                .unwrap()
                .starts_with(output)
        );
    }
    chat_events(
        req,
        &[json!({"choices":[{"delta":{"tool_calls":[call("printf third")]}}]})],
    );
    let mut req = f.request(path);
    let next = body(&mut req);
    let messages = next["messages"].as_array().unwrap();
    let index = messages
        .iter()
        .rposition(|m| m["role"] == "assistant")
        .unwrap();
    assert_eq!(messages[index]["tool_calls"][0]["id"], "call_2");
    let result = &messages[index + 1];
    assert_eq!(result["tool_call_id"], "call_2");
    assert!(result["content"].as_str().unwrap().starts_with("third"));
    chat_events(req, &[json!({"choices":[{"delta":{"content":"okay"}}]})]);
    assert_eq!(success(child), "okay\n");
    let meta: Value =
        serde_json::from_slice(&fs::read(session(&f).join(".state/meta.json")).unwrap()).unwrap();
    assert_eq!(meta["input_tokens"], 25);
}

#[test]
fn chat_refusals_stop_once_and_discard_tool_calls() {
    for stream in [true, false] {
        for filter in [true, false] {
            let f = Fixture::new();
            let mut child = f.task(&[
                "--allow-bash",
                "--provider",
                "openai-chat",
                "--model",
                "local",
                "--max-turns",
                "1",
            ]);
            let req = f.request("/chat/completions");
            let mut message = json!({"role":"assistant","tool_calls":[{"index":0,"id":"x","function":{"name":"bash","arguments":r#"{"command":"touch unexpected"}"#}}]});
            if !filter {
                message["refusal"] = json!("Declined");
            }
            let key = if stream { "delta" } else { "message" };
            let payload = json!({"choices":[{(key):message,"finish_reason":if filter {"content_filter"} else {"stop"}}],"usage":{"prompt_tokens":123,"completion_tokens":2}});
            if stream {
                chat_events(req, &[payload]);
            } else {
                reply(req, 200, payload);
            }
            use wait_timeout::ChildExt;
            assert!(
                child
                    .wait_timeout(Duration::from_secs(5))
                    .unwrap()
                    .is_some()
            );
            assert!(success(child).contains("declined"));
            let meta: Value =
                serde_json::from_slice(&fs::read(session(&f).join(".state/meta.json")).unwrap())
                    .unwrap();
            assert_eq!(meta["status"], "stopped_refusal");
            assert_eq!(meta["input_tokens"], 123);
            assert!(!f.home.path().join("unexpected").exists());
            assert!(
                !fs::read_to_string(session(&f).join("transcript.json"))
                    .unwrap()
                    .contains("touch unexpected")
            );
        }
    }
}

#[test]
fn chat_gateway_retries_without_stream_options_and_replays_tool_metadata() {
    let f = Fixture::new();
    fs::write(f.home.path().join("config.json"),json!({"api_base":f.base,"provider":"openai-chat","model":"deepseek-reasoner","max_output_tokens":321,"request_max_retries":0}).to_string()).unwrap();
    let child = f
        .cmd(&["-p", "test", "--allow-bash", "--max-turns", "2"])
        .spawn()
        .unwrap();
    let path = "/chat/completions";
    let mut req = f.request(path);
    let mut initial = body(&mut req);
    assert_eq!(initial["stream_options"]["include_usage"], true);
    assert_eq!(initial["max_tokens"], 321);
    assert!(initial.get("max_completion_tokens").is_none());
    reply(
        req,
        400,
        json!({"error":{"message":"unsupported stream_options"}}),
    );
    let mut req = f.request(path);
    initial.as_object_mut().unwrap().remove("stream_options");
    assert_eq!(body(&mut req), initial);
    chat_events(
        req,
        &[
            json!({"choices":[{"delta":{"reasoning_content":"part","reasoning_details":[{"type":"reasoning.encrypted","index":0,"data":"ab"}],"tool_calls":[{"index":0,"id":"one","function":{"name":"bash","arguments":"{"},"extra_content":{"google":{"thought_signature":"signed"}}}]}}]}),
            json!({"choices":[{"delta":{"reasoning":" two","reasoning_details":[{"type":"reasoning.encrypted","index":0,"data":"cd"}],"tool_calls":[{"index":0,"function":{"arguments":"\"command\":\"printf hi\"}"}}]},"finish_reason":"tool_calls"}]}),
        ],
    );
    let mut req = f.request(path);
    let next = body(&mut req);
    assert!(next.get("stream_options").is_none());
    let msg = &next["messages"][2];
    assert_eq!(msg["reasoning_content"], "part two");
    assert_eq!(msg["reasoning_details"][0]["data"], "abcd");
    assert_eq!(
        msg["tool_calls"][0]["extra_content"]["google"]["thought_signature"],
        "signed"
    );
    reply(
        req,
        200,
        json!({"choices":[{"finish_reason":"stop","message":{"role":"assistant","content":"done"}}]}),
    );
    assert_eq!(success(child), "done\n");
}

#[test]
fn claude_stream_keeps_signed_thinking_and_recovers_without_rerunning_bash() {
    let f = Fixture::new();
    let child = f.task(&[
        "--allow-bash",
        "--provider",
        "anthropic",
        "--model",
        "claude-opus-5-5",
        "--max-turns",
        "2",
    ]);
    let path = "/v1/messages";
    let mut first = f.request(path);
    let start = body(&mut first);
    assert_eq!(start["max_tokens"], 128000);
    assert_eq!(start["cache_control"]["type"], "ephemeral");
    let data = [
        json!({"type":"message_start","message":{"content":[],"usage":{"input_tokens":20}}}),
        json!({"type":"content_block_start","content_block":{"type":"thinking","thinking":"","signature":""}}),
        json!({"type":"content_block_delta","delta":{"type":"thinking_delta","thinking":"rea"}}),
        json!({"type":"content_block_delta","delta":{"type":"thinking_delta","thinking":"son"}}),
        json!({"type":"content_block_delta","delta":{"type":"signature_delta","signature":"sig-"}}),
        json!({"type":"content_block_delta","delta":{"type":"signature_delta","signature":"1"}}),
        json!({"type":"content_block_stop"}),
        json!({"type":"content_block_start","content_block":{"type":"tool_use","name":"bash","id":"one","input":{"command":"printf x >> count"}}}),
        json!({"type":"content_block_stop"}),
        json!({"type":"message_delta","delta":{"stop_reason":"tool_use"},"usage":{"output_tokens":10}}),
        json!({"type":"message_stop"}),
    ];
    chat_events(first, &data);
    let mut req = f.request(path);
    let replay = body(&mut req);
    assert_eq!(
        replay["messages"][0]["content"][0]["cache_control"]["type"],
        "ephemeral"
    );
    assert_eq!(
        replay["messages"][1]["content"][0],
        json!({"type":"thinking","thinking":"reason","signature":"sig-1"})
    );
    reply(
        req,
        400,
        json!({"error":{"message":"Invalid signature in thinking block"}}),
    );
    let mut retry = f.request(path);
    let recovered = body(&mut retry);
    assert!(!recovered["messages"].to_string().contains("sig-1"));
    assert_eq!(recovered["messages"][1]["content"][0]["id"], "one");
    assert_eq!(recovered["messages"][2]["content"][0]["tool_use_id"], "one");
    reply(
        retry,
        200,
        json!({"stop_reason":"end_turn","content":[{"type":"text","text":"ok"}]}),
    );
    assert_eq!(success(child), "ok\n");
    assert_eq!(
        fs::read_to_string(f.home.path().join("count")).unwrap(),
        "x"
    );
}

#[test]
fn standalone_task_resumes_in_place_with_explicit_home_and_new_bash_permission() {
    let f = Fixture::new();
    let dir = f.home.path().join("input/batch/task");
    let work = dir.join("work");
    fs::create_dir_all(&work).unwrap();
    let config = json!({"model":"fake","api_base":f.base,"workdir":"work","max_turns":1,
        "hooks":{"pre_bash":{"command":"touch unexpected"}}})
    .to_string();
    fs::write(dir.join("config.json"), &config).unwrap();
    fs::write(dir.join("task.md"), "original task\n").unwrap();
    fs::write(dir.join("prompt.md"), "Custom prompt {transcript_path}").unwrap();
    let run = |opts: &[&str]| {
        f.cmd(&["run-session", "input/batch/task", "--json"])
            .args(opts)
            .spawn()
            .unwrap()
    };
    let first = run(&["--allow-bash"]);
    let mut req = f.request("/responses");
    let initial = body(&mut req);
    assert!(
        initial["instructions"]
            .as_str()
            .unwrap()
            .contains("Custom prompt")
    );
    assert_eq!(initial["input"][0]["content"][0]["text"], "original task\n");
    let busy = run(&[]).wait_with_output().unwrap();
    assert!(!busy.status.success());
    assert!(String::from_utf8_lossy(&busy.stderr).contains("already in use"));
    reply(
        req,
        200,
        bash("printf '%s\\n' \"$CODER_HOME\" \"$CODER_SESSION\" > locations"),
    );
    assert!(success(first).contains("stopped_max_turns"));
    assert_eq!(
        fs::read_to_string(work.join("locations")).unwrap(),
        format!(
            "{}\n{}\n",
            f.home.path().canonicalize().unwrap().display(),
            dir.canonicalize().unwrap().display()
        )
    );
    assert!(!work.join("unexpected").exists());
    fs::write(dir.join("task.md"), "do not send this").unwrap();
    let resumed = run(&[]);
    let mut req = f.request("/responses");
    let second = body(&mut req);
    let input = second["input"].to_string();
    assert_eq!(input.matches("original task").count(), 1);
    assert!(!input.contains("do not send this"));
    assert!(second["tools"].as_array().is_none_or(Vec::is_empty));
    reply(req, 200, bash("touch forbidden"));
    success(resumed);
    assert!(!work.join("forbidden").exists());
    assert_eq!(fs::read_to_string(dir.join("config.json")).unwrap(), config);
    assert!(dir.join("log/outputs/t001_c1.txt").is_file());
    assert!(!f.home.path().join("sessions").exists());
}

#[test]
fn chatgpt_plan_limit_is_terminal_for_http_json_and_streaming_replies() {
    for format in ["http", "json", "stream", "paid-failed"] {
        let f = Fixture::new();
        let child = f.task(&["--json"]);
        let req = f.request("/responses");
        let error = json!({"code":"subscription_sharing_usage_limit_exceeded","message":"private response"});
        match format {
            "http" => req
                .respond(
                    Response::from_string(json!({"error":error}).to_string())
                        .with_status_code(429)
                        .with_header(Header::from_bytes("Retry-After", "0").unwrap()),
                )
                .unwrap(),
            "paid-failed" => reply(
                req,
                200,
                json!({
                    "status":"failed", "code":error["code"],
                    "usage":{"input_tokens":10,"output_tokens":7,"cost_usd":0.04}
                }),
            ),
            "json" => reply(req, 200, json!({"error":error})),
            _ => events(
                req,
                json!({"type":"response.failed","response":{"error":error}}),
            ),
        }
        let out = child.wait_with_output().unwrap();
        assert_eq!(out.status.code(), Some(1));
        let stdout = String::from_utf8(out.stdout).unwrap();
        assert!(
            stdout.contains("stopped_usage_limit") && stdout.contains("chatgpt.com/settings/usage")
        );
        assert!(!stdout.contains("private response") && !stdout.contains("\"retry\""));
        let meta: Value =
            serde_json::from_slice(&fs::read(session(&f).join(".state/meta.json")).unwrap())
                .unwrap();
        assert_eq!(meta["status"], "stopped_usage_limit");
        assert_eq!(meta["throttle_waits"], 0);
        if format == "paid-failed" {
            assert_eq!(meta["model_calls"], 1);
            assert_eq!(meta["input_tokens"], 10);
            assert_eq!(meta["output_tokens"], 7);
            assert!(f.server.try_recv().unwrap().is_none());
        }
    }
}

#[test]
fn throttling_and_latency_survive_a_session_restart() {
    let f = Fixture::new();
    let child = f.task(&[]);
    for status in [529, 429, 409] {
        f.request("/responses")
            .respond(
                Response::empty(status)
                    .with_header(Header::from_bytes("Retry-After", "0.03").unwrap()),
            )
            .unwrap();
    }
    reply(f.request("/responses"), 200, measured("finished"));
    success(child);
    let dir = session(&f);
    let meta = || {
        serde_json::from_slice::<Value>(&fs::read(dir.join(".state/meta.json")).unwrap()).unwrap()
    };
    let initial = meta();
    assert_eq!(initial["throttle_waits"], 2);
    assert_eq!(initial["throttle_wait_s"], 0.06);
    let latency = initial["model_latency_s"].as_f64().unwrap();
    assert!(latency > 0.0);
    let child = f.cmd(&["-c", "-p", "again"]).spawn().unwrap();
    reply(f.request("/responses"), 200, measured("again"));
    success(child);
    let final_meta = meta();
    assert_eq!(final_meta["throttle_waits"], 2);
    assert_eq!(final_meta["throttle_wait_s"], 0.06);
    assert!(final_meta["model_latency_s"].as_f64().unwrap() > latency);
    let log = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
    assert_eq!(log.matches("\"latency_s\"").count(), 2);
}

#[test]
fn unfinished_json_and_overload_retry_inside_one_model_turn() {
    for (provider, path) in [
        ("anthropic", "/v1/messages"),
        ("openai-chat", "/chat/completions"),
        ("openai-responses", "/responses"),
    ] {
        let f = Fixture::new();
        let child = f.task(&[
            "--provider",
            provider,
            "--model",
            "local",
            "--max-turns",
            "1",
            "--allow-bash",
        ]);
        let mut req = f.request(path);
        let original = body(&mut req);
        let done = match provider {
            "anthropic" => {
                reply(req, 529, json!({"error":{"type":"overloaded_error"}}));
                json!({"stop_reason":"end_turn","content":[{"type":"text","text":"ok"}]})
            }
            "openai-chat" => {
                reply(
                    req,
                    200,
                    json!({"choices":[{"finish_reason":null,"message":{"role":"assistant","content":"partial"}}]}),
                );
                json!({"choices":[{"finish_reason":"stop","message":{"role":"assistant","content":"ok"}}]})
            }
            _ => {
                let mut unfinished = bash("touch unexpected");
                unfinished["status"] = json!("in_progress");
                reply(req, 200, unfinished);
                text("ok")
            }
        };
        let mut retry = f.request(path);
        assert_eq!(body(&mut retry), original);
        reply(retry, 200, done);
        assert_eq!(success(child), "ok\n");
        assert!(!f.home.path().join("unexpected").exists());
        assert!(
            !fs::read_to_string(session(&f).join("transcript.json"))
                .unwrap()
                .contains("partial")
        );
    }
}

#[test]
fn edited_images_are_converted_for_the_gateway_without_rewriting_history() {
    for (provider, path) in [
        ("openai-responses", "/responses"),
        ("anthropic", "/v1/messages"),
        ("openai-chat", "/chat/completions"),
    ] {
        let f = Fixture::new();
        let child = f.task(&["--provider", provider, "--model", "local"]);
        let anthropic = provider == "anthropic";
        let responses = provider == "openai-responses";
        let done = if responses {
            text("ok")
        } else if anthropic {
            json!({"stop_reason":"end_turn","content":[{"type":"text","text":"ok"}]})
        } else {
            json!({"choices":[{"finish_reason":"stop","message":{"role":"assistant","content":"ok"}}]})
        };
        reply(f.request(path), 200, done.clone());
        success(child);
        let transcript = session(&f).join("transcript.json");
        let mut original: Value = serde_json::from_slice(&fs::read(&transcript).unwrap()).unwrap();
        let url = format!("data:image/png;base64,{PNG}");
        let image = if anthropic {
            fs::write(
                f.home.path().join("shot.dat"),
                base64::Engine::decode(&base64::engine::general_purpose::STANDARD, PNG).unwrap(),
            )
            .unwrap();
            json!({"type":"image","path":"shot.dat"})
        } else {
            json!({"type":"input_image","image_url":url,"detail":"high"})
        };
        let extra = if anthropic {
            json!({"type":"image_url","image_url":{"image_url":{"url":url,"detail":"low"}}})
        } else {
            json!({"type":"image_url","image_url":{"url":url},"detail":"low"})
        };
        let native = if responses {
            json!({"type":"input_image","file_id":"file-123","detail":"high","path":"private-original"})
        } else if anthropic {
            json!({"type":"image","source":{"type":"base64","media_type":"image/png","data":PNG,"path":"private-original"},"path":"private-original"})
        } else {
            json!({"type":"image_url","image_url":{"url":url,"path":"private-original"},"path":"private-original"})
        };
        original["items"].as_array_mut().unwrap().push(
            json!({"role":"user","content":[image,extra,native,
                {"type":"input_image","image_url":"file:///private-original"},
                {"type":"image","source":{"type":"url","url":"/private-original"}},
                {"type":"image_url","image_url":{"url":"file:///private-original"}}
            ]}),
        );
        fs::write(&transcript, original.to_string()).unwrap();
        let child = f.cmd(&["-c", "-p", "next"]).spawn().unwrap();
        let mut req = f.request(path);
        let b = body(&mut req);
        let parts = if responses {
            &b["input"][2]["content"]
        } else {
            &b["messages"][if anthropic { 2 } else { 3 }]["content"]
        };
        let sent = &parts[0];
        assert!(!b.to_string().contains("private-original"));
        for n in 3..6 {
            assert!(
                parts[n]["text"]
                    .as_str()
                    .is_some_and(|s| s.contains("image")),
                "{parts}"
            );
        }
        if responses {
            assert_eq!(sent, &image);
            assert_eq!(
                parts[1],
                json!({"type":"input_image","image_url":url,"detail":"low"})
            );
            assert_eq!(
                parts[2],
                json!({"type":"input_image","file_id":"file-123","detail":"high"})
            );
        } else if anthropic {
            assert_eq!(
                sent["source"],
                json!({"type":"base64","media_type":"image/png","data":PNG})
            );
            assert_eq!(parts[1]["source"], sent["source"]);
            assert_eq!(parts[2]["source"], sent["source"]);
        } else {
            assert_eq!(
                sent,
                &json!({"type":"image_url","image_url":{"url":url,"detail":"high"}})
            );
            assert_eq!(parts[1]["image_url"], json!({"url":url,"detail":"low"}));
            assert!(parts[1].get("detail").is_none());
            assert_eq!(parts[2]["image_url"]["url"], url);
        }
        reply(req, 200, done);
        success(child);
        let saved: Value = serde_json::from_slice(&fs::read(transcript).unwrap()).unwrap();
        assert_eq!(saved["items"][2]["content"][0], image);
        assert_eq!(saved["items"][2]["content"][1], extra);
        assert_eq!(saved["items"][2]["content"][2], native);
    }
}

#[test]
fn imported_journal_has_tool_output_and_a_title_without_trusting_external_paths() {
    let f = Fixture::new();
    let child = f.task(&[]);
    reply(f.request("/responses"), 200, measured("done"));
    success(child);
    let dir = session(&f);
    let id = dir.file_name().unwrap().to_str().unwrap();
    let mut info: Value =
        serde_json::from_slice(&fs::read(dir.join("session.json")).unwrap()).unwrap();
    info["title"] = Value::Null;
    fs::write(dir.join("session.json"), info.to_string()).unwrap();
    fs::write(dir.join("transcript.json"),json!([{"role":"user","content":[{"text":"<context>hidden-context-test</context>\nHello "},{"text":false},{"text":"world\nnext"}]}]).to_string()).unwrap();
    let log = dir.join("log/outputs");
    fs::write(log.join("t001_c1.txt"), "$ printf abc\nabc\n").unwrap();
    let other = f.home.path().join("unrelated.txt");
    fs::write(&other, "private file").unwrap();
    std::os::unix::fs::symlink(&other, log.join("bad.txt")).unwrap();
    let events = [
        json!({"kind":"tool_call","tool":"bash","args":{"command":"printf abc"}}),
        json!({"kind":"tool_result","output":"/old/location/log/outputs/t001_c1.txt","exit_code":0,"duration_s":0.1}),
        json!({"kind":"tool_call","tool":"bash","args":{"command":"read link"}}),
        json!({"kind":"tool_result","output":log.join("bad.txt")}),
        json!({"kind":"tool_call","tool":"bash","args":{"command":"sleep 10"}}),
        json!({"kind":"interrupt"}),
        json!({"kind":"assistant","text":"Stopped."}),
    ];
    fs::write(
        dir.join("log/journal.jsonl"),
        events
            .iter()
            .map(Value::to_string)
            .collect::<Vec<_>>()
            .join("\n"),
    )
    .unwrap();
    let out = success(f.cmd(&["sessions", "export", id]).spawn().unwrap());
    assert!(out.starts_with("# Hello world\n"));
    assert!(out.contains("$ printf abc\nabc\n[exit 0, 0.1s]"));
    assert!(out.contains("$ read link\n[Tool output unavailable]"));
    assert!(
        !out.contains("private file") && !out.contains("hidden-context-test"),
        "{out}"
    );
    assert!(out.contains("sleep 10\n````\n\n> Interrupted\n\n## Model\n\nStopped."));
    assert!(out.contains("1 model calls"));
    observe(
        "journalFiles.json",
        &[vec![
            out.matches("abc\n[exit 0").count() as u64,
            out.matches("[Tool output unavailable]").count() as u64,
            out.matches("private file").count() as u64,
            out.matches("$ sleep 10\n[exit").count() as u64,
        ]],
    );
}

#[test]
fn mcp_text_output_saves_private_media_and_json_remains_lossless() {
    use std::os::unix::fs::PermissionsExt;
    let f = Fixture::new();
    let result = json!({"content":[
        {"type":"text","text":"chart"},
        {"type":"image","mimeType":"image/PNG; version=1","data":"QUJD"},
        {"type":"audio","mimeType":"audio/../../a","data":"REVG"},
        {"type":"image","data":"**bad**"},
        {"type":"resource","resource":{"text":"embedded"}},
        {"type":"resource_link","uri":"file:///ref"}
    ],"structuredContent":{"extra":true}});
    let script = r#"read -r init
echo '{"jsonrpc":"2.0","id":1,"result":{"protocolVersion":"2025-06-18"}}'
read -r ready
read -r call
printf '{"jsonrpc":"2.0","id":2,"result":%s}\n' "$REPLY""#;
    success(
        f.cmd(&["mcp", "add", "fixture", "--", "/bin/sh", "-c", script])
            .spawn()
            .unwrap(),
    );
    let invoke = |reply: &Value, raw: bool, tmp: &Path| {
        let mut command = f.cmd(&["mcp", "call", "fixture", "draw", "{}"]);
        if raw {
            command.arg("--json");
        }
        command
            .env("TMPDIR", tmp)
            .env("REPLY", reply.to_string())
            .output()
            .unwrap()
    };
    let rendered = invoke(&result, false, f.home.path());
    assert!(rendered.status.success(), "{rendered:?}");
    let text = String::from_utf8(rendered.stdout).unwrap();
    let lines: Vec<_> = text.lines().collect();
    assert_eq!(lines[0], "chart");
    assert_eq!(lines.len(), 6);
    let mut folder = None;
    for (line, name, bytes) in [
        (lines[1], "image-2.png", b"ABC"),
        (lines[2], "audio-3.bin", b"DEF"),
    ] {
        let path = Path::new(
            line.split_once(" saved to ")
                .unwrap()
                .1
                .strip_suffix(']')
                .unwrap(),
        );
        assert_eq!(path.file_name().unwrap(), name);
        assert_eq!(fs::read(path).unwrap(), bytes);
        assert_eq!(path.metadata().unwrap().permissions().mode() & 0o777, 0o600);
        let parent = path.parent().unwrap();
        assert_eq!(
            parent.metadata().unwrap().permissions().mode() & 0o777,
            0o700
        );
        assert_eq!(folder.get_or_insert(parent), &parent);
    }
    assert!(lines[3].contains("could not be saved"));
    assert_eq!(lines[4], "embedded");
    assert_eq!(lines[5], "[resource file:///ref]");
    let raw = invoke(&result, true, f.home.path());
    assert!(raw.status.success(), "{raw:?}");
    assert_eq!(
        serde_json::from_slice::<Value>(&raw.stdout).unwrap(),
        result
    );
    check_tool_outcomes(invoke);
}

fn check_tool_outcomes(invoke: impl Fn(&Value, bool, &Path) -> std::process::Output) {
    let media = json!({"type":"image","mimeType":"image/png","data":"QUJD"});
    let parts = json!([{"type":"text","text":"receipt"},media]);
    let cases = [
        (json!({"content":parts}), true),
        (json!({"content":[]}), true),
        (json!({"structuredContent":{"n":1}}), true),
        (json!({"content":[{"type":"extension","value":42}]}), true),
        (json!({}), false),
        (Value::Null, false),
        (json!([]), false),
        (json!("not an object"), false),
        (json!({"content":"wrong"}), false),
        (json!({"content":[media,null]}), false),
        (json!({"content":[media,{}]}), false),
        (
            json!({"content":[media,{"type":"text","text":false}]}),
            false,
        ),
        (json!({"content":null,"structuredContent":{"n":1}}), false),
    ];
    let mut rows = vec![];
    let captures = tempfile::tempdir().unwrap();
    for (case, (payload, valid)) in cases.into_iter().enumerate() {
        for (flag, value) in [
            None,
            Some(json!(false)),
            Some(json!(true)),
            Some(json!("true")),
            Some(Value::Null),
        ]
        .into_iter()
        .enumerate()
        {
            if !payload.is_object() && value.is_some() {
                continue;
            }
            let mut body = payload.clone();
            if let Some(v) = value {
                body["isError"] = v;
            }
            let accepted = valid && flag <= 2;
            for raw in [false, true] {
                let dir = tempfile::tempdir_in(captures.path()).unwrap();
                let out = invoke(&body, raw, dir.path());
                assert_eq!(
                    out.status.code(),
                    Some(i32::from(!accepted || flag == 2)),
                    "case {case}, flag {flag}: {out:?}"
                );
                if !accepted {
                    assert!(out.stdout.is_empty());
                    assert!(
                        String::from_utf8_lossy(&out.stderr).contains("Invalid tools/call result")
                    );
                } else if raw {
                    assert_eq!(serde_json::from_slice::<Value>(&out.stdout).unwrap(), body);
                }
                let saved = fs::read_dir(dir.path()).unwrap().any(|entry| {
                    entry
                        .unwrap()
                        .file_name()
                        .to_string_lossy()
                        .starts_with("coder-mcp-")
                });
                assert_eq!(saved, accepted && !raw && case == 0);
                rows.push(vec![
                    case as u64,
                    flag as u64,
                    raw as u64,
                    u64::from(out.status.success()),
                    u64::from(!out.stdout.is_empty()),
                    u64::from(saved),
                ]);
            }
        }
    }
    super::design::observe("toolOutcomes.json", &rows);
}

#[test]
fn persistent_mcp_restarts_after_losing_stdout_even_when_the_child_is_alive() {
    let f = Fixture::new();
    let script = r#"read -r init
echo '{"jsonrpc":"2.0","id":1,"result":{"protocolVersion":"2025-06-18"}}'
read -r ready
read -r request
echo '{"jsonrpc":"2.0","id":2,"result":{"tools":[{"name":"echo"}]}}'
read -r request
exec 1>&-
read -r request"#;
    success(
        f.cmd(&[
            "mcp",
            "add",
            "drops",
            "--persistent",
            "--",
            "/bin/sh",
            "-c",
            script,
        ])
        .spawn()
        .unwrap(),
    );
    let list = || {
        f.cmd(&["mcp", "tools", "drops", "--timeout", "2"])
            .spawn()
            .unwrap()
    };
    assert!(success(list()).contains("echo"));
    let output = list().wait_with_output().unwrap();
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("closed its output"));
    assert!(success(list()).contains("echo"));
    success(f.cmd(&["mcp", "remove", "drops"]).spawn().unwrap());
}

#[test]
#[ignore = "requires the reference checkout and Python 3"]
fn reference_parity_idle_terminal_and_live_freehand_agent_alternate_turns() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        r#"{"session_titles":"off"}"#,
    )
    .unwrap();
    let mut t =
        super::terminal::Terminal::sized(&f, &["--api-base", &f.base, "--allow-bash"], 28, 110);
    t.wait("Do you trust");
    t.send("\x1b[B\r");
    t.wait("Ask anything");
    t.send("turn one\r");
    let mut req = f.request("/responses");
    let affinity = header(&req, "session_id").unwrap().to_owned();
    let key = body(&mut req)["prompt_cache_key"].clone();
    reply(req, 200, measured("first message accepted"));
    t.wait("first message accepted");
    t.wait("shortcuts");
    let mut py = reference_command(
        &f,
        r#"
from freehand import session
from freehand.runtime.agent import Agent
a=Agent(session.all_sessions()[0]["path"])
assert a.start() and a.meta["model_calls"] == 1
assert a.submit("turn two")[1] == "second message accepted"
input("ready\n")
assert a.submit("turn four")[1] == "fourth message accepted"
assert a.meta["model_calls"] == 4 and a.meta["input_tokens"] == 400
"#,
    )
    .stdin(Stdio::piped())
    .spawn()
    .unwrap();
    let mut req = f.request("/responses");
    assert!(
        body(&mut req)["input"]
            .to_string()
            .contains("first message accepted")
    );
    events(
        req,
        json!({"type":"response.completed","response":measured("second message accepted")}),
    );
    let mut ready = String::new();
    BufReader::new(py.stdout.take().unwrap())
        .read_line(&mut ready)
        .unwrap();
    assert_eq!(ready.trim(), "ready");
    t.send("turn three\r");
    let mut req = f.request("/responses");
    assert_eq!(header(&req, "session_id"), Some(affinity.as_str()));
    let request = body(&mut req);
    assert_eq!(request["prompt_cache_key"], key);
    let input = request["input"].to_string();
    assert!(
        input.contains("second message accepted") && !input.contains("edited transcript.json"),
        "{input}"
    );
    reply(req, 200, measured("third message accepted"));
    t.wait("third message accepted");
    t.wait("shortcuts");
    writeln!(py.stdin.take().unwrap(), "go").unwrap();
    let mut req = f.request("/responses");
    let input = body(&mut req)["input"].to_string();
    assert!(
        input.contains("third message accepted") && !input.contains("edited transcript.json"),
        "{input}"
    );
    events(
        req,
        json!({"type":"response.completed","response":measured("fourth message accepted")}),
    );
    success(py);
    t.send("/status\r");
    t.wait("model calls 4");
    t.wait("context edits 0");
    t.finish();
    let saved = session(&f);
    let items: Value =
        serde_json::from_slice(&fs::read(saved.join("transcript.json")).unwrap()).unwrap();
    assert_eq!(
        items["items"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|item| item["role"] == "user")
            .count(),
        4
    );
    let log = fs::read_to_string(saved.join("log/journal.jsonl")).unwrap();
    assert!(!log.contains("\"transcript_edit\""));
}

#[test]
#[ignore = "requires the reference checkout and Python 3"]
fn reference_parity_custom_prompt_reloads_keep_the_original_template() {
    let f = Fixture::new();
    let first = f.task(&["--allow-bash"]);
    reply(f.request("/responses"), 200, text("started"));
    success(first);
    let dir = session(&f);
    let prompt = dir.join("prompt.md");
    let config = dir.join("config.json");
    let mut cfg: Value = serde_json::from_slice(&fs::read(&config).unwrap()).unwrap();
    let custom = "Original template 🌲\n{transcript_path} · {image_part}  \n\n\n";
    fs::write(&prompt, custom).unwrap();
    let py = reference_command(
        &f,
        r#"
from pathlib import Path
from freehand.runtime.agent import Agent
import json
a = Agent(next(Path("sessions").resolve().iterdir()))
a.start()
prompts = []
for enabled in (True, True, False):
    a.cfg["progress_updates"] = enabled
    a.load_prompt()
    prompts.append(a.prompt)
print(json.dumps(prompts))
"#,
    )
    .spawn()
    .unwrap();
    let expected: Vec<String> = serde_json::from_str(&success(py)).unwrap();
    for (enabled, rendered) in [true, true, false].into_iter().zip(expected) {
        cfg["progress_updates"] = json!(enabled);
        fs::write(&config, cfg.to_string()).unwrap();
        let child = f
            .cmd(&["--allow-bash", "-c", "-p", "continue"])
            .spawn()
            .unwrap();
        let mut req = f.request("/responses");
        assert_eq!(body(&mut req)["instructions"], rendered);
        reply(req, 200, text("done"));
        success(child);
        assert_eq!(fs::read_to_string(&prompt).unwrap(), custom);
    }
}

fn steering_task(f: &Fixture, base: &str, idle: u64) -> Command {
    let dir = f.home.path().join("task");
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("config.json"),json!({
        "model":"test","api_base":base,"workdir":".","mid_turn_steering":true,
        "stream_idle_timeout_ms":idle,"stream_max_retries":1,"unbounded_connection_retries":false
    }).to_string()).unwrap();
    f.cmd(&["run-session", "task", "--json", "--message", "start"])
}

fn steering_connection(listener: &std::net::TcpListener) -> std::net::TcpStream {
    listener.set_nonblocking(true).unwrap();
    let start = Instant::now();
    loop {
        match listener.accept() {
            Ok((tcp, _)) => {
                tcp.set_nonblocking(false).unwrap();
                tcp.set_read_timeout(Some(Duration::from_secs(4))).unwrap();
                return tcp;
            }
            Err(e)
                if e.kind() == std::io::ErrorKind::WouldBlock
                    && start.elapsed() < Duration::from_secs(5) =>
            {
                std::thread::sleep(Duration::from_millis(10));
            }
            Err(e) => panic!("No steering connection: {e}"),
        }
    }
}

#[test]
fn ipv6_proxy_retries_connect_before_the_websocket_upgrade() {
    use tokio_tungstenite::tungstenite::{Message, accept};
    let f = Fixture::new();
    let proxy = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let child = steering_task(&f, "http://[2001:db8::1]:9042/v1", 2000)
        .env(
            "HTTP_PROXY",
            format!("http://{}", proxy.local_addr().unwrap()),
        )
        .spawn()
        .unwrap();
    let connect = || {
        let mut tcp = steering_connection(&proxy);
        let mut header = String::new();
        let mut reader = BufReader::new(&mut tcp);
        while !header.ends_with("\r\n\r\n") {
            assert_ne!(reader.read_line(&mut header).unwrap(), 0);
        }
        assert_eq!(
            header,
            "CONNECT [2001:db8::1]:9042 HTTP/1.1\r\nHost: [2001:db8::1]:9042\r\n\r\n"
        );
        tcp
    };
    connect()
        .write_all(b"HTTP/1.1 429 Too Many Requests\r\nRetry-After: 0.01\r\n\r\n")
        .unwrap();
    let mut tcp = connect();
    tcp.write_all(b"HTTP/1.1  200 Connection established\r\n\r\n")
        .unwrap();
    let mut ws = accept(tcp).unwrap();
    assert!(
        ws.read()
            .unwrap()
            .to_text()
            .unwrap()
            .contains("response.create")
    );
    ws.send(Message::text(
        json!({"type":"response.completed","response":text("tunnel restored")}).to_string(),
    ))
    .unwrap();
    let out = success(child);
    assert!(
        out.contains("tunnel restored") && out.contains("\"status\":429"),
        "{out}"
    );
    assert!(
        out.contains("\"wait_s\":0.01") && !out.contains("transport_fallback"),
        "{out}"
    );
}

#[test]
fn websocket_ping_only_stream_retries_without_http_or_partial_reply() {
    use tokio_tungstenite::tungstenite::{Message, accept};
    let f = Fixture::new();
    let server = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let child = steering_task(&f, &format!("http://{}", server.local_addr().unwrap()), 300)
        .spawn()
        .unwrap();
    let open = || {
        let mut ws = accept(steering_connection(&server)).unwrap();
        let packet = ws.read().unwrap();
        assert!(packet.to_text().unwrap().contains("response.create"));
        (ws, packet)
    };
    let (mut ws, first) = open();
    ws.send(Message::text(
        json!({"type":"response.output_text.delta","delta":"discarded fragment"}).to_string(),
    ))
    .unwrap();
    let start = Instant::now();
    while ws.send(Message::Ping(Default::default())).is_ok() {
        assert!(
            start.elapsed() < Duration::from_secs(5),
            "pings kept the response alive"
        );
        std::thread::sleep(Duration::from_millis(25));
    }
    assert!(start.elapsed() >= Duration::from_secs(1));
    let (mut ws, next) = open();
    assert_eq!(first, next);
    ws.send(Message::text(
        json!({"type":"response.completed","response":text("recovered")}).to_string(),
    ))
    .unwrap();
    let out = success(child);
    assert!(
        out.contains("recovered") && !out.contains("transport_fallback"),
        "{out}"
    );
    let transcript = f.read("task/transcript.json").to_string();
    assert!(
        transcript.contains("recovered") && !transcript.contains("discarded fragment"),
        "{transcript}"
    );
}

#[test]
fn headerless_event_streams_honor_metadata_and_retry_after() {
    let f = Fixture::new();
    let child = f.task(&["--json"]);
    let send = |packet: Value| {
        let stream =
            format!("\r\nretry: 1000\r\nid: 1\r\n\r\nevent: error\r\n\r\ndata: {packet}\r\n\r\n");
        f.request("/responses")
            .respond(
                Response::from_data(stream)
                    .with_header(Header::from_bytes("Retry-After", "0.01").unwrap()),
            )
            .unwrap();
    };
    send(json!({"type":"response.failed","response":{"error":{"code":"server_error"}}}));
    send(json!({"type":"response.completed","response":text("done")}));
    let out = success(child);
    assert!(out.contains("\"wait_s\":0.01"), "{out}");
    assert_eq!(out.matches("\"type\":\"retry\"").count(), 1);
    assert!(out.contains("done"));
}
