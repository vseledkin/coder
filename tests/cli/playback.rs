//! Replay a serial tool journal through the editor, transcript exports and terminal.

// Rust guideline compliant 2026-08-12

use super::{Fixture, acp::Peer, design::observe, success, terminal::Terminal};
use serde_json::{Value, json};
use std::{fs, path::Path};

fn call(n: usize, id: Value) -> Value {
    json!({"kind":"tool_call","call_id":id,"tool":"bash","args":{"command":format!("echo step-{n}")}})
}

fn output(n: usize, id: Value, name: Value) -> Value {
    json!({"kind":"tool_result","call_id":id,"tool":name,"exit_code":0,
        "result":format!("output-{n:03}-end\n[exit 0]")})
}

fn save(dir: &Path, events: &[Value]) {
    let mut data = String::new();
    for event in events {
        data.push_str(&event.to_string());
        data.push('\n');
    }
    fs::write(dir.join("log/journal.jsonl"), data).unwrap();
}

fn create(f: &Fixture) -> (Peer, String) {
    let mut p = Peer::start(f.cmd(&["acp", "--allow-bash", "--api-base", &f.base]));
    p.send(
        2,
        "session/new",
        json!({"cwd":f.home.path(),"mcpServers":[]}),
    );
    let sid = p.until(2)["result"]["sessionId"]
        .as_str()
        .unwrap()
        .to_owned();
    (p, sid)
}

#[test]
fn journal_output_belongs_to_one_active_command() {
    let f = Fixture::new();
    let (mut p, sid) = create(&f);
    let dir = f.home.path().join("sessions").join(&sid);
    let mut events = vec![output(900, json!("a"), json!("bash"))];
    let mut accepted = vec![];
    for start in [Value::Null, json!("a")] {
        for end in [Value::Null, json!("a"), json!("b")] {
            for tool in [Value::Null, json!("bash"), json!("other")] {
                let i = accepted.len();
                events.push(call(i, start.clone()));
                events.push(output(i, end.clone(), tool.clone()));
                // Mismatched rows leave the proper result eligible. A duplicate is ignored.
                events.push(output(100 + i, start.clone(), json!("bash")));
                let good = start == end && tool != "other";
                accepted.push(if good { i } else { 100 + i });
            }
        }
    }
    for kind in [
        "user",
        "assistant",
        "interrupt",
        "rewind",
        "finish",
        "turn_end",
        "refusal",
        "session",
        "request_start",
        "model_call",
        "recovery",
    ] {
        let i = accepted.len();
        events.push(call(i, json!("a")));
        events.push(json!({"kind":kind, "text":"boundary", "users":999}));
        events.push(output(i, json!("a"), json!("bash")));
        accepted.push(0);
    }
    save(&dir, &events);
    p.send(
        3,
        "session/load",
        json!({"cwd":f.home.path(),"mcpServers":[],"sessionId":sid}),
    );
    assert_eq!(p.until(3)["result"], json!({}));
    let updates: Vec<_> = p
        .events
        .iter()
        .filter(|e| e["sessionUpdate"] == "tool_call" || e["sessionUpdate"] == "tool_call_update")
        .collect();
    assert_eq!(updates.len(), accepted.len() * 2);
    let md = success(f.cmd(&["sessions", "export", &sid]).spawn().unwrap());
    let html = success(
        f.cmd(&["sessions", "export", &sid, "--html"])
            .spawn()
            .unwrap(),
    );
    for out in [&md, &html] {
        assert!(!out.contains("output-900-end"), "orphan result");
        assert_eq!(out.matches("output-").count(), 18);
    }
    let mut rows = Vec::new();
    let mut ids = std::collections::HashSet::new();
    for (i, (pair, expected)) in updates.as_chunks::<2>().0.iter().zip(accepted).enumerate() {
        let (begin, end) = (pair[0], pair[1]);
        assert_eq!(begin["rawInput"]["command"], format!("echo step-{i}"));
        assert!(ids.insert(begin["toolCallId"].as_str().unwrap()));
        assert_eq!(begin["toolCallId"], end["toolCallId"]);
        let value = end["content"][0]["content"]["text"].as_str().unwrap();
        let completed = end["status"] == "completed";
        if i < 18 {
            assert!(
                completed && value.starts_with(&format!("output-{expected:03}-end")),
                "{i} {end}"
            );
        } else {
            assert!(end["status"] == "failed" && value.is_empty(), "{i} {end}");
        }
        let mut row = vec![i as u64, completed.into()];
        for out in [value, &md, &html] {
            for n in [i, 100 + i] {
                row.push(out.matches(&format!("output-{n:03}-end")).count() as u64);
            }
        }
        rows.push(row);
    }
    observe("playback.json", &rows);
}

#[test]
fn terminal_keeps_reused_ids_with_their_own_command() {
    let f = Fixture::new();
    let (p, sid) = create(&f);
    drop(p);
    let dir = f.home.path().join("sessions").join(&sid);
    let mut rows = Vec::new();
    for (i, id) in [json!("same"), Value::Null].into_iter().enumerate() {
        save(
            &dir,
            &[
                call(1, id.clone()),
                json!({"kind":"interrupt"}),
                json!({"kind":"user","text":"next turn"}),
                call(2, id.clone()),
                output(2, id, json!("bash")),
                json!({"kind":"assistant","text":"all done"}),
            ],
        );
        let mut term = Terminal::sized(&f, &["--resume", &sid, "--allow-bash"], 26, 116);
        term.wait("all done");
        term.send("\x0f");
        term.wait("output-002-end");
        let screen = term.visible();
        term.finish();
        let line = |s: &str| {
            screen
                .lines()
                .find(|l| l.contains(s))
                .unwrap_or_else(|| panic!("{screen}"))
        };
        let stopped = line("echo step-1").contains("stopped");
        let completed = line("echo step-2").contains("exit 0");
        assert!(stopped && completed, "{screen}");
        rows.push(vec![
            i as u64,
            stopped.into(),
            completed.into(),
            screen.matches("output-002-end").count() as u64,
        ]);
    }
    observe("terminalPlayback.json", &rows);
}

// Old journals may end inside a JSON escape and may no longer have a
// one-to-one transcript after editing, compaction or a rewind.
#[test]
fn legacy_replay_only_expands_unambiguous_prefixes() {
    let mut rows = vec![];
    let prefix = "🌲".repeat(4000);
    let cmd = format!("echo {}", "a".repeat(2980));
    let clipped = format!("{{\"command\": \"{cmd}\\u");
    assert_eq!(clipped.len(), 3000);
    for (case, (copies, suffixes)) in [
        (1, vec![]),
        (1, vec!["first"]),
        (2, vec!["first", "second"]),
        (2, vec!["second", "first"]),
        (2, vec!["first"]),
        (2, vec!["first", "first"]),
        (1, vec!["first", "second", "first"]),
    ]
    .into_iter()
    .enumerate()
    {
        let f = Fixture::new();
        let (mut p, sid) = create(&f);
        let dir = f.home.path().join("sessions").join(&sid);
        let mut items = vec![];
        for (i, suffix) in suffixes.iter().enumerate() {
            items.extend([
                json!({"role":"assistant","content":[{"type":"output_text","text":format!("{prefix} text-{suffix}")}]}),
                json!({"type":"function_call","call_id":i.to_string(),"name":"bash",
                       "arguments":json!({"command":format!("{cmd}木 cmd-{suffix}")}).to_string()}),
                json!({"type":"function_call_output","call_id":i.to_string(),"output":"done"}),
            ]);
        }
        fs::write(
            dir.join("transcript.json"),
            json!({"items":items}).to_string(),
        )
        .unwrap();
        let mut events = Vec::new();
        for _ in 0..copies {
            events.push(json!({"kind":"assistant","text":prefix}));
            events.push(json!({"kind":"tool_call","tool":"bash","args":clipped}));
            events.push(json!({"kind":"interrupt"}));
        }
        save(&dir, &events);
        p.send(
            3,
            "session/load",
            json!({"cwd":f.home.path(),"mcpServers":[],"sessionId":sid}),
        );
        assert_eq!(p.until(3)["result"], json!({}));
        let mut editor = String::new();
        for e in &p.events {
            match e["sessionUpdate"].as_str() {
                Some("agent_message_chunk") => {
                    editor.push_str(e["content"]["text"].as_str().unwrap())
                }
                Some("tool_call") => editor.push_str(
                    e["rawInput"]["command"]
                        .as_str()
                        .expect("readable command prefix"),
                ),
                _ => (),
            }
        }
        let md = success(f.cmd(&["sessions", "export", &sid]).spawn().unwrap());
        let html = success(
            f.cmd(&["sessions", "export", &sid, "--html"])
                .spawn()
                .unwrap(),
        );
        let mut row = vec![case as u64];
        for out in [&editor, &md, &html] {
            for needle in [
                &prefix[..],
                &cmd[..],
                "text-first",
                "cmd-first",
                "text-second",
                "cmd-second",
            ] {
                row.push(out.matches(needle).count() as u64);
            }
            assert_eq!(out.matches(&prefix).count(), copies);
            assert_eq!(out.matches(&cmd).count(), copies);
            let restored = matches!(case, 1 | 5);
            assert_eq!(
                out.matches("text-first").count(),
                if restored { copies } else { 0 }
            );
            assert_eq!(
                out.matches("cmd-first").count(),
                if restored { copies } else { 0 }
            );
            assert!(!out.contains("text-second") && !out.contains("cmd-second"));
        }
        rows.push(row);
    }
    observe("legacyPlayback.json", &rows);
}
