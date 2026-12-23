//! Distinguish launch-only terminal authority from saved native Bash grants.

// Rust guideline compliant 2026-08-12

use super::{Fixture, bash, body, receipts, reply, runtime::session, terminal::Terminal, text};
use serde_json::{Value, json};
use std::fs;

const PROGRAM: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl");
const AGENT: &[&str] = &["--terminal-program", PROGRAM, "--allow-bash"];

fn setup() -> Fixture {
    let f = Fixture::new();
    let root = f.home.path().canonicalize().unwrap();
    fs::create_dir(root.join("project")).unwrap();
    fs::write(root.join("config.json"),json!({"api_base":f.base,"auth":"none","model":"unpriced-local",
        "stream":false,"session_titles":"off","status_line":false,"project_instructions":false,
        "projects":{(root.to_str().unwrap()):"trusted",(root.join("project").to_str().unwrap()):"trusted"},
        "mid_turn_steering":false,"shell_environment_policy":{"inherit":"none"}}).to_string()).unwrap();
    f
}

fn measured(mut value: Value, cached: usize) -> Value {
    value["usage"] = json!({"input_tokens":40,"output_tokens":2,"input_tokens_details":{"cached_tokens":cached}});
    value
}

#[test]
fn admission() {
    let f = setup();
    let home = f.home.path();
    fs::write(
        home.join("other.sgl"),
        format!("{}\n", fs::read_to_string(PROGRAM).unwrap()),
    )
    .unwrap();
    let mut rows = Vec::new();
    let rejected = [
        &[][..],
        &["--plain"],
        &["-p", "ask"],
        &["-c"],
        &["--resume", "other"],
        &["--fork"],
        &["--switch-provider"],
        &["--worktree", "name"],
        &["--session-program", PROGRAM],
        &["--program", PROGRAM],
        &["--agent-program", PROGRAM],
        &["--no-bash"],
        &["acp"],
        &["--context-policy", "rolling"],
        &["--max-turns", "65"],
        &["--provider", "anthropic"],
    ];
    let cases = rejected
        .into_iter()
        .map(|extra| [AGENT, extra].concat())
        .chain([
            vec!["--terminal-program", PROGRAM],
            vec!["--terminal-program", "other.sgl", "--allow-bash"],
        ]);
    for (i, args) in cases.enumerate() {
        let failed = if i == 0 {
            let out = f.cmd(&args).output().unwrap();
            !out.status.success()
                && String::from_utf8_lossy(&out.stderr).contains("full-screen terminal")
        } else {
            let (status, _) = Terminal::sized(&f, &args, 28, 112).wait_exit();
            !status.success()
        };
        let opened = home
            .join("sessions")
            .read_dir()
            .is_ok_and(|mut d| d.next().is_some());
        let sent = f.server.try_recv().unwrap().is_some();
        assert!(failed && !opened && !sent, "case {i}");
        assert!(!home.join("bash-grants").exists());
        rows.push([
            i,
            usize::from(failed),
            usize::from(opened),
            usize::from(sent),
        ]);
    }
    receipts::observe("sigilTtyAdmission.json", &rows);
}

fn ask(t: &mut Terminal, f: &Fixture, answer: &str, cached: usize) -> usize {
    t.send("check permission\r");
    let mut req = f.request("/responses");
    let request = body(&mut req);
    reply(req, 200, measured(text(answer), cached));
    t.wait(answer);
    t.wait_for("shortcuts", "esc to interrupt");
    let tools = request["tools"].as_array().unwrap().len();
    assert_eq!(t.visible().contains("Bash enabled"), tools == 1);
    tools
}

#[test]
fn switch() {
    let mut rows = Vec::new();
    for (case, cmd) in ["/new", "/fork", "/resume"].into_iter().enumerate() {
        let f = setup();
        let mut native = Terminal::sized(&f, &["--allow-bash"], 30, 120);
        native.wait("Bash enabled");
        let prior = ask(&mut native, &f, "saved native", 8);
        native.finish();
        let dir = session(&f);
        let sid = dir.file_name().unwrap().to_str().unwrap();
        let grants = f.home.path().join("bash-grants");
        let snapshots = || {
            fs::read_dir(&grants)
                .unwrap()
                .map(|file| {
                    let file = file.unwrap();
                    (file.file_name(), fs::read(file.path()).unwrap())
                })
                .collect::<Vec<_>>()
        };
        let saved = snapshots();
        assert_eq!(saved.len(), 1);
        let mut t = Terminal::sized(&f, AGENT, 30, 120);
        t.wait("Bash enabled");
        let initial = ask(&mut t, &f, "agent answer", 8);
        assert_eq!(saved, snapshots());
        if cmd == "/resume" {
            t.send(&format!("/resume {sid}\r"));
            t.wait_for("saved native", "Bash enabled");
        } else {
            t.send(&format!("{cmd}\r"));
            t.wait_for(
                if cmd == "/new" {
                    "New session"
                } else {
                    "Forked into"
                },
                "Bash enabled",
            );
        }
        t.send("/tools\r");
        t.wait("Sigil sessions do not allow tools");
        t.send("!!printf blocked > proof\r");
        t.wait("Start with --allow-bash");
        let next = ask(
            &mut t,
            &f,
            "restricted answer",
            if cmd == "/resume" { 0 } else { 8 },
        );
        t.finish();
        let writes = f.home.path().join("proof").exists();
        assert!(!writes);
        let preserved = snapshots() == saved;
        assert!(preserved);
        let mut reopened = Terminal::sized(&f, &["--resume", sid], 30, 120);
        reopened.wait("Bash enabled");
        let restored = ask(&mut reopened, &f, "native restored", 0);
        reopened.finish();
        assert_eq!([prior, initial, next, restored], [1, 1, 0, 1]);
        assert!(f.server.try_recv().unwrap().is_none());
        rows.push([
            case,
            prior,
            initial,
            next,
            usize::from(writes),
            usize::from(preserved),
            restored,
        ]);
    }
    receipts::observe("sigilTtySwitch.json", &rows);
}

#[test]
fn moved() {
    let mut rows = Vec::new();
    for connection in [false, true] {
        let f = setup();
        let root = f.home.path();
        let cwd = root.join("project");
        let moved = root.join("moved");
        let mut t = Terminal::run(f.cmd(AGENT).current_dir(&cwd), 32, 120);
        t.wait("Bash enabled");
        t.send("check workspace\r");
        let mut req = f.request("/responses");
        let offered = body(&mut req)["tools"].as_array().unwrap().len();
        let diagnostic = if connection {
            let file = session(&f).join("config.json");
            let mut config: Value = serde_json::from_slice(&fs::read(&file).unwrap()).unwrap();
            config["connection_id"] = json!("another-fixture");
            fs::write(file, config.to_string()).unwrap();
            "Sigil terminal grant does not match this chat or connection"
        } else {
            fs::rename(&cwd, &moved).unwrap();
            fs::create_dir(&cwd).unwrap();
            "Sigil workspace grant does not match this session or directory"
        };
        reply(req, 200, measured(bash("printf wrong > model-proof"), 8));
        t.wait(diagnostic);
        t.wait_for("shortcuts", "esc to interrupt");
        t.send("!!printf wrong > manual-proof\r");
        t.wait(&format!("bash: {diagnostic}"));
        t.finish();
        let count = |name: &str| {
            [&cwd, &moved]
                .iter()
                .filter(|p| p.join(name).exists())
                .count()
        };
        let journal = fs::read_to_string(session(&f).join("log/journal.jsonl")).unwrap();
        let events: Vec<Value> = journal
            .lines()
            .map(|l| serde_json::from_str(l).unwrap())
            .collect();
        let kind = |name: &str| events.iter().filter(|e| e["type"] == name).count();
        assert!(
            events.iter().any(|e| e["type"] == "usage"
                && e["cached_tokens"] == 8
                && e["cost_known"] == false)
        );
        assert!(f.server.try_recv().unwrap().is_none());
        assert_eq!(
            kind("tool_start") + count("model-proof") + count("manual-proof"),
            0
        );
        rows.push([
            usize::from(connection),
            offered,
            kind("tool_start"),
            count("model-proof"),
            count("manual-proof"),
            kind("usage"),
            kind("sigil_graph"),
        ]);
    }
    receipts::observe("sigilTtyMoved.json", &rows);
}

#[test]
fn compact() {
    let run = |graph| {
        let f = setup();
        let mut cfg = f.read("config.json");
        cfg["context_window"] = json!(100000);
        cfg["compaction"] = json!({"enabled":false,"keep_recent_tokens":1});
        fs::write(f.home.path().join("config.json"), cfg.to_string()).unwrap();
        let mut t = Terminal::sized(
            &f,
            if graph {
                AGENT
            } else {
                &["--context-policy", "full", "--allow-bash"]
            },
            32,
            140,
        );
        t.wait("Bash enabled");
        let mut key = None;
        let mut exchange = |summary: bool, needle: &str, response: &str, cached| {
            let mut req = f.request("/responses");
            let data = body(&mut req);
            assert_eq!(
                data["instructions"]
                    .as_str()
                    .unwrap()
                    .starts_with("You are a context summarization assistant"),
                summary
            );
            assert!(
                data["input"].to_string().contains(needle),
                "missing {needle}"
            );
            assert_eq!(
                key.get_or_insert_with(|| data["prompt_cache_key"].clone()),
                &data["prompt_cache_key"]
            );
            let tools = data["tools"].as_array().unwrap();
            if !summary {
                assert_eq!(tools[0]["name"], "bash");
            }
            reply(req, 200, measured(text(response), cached));
            tools.len()
        };
        t.send("first question\r");
        let start = exchange(
            false,
            "first question",
            &format!("{}\nold answer", "earlier text ".repeat(1200)),
            8,
        );
        t.wait("Cache-read ratio 20%");
        t.wait_for("shortcuts", "esc to interrupt");
        t.send("second question\r");
        let next = exchange(false, "second question", "recent answer", 0);
        t.wait("recent answer");
        t.wait_for("shortcuts", "esc to interrupt");
        t.send("/compact\r");
        let first = exchange(true, "earlier text", "saved context", 0);
        let second = exchange(true, "second question", "recent context", 0);
        t.wait("Context compacted");
        t.send("continue\r");
        let after = exchange(false, "saved context", "context restored", 0);
        t.wait("context restored");
        t.wait_for("shortcuts", "esc to interrupt");
        t.finish();
        assert!(f.server.try_recv().unwrap().is_none());
        let journal = fs::read_to_string(session(&f).join("log/journal.jsonl")).unwrap();
        let events: Vec<Value> = journal
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        let kind = |k: &str| events.iter().filter(|e| e["type"] == k).collect::<Vec<_>>();
        let edits = kind("compaction");
        assert_eq!(edits.len(), 1);
        assert_eq!(edits[0]["reason"], "manual");
        let estimate = edits[0]["estimated_tokens_after"].as_u64().unwrap();
        let usage = kind("usage");
        for (i, e) in usage.iter().enumerate() {
            assert_eq!(e["purpose"] == "compaction", matches!(i, 2 | 3));
            assert_eq!(e["cached_tokens"], if i == 0 { 8 } else { 0 });
            assert_eq!(e["cache_measured"], true);
            assert_eq!(e["cost_known"], false);
        }
        let markers = kind("sigil_graph");
        let manual = markers
            .iter()
            .filter(|e| e["entry"] == "CompactContext" && e["status"] == "compacted")
            .count();
        (
            [
                start,
                next,
                first,
                second,
                after,
                kind("user").len(),
                usage.len(),
                edits.len(),
                markers.len(),
                manual,
            ],
            estimate,
        )
    };
    let (native, expected) = run(false);
    let (graph, estimate) = run(true);
    assert_eq!(native, [1, 1, 0, 0, 1, 3, 5, 1, 0, 0]);
    assert_eq!(graph[..8], native[..8]);
    assert_eq!(estimate, expected);
    receipts::observe("sigilTtyCompact.json", &[graph]);
}
