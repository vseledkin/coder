//! Check editor consent, binding loss and hook denials through real ACP pipes.

// Rust guideline compliant 2026-08-12

use super::{Fixture, acp::Peer, bash, body, receipts, reply, text};
use serde_json::{Value, json};
use std::fs;

const PROGRAM: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl");
const AGENT: &[&str] = &["acp", "--agent-program", PROGRAM, "--allow-bash"];
const MCP: &[&str] = &[
    "acp",
    "--agent-program",
    PROGRAM,
    "--allow-bash",
    "--allow-editor-mcp",
];

fn setup() -> Fixture {
    let f = Fixture::new();
    fs::write(f.home.path().join("config.json"),json!({"api_base":f.base,"auth":"none",
        "model":"unpriced-local","stream":false,"session_titles":"off","status_line":false,
        "project_instructions":false,"mid_turn_steering":false,"shell_environment_policy":{"inherit":"none"}}).to_string()).unwrap();
    f
}

fn prompt(sid: &str) -> Value {
    json!({"sessionId":sid,"prompt":[{"type":"text","text":"check"}]})
}

fn measured(mut response: Value, cached: usize) -> Value {
    response["usage"] = json!({"input_tokens":40,"output_tokens":2,"input_tokens_details":{"cached_tokens":cached}});
    response
}

fn servers() -> Value {
    json!([{"name":"local","command":"/usr/bin/false","args":[],"env":[]}])
}

#[test]
fn selection() {
    let f = setup();
    let home = f.home.path();
    fs::write(
        home.join("other.sgl"),
        format!("{}\n", fs::read_to_string(PROGRAM).unwrap()),
    )
    .unwrap();
    let mut rows = Vec::new();
    let cases = [
        vec!["acp", "--agent-program", PROGRAM],
        vec!["acp", "--agent-program", PROGRAM, "--allow-editor-mcp"],
        vec!["acp", "--allow-bash", "--allow-editor-mcp"],
        vec!["acp", "--program", PROGRAM, "--allow-editor-mcp"],
        vec!["acp", "--agent-program", "other.sgl", "--allow-bash"],
        [AGENT, &["--program", PROGRAM]].concat(),
        [&["--no-bash"][..], AGENT].concat(),
        [&["--context-policy", "rolling"][..], AGENT].concat(),
        [&["--max-turns", "65537"][..], AGENT].concat(),
    ];
    for (i, args) in cases.iter().enumerate() {
        let out = f.cmd(args).output().unwrap();
        let rejected = !out.status.success() && out.stdout.is_empty();
        assert!(rejected, "case {i}");
        rows.push([
            i,
            usize::from(rejected),
            usize::from(f.server.try_recv().unwrap().is_some()),
        ]);
    }
    for (args, list) in [
        (AGENT, servers()),
        (MCP, json!([servers()[0], servers()[0]])),
    ] {
        let mut peer = Peer::start(f.cmd(args));
        peer.send(2, "session/new", json!({"cwd":home,"mcpServers":list}));
        let denied = peer.until(2)["error"]["code"] == -32602;
        assert!(denied && peer.events.is_empty());
        rows.push([
            rows.len(),
            usize::from(denied),
            usize::from(f.server.try_recv().unwrap().is_some()),
        ]);
    }
    assert!(
        !home
            .join("sessions")
            .read_dir()
            .is_ok_and(|mut entries| entries.next().is_some())
    );
    assert!(!home.join("bash-grants").exists());
    receipts::observe("sigilEditorSelection.json", &rows);
}

#[test]
fn reopen() {
    let f = setup();
    let home = f.home.path();
    let mut owner = Peer::start(f.cmd(MCP));
    let mut load = json!({"cwd":home,"mcpServers":servers()});
    owner.send(2, "session/new", load.clone());
    let sid = owner.until(2)["result"]["sessionId"]
        .as_str()
        .unwrap()
        .to_owned();
    owner.send(3, "session/prompt", prompt(&sid));
    let mut req = f.request("/responses");
    let sent = body(&mut req);
    assert_eq!(sent["tools"][0]["name"], "bash");
    reply(req, 200, measured(text("saved"), 8));
    assert_eq!(owner.until(3)["result"]["stopReason"], "end_turn");
    drop(owner);
    let dir = home.join("sessions").join(&sid);
    let marker = dir.join(".state/acp-mcp.json");
    let info = fs::read(dir.join("session.json")).unwrap();
    assert_eq!(
        serde_json::from_slice::<Value>(&info).unwrap()["agent"],
        true
    );
    let journal = || fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
    let before = journal();
    load["sessionId"] = json!(sid);
    let mut unapproved = Peer::start(f.cmd(AGENT));
    unapproved.send(2, "session/load", load.clone());
    let denied = unapproved.until(2)["error"]["code"] == -32602;
    assert!(denied);
    let mut reconnect = Peer::start(f.cmd(MCP));
    let damaged = br#"{"names":"synthetic-private","socket":false}"#;
    fs::write(&marker, damaged).unwrap();
    reconnect.send(2, "session/load", load.clone());
    let failure = reconnect.until(2);
    let unreadable =
        failure["error"]["code"] == -32000 && failure.to_string().contains("unreadable");
    assert!(unreadable && !failure.to_string().contains("synthetic-private"));
    assert_eq!(fs::read(&marker).unwrap(), damaged);
    assert_eq!(fs::read(dir.join("session.json")).unwrap(), info);
    assert_eq!(journal(), before);
    let leaked = unapproved.events.len() + reconnect.events.len();
    assert_eq!(leaked, 0);
    // Both rejected peers are still connected. Neither may retain a lease.
    fs::remove_file(&marker).unwrap();
    load["mcpServers"] = json!([]);
    let mut chat = Peer::start(f.cmd(&["acp", "--program", PROGRAM]));
    chat.send(2, "session/load", load);
    assert_eq!(chat.until(2)["result"], json!({}));
    let replayed = chat.events.len();
    assert_eq!(chat.events[1]["content"]["text"], "saved");
    let binding = f.read(&format!("sessions/{sid}/.state/acp-mcp.json"));
    assert_eq!(binding["names"], json!([]));
    assert_eq!(binding["socket"], "");
    assert_eq!(binding["removed"], json!(["local"]));
    chat.send(3, "session/prompt", prompt(&sid));
    let mut req = f.request("/responses");
    let resumed = body(&mut req);
    assert_eq!(resumed["prompt_cache_key"], sent["prompt_cache_key"]);
    assert_eq!(resumed["tools"], json!([]));
    reply(req, 200, measured(text("restricted"), 0));
    assert_eq!(chat.until(3)["result"]["stopReason"], "end_turn");
    drop(chat);
    assert!(f.server.try_recv().unwrap().is_none());
    let postings = journal()
        .lines()
        .filter(|line| serde_json::from_str::<Value>(line).unwrap()["type"] == "usage")
        .count();
    receipts::observe(
        "sigilEditorReopen.json",
        &[[
            sent["tools"].as_array().unwrap().len(),
            usize::from(denied),
            usize::from(unreadable),
            leaked,
            replayed,
            resumed["tools"].as_array().unwrap().len(),
            binding["removed"].as_array().unwrap().len(),
            postings,
        ]],
    );
}

#[test]
fn changed_identity() {
    let mut rows = Vec::new();
    for swapped in [false, true] {
        let f = setup();
        let home = f.home.path();
        let mut peer = Peer::start(f.cmd(MCP));
        let [a, b] = [2, 3].map(|id| {
            let cwd = home.join(id.to_string());
            fs::create_dir(&cwd).unwrap();
            peer.send(id, "session/new", json!({"cwd":cwd,"mcpServers":servers()}));
            peer.until(id)["result"]["sessionId"]
                .as_str()
                .unwrap()
                .to_owned()
        });
        let dir = home.join("sessions").join(&a);
        let cwd = home.join("2");
        let moved = home.join("moved");
        peer.send(4, "session/prompt", prompt(&a));
        let mut req = f.request("/responses");
        let sent = body(&mut req);
        assert_eq!(sent["tools"][0]["name"], "bash");
        if swapped {
            // Same registered name, valid file, wrong live broker.
            let marker = ".state/acp-mcp.json";
            fs::copy(
                home.join("sessions").join(&b).join(marker),
                dir.join(marker),
            )
            .unwrap();
        } else {
            fs::rename(&cwd, &moved).unwrap();
            fs::create_dir(&cwd).unwrap();
        }
        reply(req, 200, measured(bash("printf wrong > proof"), 8));
        let rejected = peer.until(4)["error"]["code"] == -32603;
        assert!(rejected);
        peer.send(5, "session/prompt", prompt(&a));
        let next = peer.until(5)["error"]["code"] == -32602;
        assert!(next && peer.events.is_empty());
        drop(peer);
        let journal = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
        let events: Vec<Value> = journal
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        let count = |kind: &str| events.iter().filter(|e| e["type"] == kind).count();
        assert_eq!(count("user"), 1);
        assert!(
            events.iter().any(|e| e["type"] == "usage"
                && e["cached_tokens"] == 8
                && e["cost_known"] == false)
        );
        let writes = [cwd, moved, home.join("3")]
            .iter()
            .filter(|p| p.join("proof").exists())
            .count();
        assert_eq!(writes + count("tool_start") + count("tool_end"), 0);
        assert!(f.server.try_recv().unwrap().is_none());
        rows.push([
            usize::from(swapped),
            usize::from(rejected),
            usize::from(next),
            count("tool_start"),
            writes,
            count("usage"),
            count("sigil_graph"),
        ]);
    }
    receipts::observe("sigilEditorChanged.json", &rows);
}

#[test]
fn hook_denial() {
    let run = |graph| {
        let f = setup();
        let home = f.home.path();
        let mut config = f.read("config.json");
        config["hooks"] = json!({"pre_bash":"printf checked >> hook; echo rejected; exit 2"});
        fs::write(home.join("config.json"), config.to_string()).unwrap();
        let mut peer = Peer::start(f.cmd(if graph {
            AGENT
        } else {
            &["--context-policy", "full", "acp", "--allow-bash"]
        }));
        peer.send(2, "session/new", json!({"cwd":home,"mcpServers":[]}));
        let sid = peer.until(2)["result"]["sessionId"]
            .as_str()
            .unwrap()
            .to_owned();
        peer.send(3, "session/prompt", prompt(&sid));
        reply(
            f.request("/responses"),
            200,
            measured(bash("printf wrong > proof"), 8),
        );
        let mut req = f.request("/responses");
        let sent = body(&mut req);
        let output = sent["input"].as_array().unwrap().last().unwrap();
        assert_eq!(output["type"], "function_call_output");
        assert!(
            output["output"]
                .as_str()
                .unwrap()
                .contains("blocked by hook: rejected")
        );
        reply(req, 200, measured(text("denied"), 0));
        let done = peer.until(3)["result"]["stopReason"] == "end_turn";
        assert!(done);
        let [start, end, answer] = peer.events.as_slice() else {
            panic!("unexpected event order")
        };
        assert_eq!(start["sessionUpdate"], "tool_call");
        assert_eq!(end["sessionUpdate"], "tool_call_update");
        assert_eq!(end["toolCallId"], start["toolCallId"]);
        assert_eq!(end["status"], "failed");
        assert_eq!(answer["content"]["text"], "denied");
        assert_eq!(fs::read_to_string(home.join("hook")).unwrap(), "checked");
        assert!(f.server.try_recv().unwrap().is_none());
        let journal =
            fs::read_to_string(home.join("sessions").join(&sid).join("log/journal.jsonl")).unwrap();
        let events: Vec<Value> = journal
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        let count = |kind: &str| events.iter().filter(|e| e["type"] == kind).count();
        [
            count("tool_start"),
            count("tool_end"),
            usize::from(end["status"] == "failed"),
            usize::from(home.join("proof").exists()),
            usize::from(done),
            count("usage"),
            count("sigil_graph"),
        ]
    };
    let native = run(false);
    let graph = run(true);
    assert_eq!(native, [1, 1, 1, 0, 1, 2, 0]);
    assert_eq!(graph[..6], native[..6]);
    receipts::observe("sigilEditorHook.json", &[graph]);
}
