//! A reviewed terminal chat rejects tools locally and on editor reload.

// Rust guideline compliant 2026-08-12

use super::{
    Fixture, acp::Peer, body, header, receipts, reply, runtime::session, terminal::Terminal, text,
};
use serde_json::{Value, json};
use std::fs;

const PROGRAM: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl");

#[test]
fn deny_tools_across_hosts() {
    let f = Fixture::new();
    let home = f.home.path();
    fs::write(
        home.join("config.json"),
        json!({"api_base":f.base,"auth":"none","model":"unpriced-local",
            "session_titles":"off","mid_turn_steering":false})
        .to_string(),
    )
    .unwrap();

    let mut terminal = Terminal::sized(&f, &["--session-program", PROGRAM], 32, 120);
    terminal.wait("Ask anything");
    terminal.send("/tools\r");
    let denial = "Sigil sessions do not allow tools";
    terminal.wait(denial);
    let denied = terminal.visible().matches(denial).count();
    assert!(f.server.try_recv().unwrap().is_none());

    terminal.send("check access\r");
    let mut req = f.request("/responses");
    assert!(header(&req, "Authorization").is_none());
    let sent = body(&mut req);
    assert_eq!(
        sent["input"],
        json!([{"type":"message","role":"user",
            "content":[{"type":"input_text","text":"check access"}]}])
    );
    let offered = sent["tools"].as_array().unwrap().len();
    reply(req, 200, text("still restricted"));
    terminal.wait("still restricted");
    terminal.wait_for("shortcuts", "esc to interrupt");
    terminal.finish();
    let grant = home.join("bash-grants").try_exists().unwrap();
    let dir = session(&f);
    let sid = dir.file_name().unwrap().to_str().unwrap();
    let info = || f.read(&format!("sessions/{sid}/session.json"));
    let saved = info();
    assert_eq!(saved["agent"], false);
    let journal = || fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
    let log = journal();
    let successes = log
        .lines()
        .map(|line| serde_json::from_str::<Value>(line).unwrap())
        .filter(|e| e["type"] == "sigil_graph" && e["exit"] == "success")
        .count();
    assert_eq!((denied, offered, grant, successes), (1, 0, false, 1));

    // A rejected load must not replay history or reserve the editor's server name.
    let mut peer = Peer::start(f.cmd(&["acp", "--program", PROGRAM]));
    let load = |servers: Value| json!({"sessionId":sid,"cwd":home,"mcpServers":servers});
    let server = json!({"name":"editor","type":"http","url":f.base,"headers":[]});
    peer.send(2, "session/load", load(json!([server])));
    let rejected = peer.until(2)["error"]["code"] == -32602;
    let leaked = peer.events.len();
    let binding = dir.join(".state/acp-mcp.json").try_exists().unwrap();
    assert_eq!((rejected, leaked, binding), (true, 0, false));
    assert_eq!(info(), saved);
    assert_eq!(journal(), log);

    // Change only mcpServers to rule out a bad session ID, cwd, or profile.
    peer.send(3, "session/load", load(json!([])));
    assert_eq!(peer.until(3)["result"], json!({}));
    let replayed = peer.events.len();
    assert_eq!(replayed, 2);
    assert_eq!(peer.events[0]["content"]["text"], "check access");
    assert_eq!(peer.events[1]["content"]["text"], "still restricted");
    assert_eq!(info()["acp_mcp_names"], json!([]));
    drop(peer);
    assert!(f.server.try_recv().unwrap().is_none());

    let row = [
        denied,
        offered,
        usize::from(grant),
        successes,
        usize::from(rejected),
        leaked,
        usize::from(binding),
        replayed,
    ];
    receipts::observe("sigilAuthority.json", &[row]);
}
