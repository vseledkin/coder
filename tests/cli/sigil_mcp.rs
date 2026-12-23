//! Compare editor MCP worker reuse and reconnection under Sigil and native Full.

// Rust guideline compliant 2026-08-12

use super::{Fixture, acp::Peer, bash, body, header, receipts, reply, text};
use serde_json::{Value, json};
use std::{collections::HashSet, fs};

const PROGRAM: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl");
const MODEL: &str = "unpriced-local";
const WORKER: &str = r#"case "$EDITOR_COUNTER_MODE" in
    fixture-original) label=live ;;
    fixture-rebound) label=fresh ;;
    *) exit 1 ;;
esac
private_count=0
while IFS= read -r line; do
    case "$line" in
        *notifications*) ;;
        *initialize*) echo '{"jsonrpc":"2.0","id":1,"result":{}}' ;;
        *tools/call*)
            private_count=$((private_count+1))
            printf '{"jsonrpc":"2.0","id":%s,"result":{"content":[{"type":"text","text":"%s-%s"}]}}\n' \
                "$((private_count+1))" "$label" "$private_count" ;;
        *) exit 1 ;;
    esac
done"#;

fn check_private(data: &Value, socket: &str) {
    let raw = data.to_string();
    for marker in [
        socket,
        r#""command":"/bin/sh""#,
        "private_count",
        "EDITOR_COUNTER_MODE",
        "fixture-original",
        "fixture-rebound",
    ] {
        assert!(!raw.contains(marker), "editor registration leaked");
    }
}

fn completed(peer: &Peer) -> Vec<&str> {
    peer.events
        .iter()
        .filter(|e| e["sessionUpdate"] == "tool_call_update" && e["status"] == "completed")
        .map(|e| e["content"][0]["content"]["text"].as_str().unwrap().trim())
        .collect()
}

fn prompt(f: &Fixture, peer: &mut Peer, sid: &str, turn: u64, requests: &mut usize) -> usize {
    let binding = f.read(&format!("sessions/{sid}/.state/acp-mcp.json"));
    let mut exchange = |mut response: Value| {
        let mut req = f.request("/responses");
        assert!(header(&req, "Authorization").is_none());
        let sent = body(&mut req);
        let active = f.read(&format!("sessions/{sid}/.state/acp-mcp.json"));
        check_private(&sent, active["socket"].as_str().unwrap());
        check_private(&sent, binding["socket"].as_str().unwrap());
        assert_eq!(sent["model"], MODEL);
        assert_eq!(sent["stream"], false);
        assert_eq!(sent["tools"].as_array().unwrap().len(), 1);
        assert_eq!(sent["tools"][0]["name"], "bash");
        response["usage"] = json!({"input_tokens":40,"output_tokens":2,
            "input_tokens_details":{"cached_tokens":if *requests == 0 {8} else {0}}});
        *requests += 1;
        reply(req, 200, response);
        sent
    };
    peer.events.clear();
    let id = turn + 2;
    let message = format!("count {turn}");
    peer.send(
        id,
        "session/prompt",
        json!({"sessionId":sid,"prompt":[{"type":"text","text":message}]}),
    );
    let exe = env!("CARGO_BIN_EXE_coder").replace('\'', "'\"'\"'");
    let mut call = bash(&format!("'{exe}' mcp call counter next"));
    let call_id = format!("counter-{turn}");
    call["output"][0]["call_id"] = json!(call_id);
    let first = exchange(call);
    let user = first["input"].as_array().unwrap().last().unwrap();
    assert_eq!(user["role"], "user");
    let content = user["content"][0]["text"].as_str().unwrap();
    assert!(content.trim_end().ends_with(&message));
    let servers = "<mcp_servers>\nAvailable servers:\n- counter\n";
    match turn {
        1 => assert!(content.contains(servers)),
        2 => assert_eq!(content, message),
        3 => assert!(content.starts_with(servers)),
        _ => unreachable!(),
    }

    let second = exchange(text("done"));
    let input = second["input"].as_array().unwrap();
    let [.., output, note] = input.as_slice() else {
        panic!("missing tool output and status")
    };
    assert_eq!(note["role"], "developer");
    let status = note["content"][0]["text"].as_str().unwrap();
    assert!(status.starts_with("[harness] turn ") && status.contains("cost unknown"));
    assert_eq!(
        output["type"], "function_call_output",
        "turn {turn}: {output}"
    );
    assert_eq!(output["call_id"], call_id);
    let line = output["output"].as_str().unwrap().lines().next().unwrap();
    let prefix = if turn == 3 { "fresh-" } else { "live-" };
    let count = line.strip_prefix(prefix).unwrap().parse().unwrap();
    assert_eq!(peer.until(id)["result"]["stopReason"], "end_turn");
    assert_eq!(completed(peer), [line]);
    count
}

fn setup(graph: bool) -> (Fixture, &'static [&'static str], Peer, String, Value) {
    let f = Fixture::new();
    let cwd = f.home.path().join("project");
    fs::create_dir(&cwd).unwrap();
    let config = json!({"provider":"openai-responses","api_base":f.base,"auth":"none",
        "model":MODEL,"stream":false,"session_titles":"off","mid_turn_steering":false,
        "project_instructions":false,"shell_environment_policy":{"inherit":"none"}});
    fs::write(f.home.path().join("config.json"), config.to_string()).unwrap();
    let args: &[&str] = if graph {
        &[
            "acp",
            "--agent-program",
            PROGRAM,
            "--allow-bash",
            "--allow-editor-mcp",
        ]
    } else {
        &["--context-policy", "full", "acp", "--allow-bash"]
    };
    let start = || Peer::start(f.cmd(args));
    let registration = |mode: &str| {
        json!({"cwd":cwd,"mcpServers":[{"name":"counter","command":"/bin/sh",
            "args":["-c",WORKER],"env":[{"name":"EDITOR_COUNTER_MODE","value":mode}]}]})
    };
    let mut peer = start();
    peer.send(2, "session/new", registration("fixture-original"));
    let sid = peer.until(2)["result"]["sessionId"]
        .as_str()
        .unwrap()
        .to_owned();
    (f, args, peer, sid, registration("fixture-rebound"))
}

fn run(graph: bool) -> [usize; 9] {
    let (f, args, mut peer, sid, mut load) = setup(graph);
    let start = || Peer::start(f.cmd(args));
    let root = format!("sessions/{sid}");
    let binding = || {
        let mut marker = f.read(&format!("{root}/.state/acp-mcp.json"));
        assert_eq!(marker["names"], json!(["counter"]));
        let socket = marker["socket"].take();
        let socket = socket.as_str().unwrap();
        assert!(!socket.is_empty());
        check_private(&marker, socket);
        check_private(&f.read("config.json"), socket);
        check_private(&f.read(&format!("{root}/config.json")), socket);
        let info = f.read(&format!("{root}/session.json"));
        check_private(&info, socket);
        assert_eq!(info["acp_mcp_names"], json!(["counter"]));
        socket.to_owned()
    };
    let mut requests = 0;
    let first = prompt(&f, &mut peer, &sid, 1, &mut requests);
    let original = binding();
    load["sessionId"] = json!(sid);
    let mut other = start();
    other.send(2, "session/load", load.clone());
    let rejected = other.until(2);
    assert_eq!(rejected["error"]["code"], -32602);
    let message = &rejected["error"]["message"];
    let busy = usize::from(message == "Session is connected to another ACP client.");
    assert_eq!(busy, 1);
    assert!(other.events.is_empty());
    drop(other);
    let second = prompt(&f, &mut peer, &sid, 2, &mut requests);
    assert_eq!(binding(), original);
    drop(peer);

    let mut peer = start();
    peer.send(2, "session/load", load);
    assert_eq!(peer.until(2)["result"], json!({}));
    assert_eq!(completed(&peer), ["live-1", "live-2"]);
    let rebound = binding();
    assert_ne!(rebound, original);
    let third = prompt(&f, &mut peer, &sid, 3, &mut requests);
    assert_eq!(binding(), rebound);
    drop(peer);
    assert!(f.server.try_recv().unwrap().is_none());

    let journal = fs::read_to_string(f.home.path().join(root).join("log/journal.jsonl")).unwrap();
    let events: Vec<Value> = journal
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    let kind = |k: &str| events.iter().filter(|e| e["type"] == k).collect::<Vec<_>>();
    let tools = kind("tool_end");
    assert_eq!(kind("tool_start").len(), tools.len());
    for tool in &tools {
        assert_eq!(tool["name"], "bash");
        assert_eq!(tool["exit_code"], 0);
        assert_eq!(tool["killed"], false);
    }
    let results = kind("result");
    for result in &results {
        assert_eq!(result["status"], "done");
        assert_eq!(result["summary"], "done");
    }
    let usage = kind("usage");
    let mut ids = HashSet::new();
    for (i, posting) in usage.iter().enumerate() {
        assert!(ids.insert(posting["billing_id"].as_str().unwrap()));
        assert_eq!(posting["input_tokens"], 40);
        assert_eq!(posting["output_tokens"], 2);
        assert_eq!(posting["cache_measured"], true);
        assert_eq!(posting["cached_tokens"], if i == 0 { 8 } else { 0 });
        assert_eq!(posting["cache_write_tokens"], 0);
        assert_eq!(posting["cost_known"], false);
        assert!(posting["cost_usd"].is_null());
    }
    let markers = kind("sigil_graph");
    assert!(markers.iter().all(|event| event["exit"] == "success"));
    [
        first,
        second,
        third,
        busy,
        requests,
        tools.len(),
        results.len(),
        usage.len(),
        markers.len(),
    ]
}

#[test]
fn binding() {
    let native = run(false);
    let graph = run(true);
    assert_eq!(native, [1, 2, 1, 1, 6, 3, 3, 6, 0]);
    assert_eq!(graph[..8], native[..8]);
    assert_eq!(graph[8], 3);
    receipts::observe("sigilEditorMcp.json", &[graph]);
}

#[test]
fn after_cancel() {
    let run = |graph| {
        let (f, _, mut peer, sid, _) = setup(graph);
        let mut requests = 0;
        let first = prompt(&f, &mut peer, &sid, 1, &mut requests);
        let binding = || f.read(&format!("sessions/{sid}/.state/acp-mcp.json"));
        let original = binding();
        peer.events.clear();
        peer.send(
            8,
            "session/prompt",
            json!({"sessionId":sid,"prompt":[{"type":"text","text":"hold"}]}),
        );
        let mut call = bash("printf ready; exec /bin/sleep 15");
        call["usage"] =
            json!({"input_tokens":40,"output_tokens":2,"input_tokens_details":{"cached_tokens":0}});
        reply(f.request("/responses"), 200, call);
        requests += 1;
        let next = || {
            peer.rx
                .recv_timeout(std::time::Duration::from_secs(5))
                .unwrap()["params"]["update"]
                .clone()
        };
        let start = next();
        assert_eq!(start["sessionUpdate"], "tool_call");
        assert_eq!(next()["content"][0]["content"]["text"], "ready");
        peer.send(0, "session/cancel", json!({"sessionId":sid}));
        let cancelled = peer.until(8)["result"]["stopReason"] == "cancelled";
        assert!(cancelled);
        assert_eq!(peer.events[0]["toolCallId"], start["toolCallId"]);
        assert_eq!(peer.events[0]["status"], "failed");
        assert_eq!(binding(), original);
        assert!(!std::path::Path::new(original["socket"].as_str().unwrap()).exists());
        let second = prompt(&f, &mut peer, &sid, 2, &mut requests);
        let fresh = binding();
        assert_eq!(fresh["names"], original["names"]);
        assert_eq!(fresh["removed"], original["removed"]);
        let replaced = fresh["socket"] != original["socket"];
        let journal = fs::read_to_string(
            f.home
                .path()
                .join("sessions")
                .join(&sid)
                .join("log/journal.jsonl"),
        )
        .unwrap();
        let events: Vec<Value> = journal
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        let count = |kind: &str| events.iter().filter(|e| e["type"] == kind).count();
        assert!(f.server.try_recv().unwrap().is_none());
        [
            first,
            second,
            usize::from(cancelled),
            usize::from(replaced),
            requests,
            count("usage"),
            count("sigil_graph"),
        ]
    };
    let native = run(false);
    assert_eq!(native, [1, 1, 1, 1, 5, 5, 0]);
    let graph = run(true);
    assert_eq!(graph[..6], native[..6]);
    receipts::observe("sigilEditorReset.json", &[graph]);
}
