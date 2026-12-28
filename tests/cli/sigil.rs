//! Check that persistent graph execution is explicit and cannot grant tools.

// Rust guideline compliant 2026-08-12

use super::{Fixture, bash, body, receipts, reply, runtime::session, text};
use serde_json::{Value, json};
use std::{fs, time::Duration};
use wait_timeout::ChildExt;

const GRAPH: &str = include_str!("../../benchmarks/sigil/coder.sgl");

#[test]
fn session_admission() {
    let f = Fixture::new();
    let home = f.home.path();
    fs::write(home.join("graph.sgl"), GRAPH).unwrap();
    // Even a valid graph cannot silently change a reviewed session controller.
    fs::write(
        home.join("other.sgl"),
        GRAPH.replace(
            "when finish.consecutive_empty < 3",
            "when finish.consecutive_empty < 4",
        ),
    )
    .unwrap();
    fs::write(
        home.join("config.json"),
        json!({"api_base": f.base}).to_string(),
    )
    .unwrap();
    let mut rows = vec![];
    for args in [
        &["--session-program", "other.sgl"][..],
        &["--session-program", "graph.sgl", "--allow-bash"],
        &[
            "--session-program",
            "graph.sgl",
            "--context-policy",
            "rolling",
        ],
        &["--session-program", "graph.sgl", "--max-turns", "65537"],
        &["acp", "--program", "other.sgl"],
        &["acp", "--program", "graph.sgl", "--allow-bash"],
        &["--allow-bash", "acp", "--program", "graph.sgl"],
        &["--session-program", "graph.sgl", "acp"],
        &["--program", "graph.sgl", "--session-program", "graph.sgl"],
    ] {
        let out = f.cmd(args).output().unwrap();
        let rejected = !out.status.success() && out.stdout.is_empty();
        let session = home.join("sessions").exists();
        let sent = f.server.try_recv().unwrap().is_some();
        assert!(rejected && !session && !sent, "bad admission for {args:?}");
        rows.push([u64::from(rejected), session.into(), sent.into()]);
    }
    // Non-CLI policies must be checked before a session, hook or prompt exists.
    // The console may have created an empty sessions root during startup.
    let mut record = |rejected: bool| {
        let opened = home
            .join("sessions")
            .read_dir()
            .is_ok_and(|mut entries| entries.next().is_some());
        let sent = f.server.try_recv().unwrap().is_some();
        assert!(
            rejected && !opened && !sent,
            "rejected={rejected}, opened={opened}, sent={sent}"
        );
        rows.push([u64::from(rejected), opened.into(), sent.into()]);
    };
    for (provider, policy) in [("openai-responses", "rolling"), ("anthropic", "full")] {
        fs::write(
            home.join("config.json"),
            json!({"api_base":f.base, "auth":"none", "provider":provider, "context_policy":policy})
                .to_string(),
        )
        .unwrap();
        let out = f
            .cmd(&[
                "--session-program",
                "graph.sgl",
                "-p",
                "denied",
                "--timeout-s",
                "2",
            ])
            .output()
            .unwrap();
        record(
            !out.status.success()
                && String::from_utf8_lossy(&out.stderr).contains("Sigil sessions require"),
        );
        let mut peer = super::acp::Peer::start(f.cmd(&["acp", "--program", "graph.sgl"]));
        peer.send(2, "session/new", json!({"cwd":home,"mcpServers":[]}));
        record(peer.until(2)["error"]["code"] == -32602 && peer.events.is_empty());
    }
    fs::write(
        home.join("config.json"),
        json!({"api_base":f.base, "auth":"none"}).to_string(),
    )
    .unwrap();
    let mut peer = super::acp::Peer::start(f.cmd(&["acp", "--program", "graph.sgl"]));
    peer.send(2,"session/new",json!({"cwd":home,"mcpServers":[{"name":"test","command":"/bin/false","args":[],"env":[]}]}));
    record(peer.until(2)["error"]["code"] == -32602 && peer.events.is_empty());
    receipts::observe("sigilAdmission.json", &rows);
}

fn print_case(graph: bool, replies: &[&str], limit: &str) -> (Vec<Value>, Vec<u64>) {
    let f = Fixture::new();
    fs::write(f.home.path().join("graph.sgl"), GRAPH).unwrap();
    let mut cmd = f.cmd(&[
        "--api-base",
        &f.base,
        "--model",
        "local",
        "-p",
        "test",
        "--max-turns",
        limit,
        "--timeout-s",
        "10",
    ]);
    if graph {
        cmd.args(["--session-program", "graph.sgl"]);
    } else {
        cmd.args(["--context-policy", "full"]);
    }
    let mut child = cmd.spawn().unwrap();
    let mut requests = vec![];
    let mut key = None;
    for response in replies {
        let mut req = f.request("/responses");
        let mut data = body(&mut req);
        assert_eq!(data["tools"], json!([]));
        let id = data["prompt_cache_key"].as_str().unwrap().to_owned();
        assert_eq!(key.get_or_insert_with(|| id.clone()), &id);
        data["prompt_cache_key"] = json!("SESSION");
        requests.push(data);
        let mut answer = if response.is_empty() {
            json!({"status":"completed","output":[]})
        } else {
            text(response)
        };
        answer["usage"] =
            json!({"input_tokens":40,"input_tokens_details":{"cached_tokens":8},"output_tokens":2});
        reply(req, 200, answer);
    }
    if child
        .wait_timeout(Duration::from_secs(12))
        .unwrap()
        .is_none()
    {
        let _ = child.kill();
        let _ = child.wait();
        panic!("print mode did not exit");
    }
    let out = child.wait_with_output().unwrap();
    let dir = session(&f);
    let log = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
    let events: Vec<Value> = log
        .lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect();
    let graphs: Vec<_> = events
        .iter()
        .filter(|e| e["type"] == "sigil_graph")
        .collect();
    assert_eq!(graphs.len(), usize::from(graph));
    let result = events.iter().find(|e| e["type"] == "result").unwrap();
    let (status, exit) = match result["status"].as_str().unwrap() {
        "done" => {
            assert_eq!(out.stdout, b"answer\n");
            (0, "success")
        }
        "error" => {
            assert!(
                result["summary"]
                    .as_str()
                    .unwrap()
                    .contains("3 consecutive")
            );
            (1, "EmptyReply")
        }
        "stopped_max_turns" => (2, "TurnLimit"),
        _ => panic!("unexpected print status"),
    };
    if graph {
        assert_eq!(graphs[0]["exit"], exit);
    }
    assert_eq!(out.status.success(), status == 0);
    let calls = result["usage"]["model_calls"].as_u64().unwrap();
    assert_eq!(result["usage"]["input_tokens"], 40 * calls);
    assert_eq!(result["usage"]["cache_write_tokens"], 0);
    assert_eq!(result["usage"]["cached_tokens"], 8 * calls);
    assert_eq!(result["usage"]["output_tokens"], 2 * calls);
    assert_eq!(result["usage"]["cost_known"], false);
    assert!(f.server.try_recv().unwrap().is_none());
    let row = vec![status, requests.len() as u64, calls, graphs.len() as u64];
    (requests, row)
}

#[test]
fn print_turns() {
    let mut rows = vec![];
    for (script, limit) in [
        (&["answer"][..], "1"),
        (&["", "", "answer"], "3"),
        (&["", ""], "2"),
        (&["", "", ""], "3"),
    ] {
        let (native, control) = print_case(false, script, limit);
        let (graph, row) = print_case(true, script, limit);
        assert_eq!(native, graph);
        assert_eq!(control[..3], row[..3]);
        rows.push(row);
    }
    receipts::observe("sigilPrint.json", &rows);
}

#[test]
fn unsolicited_tool_never_runs() {
    let f = Fixture::new();
    fs::write(f.home.path().join("graph.sgl"), GRAPH).unwrap();
    let child = f.task(&["--session-program", "graph.sgl", "--max-turns", "1"]);
    let mut req = f.request("/responses");
    assert_eq!(body(&mut req)["tools"], json!([]));
    let mut response = bash("touch forbidden");
    response["usage"] =
        json!({"input_tokens":40,"input_tokens_details":{"cached_tokens":0},"output_tokens":2});
    reply(req, 200, response);
    let out = child.wait_with_output().unwrap();
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("Unexpected tool call"));
    assert!(!f.home.path().join("forbidden").exists());
    let log = fs::read_to_string(session(&f).join("log/journal.jsonl")).unwrap();
    let events: Vec<Value> = log
        .lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect();
    let count = |kind: &str| events.iter().filter(|e| e["type"] == kind).count();
    assert_eq!(count("tool_start"), 0);
    assert_eq!(count("usage"), 1);
    assert!(
        events
            .iter()
            .any(|e| e["type"] == "sigil_graph" && e["exit"] == "InvalidReply")
    );
}
