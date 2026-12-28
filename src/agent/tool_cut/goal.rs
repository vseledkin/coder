//! Interrupt a goal update around the metadata commit and journal repair.

// Rust guideline compliant 2026-08-12

use super::{CUT, Cut, Host, META, MISSING, PENDING, Process, events, journal, read};
use clap::Parser;
use serde_json::{Value, json};
use std::{
    env, fs,
    io::Write,
    path::Path,
    process::{Command, ExitCode, Stdio},
    time::Duration,
};
use tiny_http::{Header, Response, Server};
use wait_timeout::ChildExt;

const CHILD: &str = "CODER_TEST_GOAL_CUT";
const GRAPH: &str = "CODER_TEST_GOAL_GRAPH";
const ARGS: [&str; 3] = [
    "--exact",
    "agent::tool_cut::goal::goal_recovery",
    "--nocapture",
];

// A zero cut is a normal local status check. A second interruption can
// occur while repairing the receipt, before the transcript is merged.
fn run(root: &Path, server: &Server, graph: bool, cut: u8) {
    let resume = cut == 0 || cut == Cut::ReceiptCleared as u8;
    let mut child = Process(
        Command::new(env::current_exe().unwrap())
            .args(ARGS)
            .current_dir(root)
            .env_clear()
            .env("PATH", "/usr/bin:/bin")
            .env("HOME", root)
            .env("CODER_HOME", root)
            .env(CHILD, cut.to_string())
            .env(GRAPH, graph.to_string())
            .stdin(Stdio::piped())
            .stdout(Stdio::null())
            .spawn()
            .unwrap(),
    );
    let input = if resume {
        "/goal"
    } else {
        "/goal --budget 100 check the receipt"
    };
    writeln!(child.0.stdin.take().unwrap(), "{input}").unwrap();
    if !resume {
        let mut req = server
            .recv_timeout(Duration::from_secs(10))
            .unwrap()
            .expect("missing goal request");
        assert_eq!(req.url(), "/responses");
        let body: Value = serde_json::from_reader(req.as_reader()).unwrap();
        assert_eq!(body["tools"][1]["name"], "update_goal");
        let reply = json!({"status":"completed", "output":[{"type":"function_call", "name":"update_goal",
            "call_id":"finish", "arguments":json!({"status":"complete"}).to_string()}],
            "usage":{"input_tokens":100,"input_tokens_details":{"cached_tokens":80,"cache_write_tokens":5},"output_tokens":7}});
        req.respond(
            Response::from_string(reply.to_string())
                .with_header(Header::from_bytes("Content-Type", "application/json").unwrap()),
        )
        .unwrap();
    }
    let exit = child
        .0
        .wait_timeout(Duration::from_secs(10))
        .unwrap()
        .expect("goal child timed out");
    assert_eq!(
        exit.code(),
        Some(if cut == 0 { 0 } else { 80 + i32::from(cut) })
    );
    assert!(
        server.try_recv().unwrap().is_none(),
        "unexpected continuation"
    );
}

fn observe(graph: bool, cut: Cut) -> Vec<usize> {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let server = Server::http("127.0.0.1:0").unwrap();
    let settings = json!({"provider":"openai-responses", "api_base":format!("http://{}",server.server_addr()),
        "auth":"none", "model":"local", "stream":false, "session_titles":"off", "project_instructions":false});
    fs::write(root.join("config.json"), settings.to_string()).unwrap();
    if graph {
        fs::write(
            root.join("coder.sgl"),
            include_str!("../../../benchmarks/sigil/coder.sgl"),
        )
        .unwrap();
    }
    let cut = cut as u8;
    run(root, &server, graph, cut);
    let path = Host::NativePrint.directory(root);
    let session = read(&path.join(META))["session_id"].clone();
    assert!(session.as_str().is_some_and(|s| !s.is_empty()));
    let pending = read(&path.join(PENDING));
    assert_eq!(pending["tail"][0]["call_id"], "finish");
    assert_eq!(pending["tail"][1]["call_id"], "finish");
    if cut != Cut::Reserved as u8 {
        let preview: Value =
            serde_json::from_str(pending["tail"][1]["output"].as_str().unwrap()).unwrap();
        assert_eq!(preview["status"], "complete");
        assert_eq!(preview["tokens_used"], 27);
    }
    let stamp = &pending["stamp"];
    assert!(stamp["id"].as_str().is_some_and(|s| !s.is_empty()));
    let mut row = vec![usize::from(graph), usize::from(cut)];
    let snapshot = || {
        let meta = read(&path.join(META));
        assert_eq!(meta["session_id"], session);
        let log = journal(&path);
        let usage = events(&log, "usage");
        assert_eq!(
            events(&log, "tool_start").len(),
            usize::from(cut != Cut::Reserved as u8)
        );
        for entry in &usage {
            assert_eq!(entry["billing_id"], stamp["id"]);
            assert_eq!(entry["ts"], stamp["ts"]);
            assert_eq!(entry["cached_tokens"], 80);
            assert_eq!(entry["cost_known"], false);
        }
        let goal = &meta["thread_goal"];
        assert_eq!(goal["objective"], "check the receipt");
        let status = match goal["status"].as_str().unwrap() {
            "active" => 0,
            "paused" => 1,
            "complete" => 2,
            other => panic!("Unexpected goal state: {other}"),
        };
        let receipt = &meta["billing_receipt"];
        if !receipt.is_null() {
            assert_eq!(receipt["billing_id"], stamp["id"]);
        }
        [
            meta["model_calls"].as_u64().unwrap() as usize,
            goal["tokens_used"].as_u64().unwrap() as usize,
            status,
            usize::from(meta["last_billing_id"] == stamp["id"]),
            usize::from(!receipt.is_null()),
            usage.len(),
            usize::from(meta["generation"] != pending["generation"]),
            usize::from(path.join(PENDING).try_exists().unwrap()),
            events(&log, "recovery").len(),
        ]
    };
    row.extend(snapshot());
    if cut == Cut::Debited as u8 {
        run(root, &server, graph, Cut::ReceiptCleared as u8);
        row.extend(snapshot());
    }
    for _ in 0..2 {
        run(root, &server, graph, 0);
        let current = snapshot();
        let [calls, units, _, _, _, entries, ..] = current;
        assert_eq!(calls, 1, "exactly one model call");
        assert_eq!(units, 27, "exactly one goal charge");
        assert_eq!(entries, 1, "exactly one usage entry");
        row.extend(current);
        let transcript = read(&path.join("transcript.json"));
        let results: Vec<_> = transcript["items"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|item| item["type"] == "function_call_output")
            .collect();
        assert_eq!(results.len(), 1);
        assert_eq!(results[0], &pending["tail"][1]);
        row.push(usize::from(results[0]["output"] == MISSING));
    }
    row
}

#[test]
fn goal_recovery() {
    if let Ok(value) = env::var(CHILD) {
        assert!(
            env::args_os()
                .skip(1)
                .eq(ARGS.map(std::ffi::OsString::from))
        );
        let cut: u8 = value.parse().unwrap();
        let mut args = vec!["coder", "--plain", "--timeout-s", "5"];
        if env::var(GRAPH).unwrap() == "true" {
            args.extend(["--session-program", "coder.sgl"]);
        }
        if cut == 0 || cut == Cut::ReceiptCleared as u8 {
            args.push("--continue");
        }
        CUT.set(cut);
        assert_eq!(
            crate::dispatch(crate::Cli::try_parse_from(args).unwrap()).unwrap(),
            ExitCode::SUCCESS
        );
        assert_eq!(cut, 0, "missed goal interruption");
        return;
    }
    let mut rows = Vec::new();
    for graph in [false, true] {
        for cut in [
            Cut::Reserved,
            Cut::Recorded,
            Cut::Debited,
            Cut::Posted,
            Cut::Merged,
        ] {
            rows.push(observe(graph, cut));
        }
    }
    crate::receipts::observe("goalRecovery.json", &rows);
}
