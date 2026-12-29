//! Interrupt a goal update around the metadata commit and journal repair.

// Rust guideline compliant 2026-08-12

mod checkpoint;
mod dirty;
mod missing;
pub(super) mod mixed;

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

const CHILD: &str = "CODER_TEST_GOAL_CUT";
const CAPPED: &str = "CODER_TEST_GOAL_CAP";
const GRAPH: &str = "CODER_TEST_GOAL_GRAPH";
const ARGS: [&str; 3] = [
    "--exact",
    "agent::tool_cut::goal::goal_recovery",
    "--nocapture",
];

// A zero cut is a normal local status check. A second interruption can
// occur while repairing the receipt, before the transcript is merged.
fn run(root: &Path, server: &Server, graph: bool, cut: u8) {
    invoke(root, server, graph, cut, None);
}

// Some requests an explicit resume, with or without a spending limit.
fn invoke(root: &Path, server: &Server, graph: bool, cut: u8, capped: Option<bool>) {
    let resume = cut == 0 || cut == Cut::ReceiptCleared as u8;
    let sent = exchange(root, server, graph, cut, capped, false);
    assert_eq!(sent, !resume || capped == Some(false));
}

// Serve any admitted request; a cap alone does not determine admission.
fn exchange(
    root: &Path,
    server: &Server,
    graph: bool,
    cut: u8,
    capped: Option<bool>,
    priced_start: bool,
) -> bool {
    exchange_output(root, server, graph, cut, capped, priced_start, 7)
}

fn exchange_output(
    root: &Path,
    server: &Server,
    graph: bool,
    cut: u8,
    capped: Option<bool>,
    priced_start: bool,
    output_tokens: u64,
) -> bool {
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
            .env(CAPPED, capped.unwrap_or(false).to_string())
            .env(GRAPH, graph.to_string())
            .stdin(Stdio::piped())
            .stdout(Stdio::null())
            .spawn()
            .unwrap(),
    );
    let input = if capped.is_some() {
        "/goal resume"
    } else if resume {
        "/goal"
    } else {
        "/goal --budget 100 check the receipt"
    };
    writeln!(child.0.stdin.take().unwrap(), "{input}").unwrap();
    let start = std::time::Instant::now();
    let mut sent = false;
    let exit = loop {
        if let Some(exit) = child.0.try_wait().unwrap() {
            break exit;
        }
        assert!(
            start.elapsed() < Duration::from_secs(10),
            "goal child timed out"
        );
        let Some(mut req) = server.recv_timeout(Duration::from_millis(10)).unwrap() else {
            continue;
        };
        assert!(!sent, "unexpected continuation");
        sent = true;
        assert_eq!(req.method(), &tiny_http::Method::Post);
        assert_eq!(req.url(), "/responses");
        let body: Value = serde_json::from_reader(req.as_reader()).unwrap();
        assert_eq!(body["tools"][1]["name"], "update_goal");
        let meta = read(&Host::NativePrint.directory(root).join(META));
        assert_eq!(body["prompt_cache_key"], meta["session_id"]);
        let header = req
            .headers()
            .iter()
            .find(|h| h.field.equiv("session_id"))
            .unwrap();
        let session = uuid::Uuid::parse_str(header.value.as_str()).unwrap();
        assert_eq!(meta["session_id"], session.simple().to_string());
        let mut reply = json!({"status":"completed", "output":[{"type":"function_call", "name":"update_goal",
            "call_id":"finish", "arguments":json!({"status":"complete"}).to_string()}],
            "usage":{"input_tokens":100,"input_tokens_details":{"cached_tokens":80,"cache_write_tokens":5},"output_tokens":output_tokens}});
        if capped.is_some() || priced_start {
            if capped.is_some() {
                let calls = meta["model_calls"].as_u64().unwrap();
                let prompt = body["input"].as_array().unwrap().last().unwrap();
                assert_eq!(prompt["role"], "user");
                let (remaining, id) = match (calls, capped) {
                    (1, _) => (73, "next"),
                    (2, Some(true)) => (46, "again"),
                    _ => panic!("unexpected resume after {calls} charges"),
                };
                assert!(
                    prompt["content"][0]["text"]
                        .as_str()
                        .unwrap()
                        .ends_with(&format!("remaining: {remaining}."))
                );
                reply["output"][0]["call_id"] = json!(id);
            }
            reply["output"][0]["arguments"] = json!(json!({"status":"paused"}).to_string());
            reply["usage"]["cost_usd"] = json!(if priced_start { 0.01 } else { 0.02 });
        }
        req.respond(
            Response::from_string(reply.to_string())
                .with_header(Header::from_bytes("Content-Type", "application/json").unwrap()),
        )
        .unwrap();
    };
    assert_eq!(
        exit.code(),
        Some(if cut == 0 { 0 } else { 80 + i32::from(cut) })
    );
    assert!(
        server.try_recv().unwrap().is_none(),
        "unexpected continuation"
    );
    sent
}

fn observe(graph: bool, cut: Cut) -> Vec<usize> {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let server = Server::http("127.0.0.1:0").unwrap();
    configure(root, &server, graph);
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
        if env::var(CAPPED).unwrap() == "true" {
            args.extend(["--max-cost-usd", "1.00"]);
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

fn configure(root: &Path, server: &Server, graph: bool) {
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
}

// Reopening cannot turn a priced subtotal into a known lifetime total.
fn handoff_snapshot(path: &Path, first: &Value) -> Vec<usize> {
    let meta = read(&path.join(META));
    let log = journal(path);
    let usage = events(&log, "usage");
    assert_eq!(usage[0]["billing_id"], first["id"]);
    assert_eq!(usage[0]["ts"], first["ts"]);
    assert_eq!(usage[0]["cost_known"], false);
    assert_eq!(meta["thread_goal"]["status"], "paused");
    assert!(!path.join(PENDING).try_exists().unwrap());
    if usage.len() == 2 {
        assert_ne!(usage[1]["billing_id"], first["id"]);
        assert_eq!(usage[1]["cost_known"], true);
        assert_eq!(usage[1]["cost_usd"], 0.02);
    }
    vec![
        meta["model_calls"].as_u64().unwrap() as usize,
        meta["thread_goal"]["tokens_used"].as_u64().unwrap() as usize,
        usage.len(),
        usize::from(meta["cost_known"].as_bool().unwrap()),
        (meta["cost_usd"].as_f64().unwrap() * 100.0).round() as usize,
    ]
}

#[test]
fn goal_handoff() {
    let mut rows = Vec::new();
    for graph in [false, true] {
        for cut in [Cut::Reserved, Cut::Recorded] {
            let tmp = tempfile::tempdir().unwrap();
            let root = tmp.path();
            let server = Server::http("127.0.0.1:0").unwrap();
            configure(root, &server, graph);
            let code = cut as u8;
            run(root, &server, graph, code);
            let path = Host::NativePrint.directory(root);
            let stamp = read(&path.join(PENDING))["stamp"].clone();
            assert!(stamp["id"].as_str().is_some_and(|s| !s.is_empty()));
            run(root, &server, graph, 0);
            let mut row = vec![usize::from(graph), usize::from(code)];
            row.extend(handoff_snapshot(&path, &stamp));
            for capped in [true, false, true] {
                invoke(root, &server, graph, 0, Some(capped));
                row.extend(handoff_snapshot(&path, &stamp));
            }
            rows.push(row);
        }
    }
    crate::receipts::observe("goalHandoff.json", &rows);
}

struct Owner {
    root: tempfile::TempDir,
    server: Server,
    session: Value,
    stamp: Value,
    priced: bool,
    graph: bool,
}

impl Owner {
    fn interrupt(graph: bool, cut: Cut) -> Self {
        let root = tempfile::tempdir().unwrap();
        let server = Server::http("127.0.0.1:0").unwrap();
        configure(root.path(), &server, graph);
        let priced = matches!(cut, Cut::Debited);
        assert!(exchange(
            root.path(),
            &server,
            graph,
            cut as u8,
            None,
            priced
        ));
        let path = Host::NativePrint.directory(root.path());
        let meta = read(&path.join(META));
        let pending = read(&path.join(PENDING));
        let preview: Value =
            serde_json::from_str(pending["tail"][1]["output"].as_str().unwrap()).unwrap();
        assert_eq!(
            preview["status"],
            if priced { "paused" } else { "complete" }
        );
        assert_eq!(preview["tokens_used"], 27);
        let session = meta["session_id"].clone();
        let stamp = pending["stamp"].clone();
        assert!(session.as_str().is_some_and(|id| !id.is_empty()));
        assert!(stamp["id"].as_str().is_some_and(|id| !id.is_empty()));
        assert!(stamp["ts"].is_number());
        assert!(events(&journal(&path), "usage").is_empty());
        if priced {
            assert_eq!(meta["last_billing_id"], stamp["id"]);
            assert_eq!(meta["billing_receipt"]["billing_id"], stamp["id"]);
            assert_eq!(meta["billing_receipt"]["ts"], stamp["ts"]);
            assert_eq!(meta["billing_receipt"]["cost_usd"], 0.01);
        } else {
            assert!(meta["billing_receipt"].is_null());
            assert_eq!(meta["model_calls"], 0);
            assert!(pending["usage"]["cost_usd"].is_null());
        }
        Self {
            root,
            server,
            session,
            stamp,
            priced,
            graph,
        }
    }

    fn files(&self) -> [Vec<u8>; 2] {
        let path = Host::NativePrint.directory(self.root.path());
        [META, crate::history::files::JOURNAL].map(|file| fs::read(path.join(file)).unwrap())
    }

    fn restart(&self, peer: &Self, capped: Option<bool>) -> bool {
        let before = peer.files();
        let prior = self.files();
        let sent = exchange(self.root.path(), &self.server, self.graph, 0, capped, false);
        assert!(peer.server.try_recv().unwrap().is_none(), "request to peer");
        assert!(before == peer.files(), "peer metadata or journal changed");
        let after = self.files();
        assert!(after[1].starts_with(&prior[1]), "journal rewritten");
        let calls = |bytes: &[u8]| {
            serde_json::from_slice::<Value>(bytes).unwrap()["model_calls"]
                .as_u64()
                .unwrap()
        };
        let expected = if capped.is_some() {
            calls(&prior[0]) + u64::from(sent)
        } else {
            1
        };
        assert_eq!(calls(&after[0]), expected);
        sent
    }

    fn snapshot(&self, ids: &mut std::collections::HashSet<String>) -> [usize; 5] {
        let path = Host::NativePrint.directory(self.root.path());
        let meta = read(&path.join(META));
        assert_eq!(meta["session_id"], self.session);
        assert_eq!(meta["thread_goal"]["status"], "paused");
        assert!(meta["billing_receipt"].is_null());
        assert!(!path.join(PENDING).try_exists().unwrap());
        let log = journal(&path);
        let usage = events(&log, "usage");
        assert_eq!(usage[0]["billing_id"], self.stamp["id"]);
        // The interrupted graph never exits; only admitted resumes finish.
        let exits = events(&log, "sigil_graph");
        assert_eq!(exits.len(), usize::from(self.graph) * (usage.len() - 1));
        assert!(exits.iter().all(|e| e["exit"] == "success"));
        assert_eq!(usage[0]["ts"], self.stamp["ts"]);
        assert_eq!(usage[0]["cost_known"], self.priced);
        assert_eq!(meta["cost_known"], self.priced);
        if self.priced {
            assert_eq!(usage[0]["cost_usd"], 0.01);
        } else {
            assert!(usage[0]["cost_usd"].is_null());
        }
        assert_eq!(meta["last_billing_id"], usage.last().unwrap()["billing_id"]);
        for (index, event) in usage.iter().enumerate() {
            let id = event["billing_id"].as_str().unwrap();
            assert!(
                !id.is_empty() && ids.insert(id.to_owned()),
                "reused billing ID"
            );
            assert_eq!(event["cached_tokens"], 80);
            if index > 0 {
                assert_eq!(event["cost_known"], true);
                assert_eq!(event["cost_usd"], 0.02);
            }
        }
        assert_eq!(meta["model_calls"], usage.len());
        assert_eq!(meta["thread_goal"]["tokens_used"], 27 * usage.len());
        [
            meta["model_calls"].as_u64().unwrap() as usize,
            meta["thread_goal"]["tokens_used"].as_u64().unwrap() as usize,
            usage.len(),
            usize::from(meta["cost_known"].as_bool().unwrap()),
            (meta["cost_usd"].as_f64().unwrap() * 100.0).round() as usize,
        ]
    }
}

#[test]
fn restart_isolation() {
    let mut rows = Vec::new();
    for graph in [false, true] {
        let a = Owner::interrupt(graph, Cut::Recorded);
        let interrupted = a.files();
        let b = Owner::interrupt(graph, Cut::Debited);
        assert!(a.server.try_recv().unwrap().is_none());
        assert!(a.files() == interrupted, "interrupting B changed A");
        assert_ne!(a.root.path(), b.root.path());
        assert_ne!(
            a.server.server_addr().to_ip(),
            b.server.server_addr().to_ip()
        );
        assert_ne!(a.session, b.session);
        assert_ne!(a.stamp["id"], b.stamp["id"]);
        assert!(!a.restart(&b, None));
        assert!(!b.restart(&a, None));
        let mut row = vec![usize::from(graph)];
        let mut capture = || {
            let mut ids = std::collections::HashSet::new();
            row.extend(a.snapshot(&mut ids));
            row.extend(b.snapshot(&mut ids));
        };
        capture();
        for (owner, peer, capped, admitted) in [
            (&a, &b, true, false),
            (&b, &a, true, true),
            (&a, &b, false, true),
            (&b, &a, true, true),
            (&a, &b, true, false),
        ] {
            assert_eq!(owner.restart(peer, Some(capped)), admitted);
            capture();
        }
        rows.push(row);
    }
    crate::receipts::observe("restartIsolation.json", &rows);
}

// The provider changes one count, never a file in the interrupted session.
struct PendingImage {
    root: tempfile::TempDir,
    session: Value,
    prefix: Value,
    pending: Value,
}

impl PendingImage {
    fn capture(server: &Server, graph: bool, cut: u8, output: u64) -> Self {
        let root = tempfile::tempdir().unwrap();
        configure(root.path(), server, graph);
        assert!(exchange_output(
            root.path(),
            server,
            graph,
            cut,
            None,
            false,
            output
        ));
        let path = Host::NativePrint.directory(root.path());
        let meta = read(&path.join(META));
        let pending = read(&path.join(PENDING));
        let session = meta["session_id"].clone();
        assert!(session.as_str().is_some_and(|id| !id.is_empty()));
        assert!(
            pending["stamp"]["id"]
                .as_str()
                .is_some_and(|id| !id.is_empty())
        );
        assert!(pending["stamp"]["ts"].is_number());
        assert!(pending["generation"].as_u64().unwrap() > 0);
        assert_eq!(pending["generation"], meta["generation"]);
        assert_eq!(
            pending["usage"],
            json!({
                "input_tokens":100, "output_tokens":output,
                "input_tokens_details":{"cached_tokens":80,"cache_write_tokens":5}
            })
        );
        let billing = &pending["billing"];
        assert_eq!(billing["provider"], crate::config::RESPONSES);
        assert_eq!(billing["model"], "local");
        assert_eq!(billing["auth"], "none");
        assert_eq!(billing["fallback"], true);
        assert_eq!(billing.get("pricing"), Some(&Value::Null));
        assert_eq!(billing.get("window"), meta.get("context_window"));
        assert_eq!(billing.get("input_limit"), meta.get("context_window"));
        let tail = pending["tail"].as_array().unwrap();
        assert_eq!(tail.len(), 2);
        assert_eq!(tail[0]["name"], "update_goal");
        assert_eq!(tail[0]["call_id"], "finish");
        assert_eq!(tail[1]["call_id"], "finish");
        assert_eq!(tail[1]["type"], "function_call_output");
        assert_eq!(pending["bash_calls"], 0);
        assert_eq!(pending["tool_calls"], u64::from(cut != Cut::Reserved as u8));
        if cut == Cut::Reserved as u8 {
            assert_eq!(tail[1]["output"], MISSING);
        } else {
            let preview: Value = serde_json::from_str(tail[1]["output"].as_str().unwrap()).unwrap();
            assert_eq!(preview["status"], "complete");
            assert_eq!(preview["tokens_used"], 20 + output);
        }
        let prefix = read(&path.join("transcript.json"))["items"].clone();
        assert_eq!(prefix.as_array().unwrap().len(), 1);
        assert_eq!(prefix[0]["role"], "user");
        Self {
            root,
            session,
            prefix,
            pending,
        }
    }

    fn snapshot(&self, cut: u8, reopened: bool) -> [u64; 11] {
        let path = Host::NativePrint.directory(self.root.path());
        let meta = read(&path.join(META));
        let log = journal(&path);
        let usage = events(&log, "usage");
        let recoveries = events(&log, "recovery");
        let goal = &meta["thread_goal"];
        let stamp = &self.pending["stamp"];
        let output = self.pending["usage"]["output_tokens"].as_u64().unwrap();
        let debited = cut == Cut::Debited as u8;
        let charged = reopened || debited;
        let receipt = &meta["billing_receipt"];
        let matched = meta["last_billing_id"] == stamp["id"];
        let exists = path.join(PENDING).try_exists().unwrap();
        let generation = meta["generation"].as_u64().unwrap();
        let base = self.pending["generation"].as_u64().unwrap();
        assert_eq!(generation, base + u64::from(reopened));
        assert_eq!(exists, !reopened);
        assert_eq!(meta["session_id"], self.session);
        assert_eq!(meta["model_calls"], u64::from(charged));
        assert_eq!(
            meta["tool_calls"],
            if charged {
                self.pending["tool_calls"].as_u64().unwrap()
            } else {
                0
            }
        );
        assert_eq!(meta["bash_calls"], 0);
        assert_eq!(goal["objective"], "check the receipt");
        assert_eq!(goal["token_budget"], 100);
        assert_eq!(goal["tokens_used"], if charged { 20 + output } else { 0 });
        assert_eq!(goal["estimated"], false);
        let status = match goal["status"].as_str().unwrap() {
            "active" => 0,
            "paused" => 1,
            "complete" => 2,
            other => panic!("unexpected goal status: {other}"),
        };
        // A recorded preview alone does not commit the completion request.
        assert_eq!(status, if debited { 2 } else { u64::from(reopened) });
        assert_eq!(matched, charged);
        assert_eq!(meta["last_billing_id"].is_null(), !charged);
        assert_eq!(!receipt.is_null(), debited && !reopened);
        assert_eq!(events(&log, "model_call").len(), 1);
        assert_eq!(
            events(&log, "tool_start").len(),
            usize::from(cut != Cut::Reserved as u8)
        );
        assert_eq!(events(&log, "tool_end").len(), usize::from(debited));
        assert_eq!(usage.len(), usize::from(reopened));
        assert_eq!(recoveries.len(), usize::from(reopened));
        let posting = usage.first().copied().unwrap_or(receipt);
        self.check_charge(&meta, posting, charged);
        if reopened {
            let position = |kind: &str| log.iter().position(|e| e["type"] == kind).unwrap();
            assert!(position("model_call") < position("usage"));
            assert!(position("usage") < position("recovery"));
            let transcript = read(&path.join("transcript.json"));
            let items = transcript["items"].as_array().unwrap();
            assert_eq!(items.len(), 3);
            assert_eq!(items[0], self.prefix[0]);
            assert_eq!(
                &items[1..],
                self.pending["tail"].as_array().unwrap().as_slice()
            );
        }
        [
            meta["model_calls"].as_u64().unwrap(),
            meta["output_tokens"].as_u64().unwrap(),
            goal["tokens_used"].as_u64().unwrap(),
            status,
            u64::from(matched),
            u64::from(!receipt.is_null()),
            usage.len() as u64,
            usage
                .first()
                .map_or(0, |e| e["output_tokens"].as_u64().unwrap()),
            recoveries.len() as u64,
            u64::from(exists),
            generation - base,
        ]
    }

    fn check_charge(&self, meta: &Value, posting: &Value, charged: bool) {
        let stamp = &self.pending["stamp"];
        let output = self.pending["usage"]["output_tokens"].as_u64().unwrap();
        for (key, count) in [
            ("input_tokens", 100),
            ("cached_tokens", 80),
            ("cache_write_tokens", 5),
            ("output_tokens", output),
        ] {
            assert_eq!(meta[key], if charged { count } else { 0 });
            if charged {
                assert_eq!(posting[key], count);
            }
        }
        if charged {
            assert_eq!(posting["billing_id"], stamp["id"]);
            assert_eq!(posting["ts"], stamp["ts"]);
            assert_eq!(posting["request_model"], self.pending["billing"]["model"]);
            assert_eq!(posting["auth"], self.pending["billing"]["auth"]);
            assert_eq!(posting["cache_measured"], true);
            assert_eq!(posting["usage_complete"], true);
            assert_eq!(posting["cost_known"], false);
            assert_eq!(meta["cost_known"], false);
        }
    }
}

#[test]
fn pending_image() {
    let mut rows = Vec::new();
    for graph in [false, true] {
        for cut in [Cut::Reserved, Cut::Recorded, Cut::Debited] {
            let cut = cut as u8;
            let server = Server::http("127.0.0.1:0").unwrap();
            let [a, b] = [7, 8].map(|output| PendingImage::capture(&server, graph, cut, output));
            assert_ne!(a.session, b.session);
            assert_eq!(a.prefix, b.prefix);
            let (left, right) = (&a.pending, &b.pending);
            assert_ne!(left["stamp"]["id"], right["stamp"]["id"]);
            assert_eq!(left["generation"], right["generation"]);
            assert_eq!(left["billing"], right["billing"]);
            assert_eq!(left["tail"][0], right["tail"][0]);
            if cut == Cut::Reserved as u8 {
                assert_eq!(left["tail"], right["tail"]);
            }
            for image in [&a, &b] {
                let pending = &image.pending;
                let usage = &pending["usage"];
                let details = &usage["input_tokens_details"];
                let mut row = vec![
                    u64::from(graph),
                    u64::from(cut),
                    u64::from(left["generation"] == right["generation"]),
                    u64::from(left["billing"] == right["billing"]),
                    u64::from(left["stamp"]["id"] != right["stamp"]["id"]),
                    usage["input_tokens"].as_u64().unwrap(),
                    details["cached_tokens"].as_u64().unwrap(),
                    details["cache_write_tokens"].as_u64().unwrap(),
                    usage["output_tokens"].as_u64().unwrap(),
                    pending["tool_calls"].as_u64().unwrap(),
                ];
                row.extend(image.snapshot(cut, false));
                let path = Host::NativePrint.directory(image.root.path());
                for _ in 0..2 {
                    let before = journal(&path);
                    run(image.root.path(), &server, graph, 0);
                    assert!(journal(&path).starts_with(&before));
                    row.extend(image.snapshot(cut, true));
                }
                rows.push(row);
            }
        }
    }
    crate::receipts::observe("pendingImage.json", &rows);
}

// No asynchronous save interface exists. Keep the actual finish_turn Result
// uninspected while a competing open tries the same lease, then consume once.
#[test]
fn save_return() {
    use crate::{
        agent,
        auth::Store,
        config::{RESPONSES, Route},
        control::Control,
        goal::Goal,
        history::Record,
        session::{OpenMode, Session},
    };
    use sha2::{Digest, Sha256};
    use std::os::unix::fs::FileExt;
    use std::time::Instant;
    const STATE: &str = ".state/checkpoint.json";
    const GOOD: &str = ".state/transcript.last_good.json";
    const ITEMS: &str = "transcript.json";
    let mut rows: Vec<[u64; 24]> = Vec::new();
    for (case, target) in [None, Some(META), Some(STATE), Some(GOOD)]
        .into_iter()
        .enumerate()
    {
        let tmp = tempfile::tempdir().unwrap();
        let store = Store(tmp.path().canonicalize().unwrap());
        let route = Route {
            provider: RESPONSES.into(),
            model: "local".into(),
            base: "https://example.invalid".into(),
            effort: "high".into(),
            mode: "none".into(),
            key: None,
            gateway: Value::Null,
        };
        let mut record = Record::new(&route, false, store.0.clone(), "save").unwrap();
        record.cwd = store.0.clone();
        record.config = json!({"project_instructions":false,"context_window":32768});
        let mut owner = Session::open(&store, &json!({}), record, OpenMode::New, false).unwrap();
        let dir = Store(owner.dir.0.clone());
        let original_id = owner.record.id.clone();
        let path = &dir.0;
        let reopen = || -> anyhow::Result<Session> {
            Session::open(
                &store,
                &json!({}),
                Record::load(&dir)?,
                OpenMode::Resume,
                false,
            )
        };
        let mut goal = Goal::new("verify the save", Some(100)).unwrap();
        goal.start().unwrap();
        let prompt = goal.prompt();
        owner.goal = Some(goal);
        crate::session::task::append_prompt(&mut owner, &route, &prompt).unwrap();
        let base = read(&path.join(META));
        let digest = || -> [u8; 32] { Sha256::digest(fs::read(path.join(ITEMS)).unwrap()).into() };
        let prior = digest();
        assert!(base["transcript_sha"] == crate::session::hex(&prior));
        let generation = base["generation"].as_u64().unwrap();
        let delta = |m: &Value| {
            m["generation"]
                .as_u64()
                .unwrap()
                .checked_sub(generation)
                .unwrap()
        };
        let usage = json!({"input_tokens":100,"input_tokens_details":{"cached_tokens":80,"cache_write_tokens":5},"output_tokens":7,"cost_usd":0.03});
        let call = json!({"type":"function_call","call_id":"finish","name":"update_goal","arguments":json!({"status":"complete"}).to_string()});
        let mut turn =
            agent::decode_response(json!({"status":"completed","output":[call],"usage":usage}))
                .unwrap();
        let reservation = agent::reserve(&mut owner, &route, &mut turn).unwrap();
        let held = read(&path.join(PENDING));
        assert!(
            held["tail"][0] == call
                && held["tail"][1]["output"] == MISSING
                && held["tool_calls"] == 0
        );
        let control =
            Control::preview(Default::default(), Instant::now() + Duration::from_secs(30));
        agent::perform(
            reservation,
            &mut owner,
            &route,
            &control,
            &mut turn,
            |_, _, _, _, _| panic!("unexpected shell dispatch"),
        )
        .unwrap();
        let pending = read(&path.join(PENDING));
        let stamp = &pending["stamp"];
        assert!(
            stamp == &held["stamp"]
                && stamp["ts"].is_number()
                && !uuid::Uuid::parse_str(stamp["id"].as_str().unwrap())
                    .unwrap()
                    .is_nil()
        );
        assert!(
            pending["billing"] == held["billing"]
                && pending["usage"] == usage
                && pending["generation"] == generation
        );
        assert!(
            pending["tool_calls"] == 1
                && pending["bash_calls"] == 0
                && pending["tail"] == json!(turn.items)
        );
        let mut expected = owner.items.clone();
        expected.extend_from_slice(&turn.items);
        let preview: Value = serde_json::from_str(expected[2]["output"].as_str().unwrap()).unwrap();
        assert!(preview["status"] == "complete" && preview["tokens_used"] == 27);
        let contender = Record::load(&dir).unwrap();
        // A directory at the destination forces a real persist error even as
        // a privileged user. Move any old file intact, never invent its bytes.
        let backup = store.0.join("previous");
        if let Some(name) = target {
            let file = path.join(name);
            assert_eq!(file.try_exists().unwrap(), name != STATE);
            if name != STATE {
                fs::rename(&file, &backup).unwrap();
            }
            fs::create_dir(file).unwrap();
        }
        let protected = || {
            [
                META,
                STATE,
                GOOD,
                ITEMS,
                PENDING,
                crate::history::files::JOURNAL,
            ]
            .map(|name| {
                let file = path.join(name);
                if !file.try_exists().unwrap() {
                    None
                } else if file.is_dir() {
                    Some((true, Vec::new()))
                } else {
                    Some((false, fs::read(file).unwrap()))
                }
            })
        };
        let returned = owner.finish_turn(&route, turn.items, &turn.usage, false);
        let cut = protected();
        let busy = Session::open(&store, &json!({}), contender, OpenMode::Resume, false)
            .err()
            .expect("competing open succeeded");
        let denied = matches!(
            busy.downcast_ref::<fs::TryLockError>(),
            Some(fs::TryLockError::WouldBlock)
        );
        let untouched = protected() == cut;
        assert!(denied && untouched);
        let live = owner.meta("running");
        assert!(
            live["last_billing_id"] == stamp["id"]
                && live["model_calls"] == 1
                && live["thread_goal"]["status"] == "complete"
        );
        let (ok, kind) = match returned {
            Ok(()) => (true, 0),
            Err(error) => {
                let persist = error
                    .downcast_ref::<tempfile::PersistError>()
                    .expect("wrong error carrier");
                let temp = persist.file.path().to_owned();
                assert!(temp.parent() == Some(path.as_path()));
                let file = persist.file.as_file();
                let mut bytes = vec![0; usize::try_from(file.metadata().unwrap().len()).unwrap()];
                file.read_exact_at(&mut bytes, 0).unwrap();
                assert!(bytes.ends_with(b"\n") && bytes == fs::read(&temp).unwrap());
                let attempt: Value = serde_json::from_slice(&bytes).unwrap();
                let role = if attempt["billing_receipt"].is_object() {
                    let receipt = &attempt["billing_receipt"];
                    assert!(
                        receipt["billing_id"] == stamp["id"]
                            && receipt["ts"] == stamp["ts"]
                            && receipt["type"] == "usage"
                    );
                    assert!(
                        attempt["session_id"] == base["session_id"]
                            && delta(&attempt) == 0
                            && attempt["thread_goal"] == live["thread_goal"]
                    );
                    1
                } else if attempt["meta"].is_object() {
                    assert!(attempt["items"] == json!(expected) && delta(&attempt) == 1);
                    assert!(
                        attempt["meta"]["last_billing_id"] == stamp["id"]
                            && attempt["meta"]["billing_receipt"].is_null()
                    );
                    2
                } else {
                    assert!(attempt == json!({"items":expected}));
                    3
                };
                drop(error);
                assert!(!temp.try_exists().unwrap());
                (false, role)
            }
        };
        assert_eq!(kind, case);
        assert_eq!(ok, target.is_none());
        assert_eq!(delta(&live), u64::from(case != 1));
        let intent = live["billing_receipt"].is_object();
        assert_eq!(intent, case == 1);
        assert!(protected() == cut);
        drop(owner);
        let mut refused = false;
        if let Some(name) = target {
            let e = reopen().err().expect("accepted obstructed session layout");
            refused = e.to_string() == format!("Expected a regular session file at {name}");
            assert!(refused && protected() == cut);
            fs::remove_dir(path.join(name)).unwrap();
            if name != STATE {
                fs::rename(&backup, path.join(name)).unwrap();
            }
        }
        // Inspect surviving evidence before production recovery, never retry
        // finish_turn on the partially advanced in-memory session.
        let disk = read(&path.join(META));
        let tx = path.join(STATE).try_exists().unwrap();
        let owed = path.join(PENDING).try_exists().unwrap();
        let transcript = read(&path.join(ITEMS));
        let items = transcript["items"].as_array().unwrap().len();
        let prefix = journal(path);
        let posted = events(&prefix, "usage").len();
        let mut kinds = vec!["session", "user", "tool_start", "tool_end"];
        if case != 1 {
            kinds.push("usage");
        }
        assert!(prefix.iter().map(|e| e["type"].as_str().unwrap()).eq(kinds));
        assert!(
            prefix[2]["call_id"] == call["call_id"]
                && prefix[2]["name"] == call["name"]
                && prefix[2]["args"] == call["arguments"]
        );
        assert!(
            prefix[3]["call_id"] == call["call_id"] && prefix[3]["result"] == expected[2]["output"]
        );
        assert_eq!((tx, owed, posted), (case == 3, !ok, usize::from(case != 1)));
        if owed {
            assert!(read(&path.join(PENDING)) == pending);
        }
        assert_eq!(delta(&disk), u64::from(ok));
        assert_eq!(items, if ok || tx { 3 } else { 1 });
        if case == 1 {
            assert!(disk == base);
        } else {
            assert!(disk["last_billing_id"] == stamp["id"]);
        }
        let saved = &disk["billing_receipt"];
        assert_eq!(saved.is_object(), case >= 2);
        if saved.is_object() {
            let posting = events(&prefix, "usage")[0];
            assert!(
                saved
                    .as_object()
                    .unwrap()
                    .iter()
                    .all(|(k, v)| posting.get(k.as_str()) == Some(v))
            );
            assert!(saved["billing_id"] == stamp["id"] && saved["ts"] == stamp["ts"]);
        }
        if tx {
            let cp = read(&path.join(STATE));
            assert!(cp["previous_hash"] == json!(prior) && cp["hash"] == json!(digest()));
            assert!(
                cp["meta"]["generation"] == cp["generation"]
                    && pending["generation"] == disk["generation"]
            );
            assert!(
                delta(&cp) == 1
                    && cp["items"] == transcript["items"]
                    && cp["items"] == json!(expected)
            );
            assert!(
                cp["meta"]["last_billing_id"] == stamp["id"]
                    && cp["meta"]["billing_receipt"].is_null()
            );
        }
        let recover = || {
            let resumed = reopen().unwrap();
            let meta = read(&path.join(META));
            assert!(meta["transcript_sha"] == crate::session::hex(&digest()));
            let log = journal(path);
            assert!(
                log.starts_with(&prefix)
                    && resumed.items == expected
                    && resumed.record.id == original_id
            );
            assert!(
                meta["session_id"] == base["session_id"] && meta["last_billing_id"] == stamp["id"]
            );
            assert!(
                meta["billing_receipt"].is_null()
                    && delta(&meta) == 1
                    && meta["tool_calls"] == 1
                    && meta["bash_calls"] == 0
            );
            assert!(
                resumed.meter.meta()["model_calls"] == 1
                    && meta["model_calls"] == 1
                    && meta["thread_goal"]["tokens_used"] == 27
            );
            assert!(meta["thread_goal"]["status"] == if case == 1 { "paused" } else { "complete" });
            assert!(
                !path.join(STATE).try_exists().unwrap()
                    && !path.join(PENDING).try_exists().unwrap()
            );
            assert!(
                read(&path.join(ITEMS))["items"] == json!(expected)
                    && read(&path.join(GOOD))["items"] == json!(expected)
            );
            let charges = events(&log, "usage");
            assert_eq!(charges.len(), 1);
            let u = charges[0];
            assert!(
                u["billing_id"] == stamp["id"]
                    && u["ts"] == stamp["ts"]
                    && u.get("request").is_none()
            );
            assert!(
                u["cached_tokens"] == 80
                    && u["cache_write_tokens"] == 5
                    && u["input_tokens"] == 100
                    && u["output_tokens"] == 7
                    && u["provider_cost_usd"] == 0.03
            );
            assert!(
                events(&log, "tool_start").len() == 1
                    && events(&log, "tool_end").len() == 1
                    && events(&log, "result").is_empty()
            );
            assert_eq!(events(&log, "recovery").len(), usize::from(owed && !tx));
            (meta, log)
        };
        let (once, log) = recover();
        let mut suffix = vec!["session"];
        if case == 1 {
            suffix.push("usage");
        }
        if owed && !tx {
            suffix.push("recovery");
        }
        assert!(
            log[prefix.len()..]
                .iter()
                .map(|e| e["type"].as_str().unwrap())
                .eq(suffix)
        );
        let (twice, final_log) = recover();
        let stable = once == twice
            && final_log.starts_with(&log)
            && final_log.len() == log.len() + 1
            && final_log.last().unwrap()["type"] == "session";
        assert!(stable);
        rows.push([
            case as u64,
            ok.into(),
            kind as u64,
            denied.into(),
            untouched.into(),
            delta(&live),
            live["thread_goal"]["tokens_used"].as_u64().unwrap(),
            intent.into(),
            refused.into(),
            owed.into(),
            tx.into(),
            items as u64,
            delta(&disk),
            disk["model_calls"].as_u64().unwrap(),
            saved.is_object().into(),
            posted as u64,
            delta(&once),
            once["model_calls"].as_u64().unwrap(),
            events(&log, "usage").len() as u64,
            events(&log, "recovery").len() as u64,
            u64::from(once["thread_goal"]["status"] == "complete"),
            once["thread_goal"]["tokens_used"].as_u64().unwrap(),
            events(&final_log, "usage").len() as u64,
            stable.into(),
        ]);
    }
    crate::receipts::observe("saveReturn.json", &rows);
}

// Use explicit IDs: after the fork, --continue need not select the source.
const FORK_ID: &str = "CODER_TEST_PENDING_FORK_ID";
const FORK_PHASE: &str = "CODER_TEST_PENDING_FORK_PHASE";
const FORK_ARGS: [&str; 3] = [
    "--exact",
    "agent::tool_cut::goal::pending_fork",
    "--nocapture",
];

fn fork_driver(root: &Path) -> Command {
    let mut cmd = Command::new(env::current_exe().unwrap());
    cmd.current_dir(root)
        .env_clear()
        .env("PATH", "/usr/bin:/bin")
        .env("HOME", root)
        .env("CODER_HOME", root)
        .stdout(Stdio::piped())
        .stderr(Stdio::null());
    cmd
}

fn fork_start(root: &Path, graph: bool, dir: &Path, phase: u64, input: &str) -> Process {
    let mut child = Process(
        fork_driver(root)
            .args(FORK_ARGS)
            .env(FORK_ID, dir.file_name().unwrap())
            .env(FORK_PHASE, phase.to_string())
            .env(GRAPH, graph.to_string())
            .stdin(Stdio::piped())
            .spawn()
            .unwrap(),
    );
    writeln!(child.0.stdin.take().unwrap(), "{input}").unwrap();
    child
}

fn fork_wait(
    mut child: Process,
    server: &Server,
    mut serve: impl FnMut(tiny_http::Request),
) -> String {
    let start = std::time::Instant::now();
    loop {
        if let Some(status) = child.0.try_wait().unwrap() {
            assert!(status.success(), "fork subprocess failed");
            break;
        }
        assert!(
            start.elapsed() < Duration::from_secs(10),
            "fork subprocess timed out"
        );
        if let Some(req) = server.recv_timeout(Duration::from_millis(10)).unwrap() {
            serve(req);
        }
    }
    assert!(server.try_recv().unwrap().is_none());
    std::io::read_to_string(child.0.stdout.take().unwrap()).unwrap()
}

fn fork_open(root: &Path, server: &Server, graph: bool, dir: &Path, phase: u64) {
    let child = fork_start(root, graph, dir, phase, "/goal");
    let text = fork_wait(child, server, |_| panic!("wire replay at phase {phase}"));
    assert!(text.contains("Use /goal OBJECTIVE or /goal --budget"));
    assert_eq!(text.contains("No goal is currently set."), phase <= 3);
    assert_eq!(text.contains("Goal · paused"), phase >= 4);
    assert_eq!(text.contains("Tokens used: 27 / 100"), phase >= 4);
}

// Keep the journal separate: local inspection appends one session event,
// while the other directory (including its pending file) must not change.
#[derive(PartialEq)]
struct ForkImage {
    directory: (u64, u64),
    record: String,
    provider: uuid::Uuid,
    files: std::collections::BTreeMap<&'static str, Vec<u8>>,
    journal: Vec<u8>,
}

impl ForkImage {
    fn capture(dir: &Path) -> Self {
        use std::os::unix::fs::MetadataExt;
        let stat = fs::metadata(dir).unwrap();
        let mut files = std::collections::BTreeMap::new();
        for name in [
            META,
            PENDING,
            "session.json",
            "config.json",
            "prompt.md",
            "task.md",
            "messages.json",
            "transcript.json",
            ".state/transcript.last_good.json",
        ] {
            let path = dir.join(name);
            if name != PENDING || path.try_exists().unwrap() {
                files.insert(name, fs::read(path).unwrap());
            }
        }
        let json = |key: &str| serde_json::from_slice::<Value>(&files[key]).unwrap();
        let record = json("session.json")["id"].as_str().unwrap().to_owned();
        assert!(dir.file_name().unwrap() == record.as_str());
        let provider = uuid::Uuid::parse_str(json(META)["session_id"].as_str().unwrap()).unwrap();
        assert!(!provider.is_nil());
        assert_eq!(fs::read_dir(dir.join("log/outputs")).unwrap().count(), 0);
        Self {
            directory: (stat.dev(), stat.ino()),
            record,
            provider,
            files,
            journal: fs::read(dir.join(crate::history::files::JOURNAL)).unwrap(),
        }
    }

    fn json(&self, name: &str) -> Value {
        serde_json::from_slice(&self.files[name]).unwrap()
    }
}

struct ForkLoss {
    graph: bool,
    cut: u8,
    posts: u64,
    original: ForkImage,
    pending: Value,
    user: Value,
}

impl ForkLoss {
    fn sample(&self, image: &ForkImage, phase: u64, peer_unchanged: bool) -> Vec<u64> {
        use sha2::{Digest, Sha256};
        let branch = (1..=3).contains(&phase);
        let loss = phase == 0;
        let reserved = self.cut == Cut::Reserved as u8;
        let debited = self.cut == Cut::Debited as u8;
        let stale = self.cut == Cut::Merged as u8;
        let committed = debited || stale;
        let charged = !loss || committed;
        let distinct = image.directory != self.original.directory;
        let renamed = image.record != self.original.record;
        let rotated = image.provider != self.original.provider;
        assert_eq!([distinct, renamed, rotated], [branch; 3]);
        assert_eq!(peer_unchanged, !loss);
        let p = &self.pending;
        let stamp = &p["stamp"];
        let id = uuid::Uuid::parse_str(stamp["id"].as_str().unwrap()).unwrap();
        assert!(!id.is_nil() && id != image.provider && stamp["ts"].is_number());
        let pending = image.files.contains_key(PENDING);
        assert_eq!(pending, loss);
        let m = image.json(META);
        let n = |k: &str| m[k].as_u64().unwrap();
        if !branch {
            assert_eq!(
                n("generation"),
                p["generation"].as_u64().unwrap() + u64::from(!loss || stale)
            );
        }
        let receipt = &m["billing_receipt"];
        let matched = m["last_billing_id"] == stamp["id"];
        assert_eq!(!receipt.is_null(), loss && debited);
        assert_eq!(matched, charged);
        assert_eq!(m["last_billing_id"].is_null(), !charged);
        assert_eq!(n("model_calls"), u64::from(charged));
        assert_eq!(n("turn"), n("model_calls"));
        assert_eq!(n("tool_calls"), u64::from(charged && !reserved));
        assert_eq!(n("bash_calls"), 0);
        assert!(
            m["usage_complete"] == true
                && m["cost_known"] == true
                && m["cost_limit_extra_usd"] == 0.0
        );
        assert_eq!(m["cost_usd"], if charged { 0.01 } else { 0.0 });
        let goal = &m["thread_goal"];
        let (status, units) = if goal.is_null() {
            (0, 0)
        } else {
            assert!(
                goal["objective"] == "check the receipt"
                    && goal["token_budget"] == 100
                    && goal["estimated"] == false
            );
            let status = match goal["status"].as_str().unwrap() {
                "active" => 1,
                "paused" => 2,
                "complete" => 3,
                _ => panic!("unexpected goal status"),
            };
            (status, goal["tokens_used"].as_u64().unwrap())
        };
        match (branch, charged) {
            (true, _) => assert_eq!((status, units), (0, 0)),
            (false, false) => assert_eq!((status, units), (1, 0)),
            (false, true) => assert_eq!((status, units), (2, 27)),
        }

        // Merged inherits a posted prefix. Other cuts must repair *after* the
        // owner's fork/session marker, never by editing the inherited prefix.
        let log: Vec<Value> = std::str::from_utf8(&image.journal)
            .unwrap()
            .lines()
            .map(|s| serde_json::from_str(s).unwrap())
            .collect();
        assert!(image.journal.starts_with(&self.original.journal));
        let mut order = vec!["session", "user", "model_call"];
        order.extend((!reserved).then_some("tool_start"));
        order.extend(committed.then_some("tool_end"));
        order.extend(stale.then_some("usage"));
        if branch {
            order.extend(["fork_origin", "fork"]);
            assert!(log[order.len() - 1]["parent"] == self.original.record);
        } else if !loss {
            order.push("session");
        }
        if !loss && !stale {
            order.extend(["usage", "recovery"]);
        }
        order.extend(std::iter::repeat_n(
            "session",
            [0, 0, 1, 2, 0, 1][phase as usize],
        ));
        let kinds: Vec<_> = log.iter().map(|e| e["type"].as_str().unwrap()).collect();
        assert_eq!(kinds, order, "cut {}, phase {phase}", self.cut);
        assert!(log[0]["id"] == self.original.record && log[0]["resumed"] == false);
        for e in events(&log, "session").into_iter().skip(1) {
            assert!(e["id"] == image.record && e["resumed"] == true);
        }
        assert!(
            log[1]["recall_text"] == "/goal --budget 100 check the receipt"
                && log[1]["text"] == self.user["content"][0]["text"]
        );
        assert!(log[2]["kind"] == "request_start" && log[2]["turn"] == 1);
        let tail = p["tail"].as_array().unwrap();
        for e in events(&log, "tool_start") {
            assert!(
                e["name"] == tail[0]["name"]
                    && e["args"] == tail[0]["arguments"]
                    && e["call_id"] == tail[0]["call_id"]
            );
        }
        for e in events(&log, "tool_end") {
            assert!(
                e["name"] == "update_goal"
                    && e["call_id"] == tail[1]["call_id"]
                    && e["result"] == tail[1]["output"]
                    && e["exit_code"].is_null()
            );
        }
        for e in events(&log, "recovery") {
            assert!(e["reason"] == "interrupted tool call");
        }
        let usage = events(&log, "usage");
        let same_stamp = |e: &Value| e["billing_id"] == stamp["id"] && e["ts"] == stamp["ts"];
        if debited && !loss {
            let saved = self.original.json(META);
            for (key, value) in saved["billing_receipt"].as_object().unwrap() {
                assert!(
                    usage[0].get(key.as_str()) == Some(value),
                    "changed receipt field: {key}"
                );
            }
        }
        let matches = usage.iter().filter(|e| same_stamp(e)).count();
        assert_eq!(matches, usage.len());
        let charge = usage.first().copied().unwrap_or(receipt);
        for (key, tokens) in [
            ("input_tokens", 100),
            ("cached_tokens", 80),
            ("cache_write_tokens", 5),
            ("output_tokens", 7),
        ] {
            assert_eq!(n(key), tokens * n("model_calls"));
            if charged {
                assert_eq!(charge[key], tokens);
            }
        }
        if charged {
            assert!(same_stamp(charge) && charge["type"] == "usage" && charge["turn"] == 1);
            assert!(
                charge["request_model"] == "local"
                    && charge["auth"] == "none"
                    && charge["purpose"].is_null()
            );
            assert!(
                charge["cache_measured"] == true
                    && charge["usage_complete"] == true
                    && charge["cost_known"] == true
            );
            assert!(charge["provider_cost_usd"] == 0.01 && charge["cost_usd"] == m["cost_usd"]);
            // Fresh accounting during open has no live request trace.
            if committed {
                assert_eq!(charge["request"], 1);
            } else {
                assert!(charge.get("request").is_none());
            }
        }
        let raw = &image.files["transcript.json"];
        assert!(
            m["transcript_bytes"] == raw.len()
                && m["transcript_sha"] == crate::session::hex(&Sha256::digest(raw))
        );
        let transcript = image.json("transcript.json");
        let items = transcript["items"].as_array().unwrap();
        assert!(items[0] == self.user);
        let merged = items[1..] == tail[..];
        assert_eq!(merged, !loss || stale);
        assert_eq!(items.len(), if merged { 3 } else { 1 });
        let results: Vec<_> = items
            .iter()
            .filter(|e| e["type"] == "function_call_output")
            .collect();
        let missing = results.iter().filter(|e| e["output"] == MISSING).count();
        assert_eq!(missing, usize::from(merged && reserved));
        let count = |kind: &str| events(&log, kind).len() as u64;
        vec![
            self.graph.into(),
            self.cut.into(),
            phase,
            distinct.into(),
            renamed.into(),
            rotated.into(),
            peer_unchanged.into(),
            pending.into(),
            (!receipt.is_null()).into(),
            matched.into(),
            n("model_calls"),
            n("input_tokens"),
            n("cached_tokens"),
            n("cache_write_tokens"),
            n("output_tokens"),
            m["cost_known"].as_bool().unwrap().into(),
            (m["cost_usd"].as_f64().unwrap() * 1_000_000.0).round() as u64,
            n("tool_calls"),
            n("bash_calls"),
            status,
            units,
            count("session"),
            count("fork"),
            count("model_call"),
            count("tool_start"),
            count("tool_end"),
            usage.len() as u64,
            matches as u64,
            count("recovery"),
            items.len() as u64,
            results.len() as u64,
            missing as u64,
            merged.into(),
            self.posts,
        ]
    }
}

fn fork_case(graph: bool, cut: Cut) -> Vec<Vec<u64>> {
    fork_run(graph, cut, false)
}

fn fork_run(graph: bool, cut: Cut, ordinal: bool) -> Vec<Vec<u64>> {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let server = Server::http("127.0.0.1:0").unwrap();
    configure(root, &server, graph);
    let cut = cut as u8;
    let sent = exchange(root, &server, graph, cut, None, true);
    assert!(sent);
    let source = Host::NativePrint.directory(root);
    let original = ForkImage::capture(&source);
    let p = original.json(PENDING);
    assert_eq!(
        p["usage"],
        json!({"input_tokens":100,"input_tokens_details":{"cached_tokens":80,"cache_write_tokens":5},"output_tokens":7,"cost_usd":0.01})
    );
    let billing = &p["billing"];
    assert!(
        billing["provider"] == crate::config::RESPONSES
            && billing["model"] == "local"
            && billing["auth"] == "none"
    );
    let reserved = cut == Cut::Reserved as u8;
    assert!(p["tool_calls"] == u64::from(!reserved) && p["bash_calls"] == 0);
    let [call, result] = p["tail"].as_array().unwrap().as_slice() else {
        panic!("expected one pending pair")
    };
    assert!(
        *call
            == json!({"type":"function_call","name":"update_goal","call_id":"finish","arguments":json!({"status":"paused"}).to_string()})
    );
    assert!(result["type"] == "function_call_output" && result["call_id"] == call["call_id"]);
    if reserved {
        assert_eq!(result["output"], MISSING);
    } else {
        let preview: Value = serde_json::from_str(result["output"].as_str().unwrap()).unwrap();
        assert!(
            preview["status"] == "paused"
                && preview["objective"] == "check the receipt"
                && preview["token_budget"] == 100
                && preview["tokens_used"] == 27
                && preview["remaining_tokens"] == 73
                && preview["estimated"] == false
        );
    }
    let user = original.json("transcript.json")["items"][0].clone();
    assert!(user["role"] == "user");
    let loss = ForkLoss {
        graph,
        cut,
        posts: sent.into(),
        original,
        pending: p,
        user,
    };
    let mut rows = vec![loss.sample(&loss.original, 0, false)];
    let trace = |id: &str| root.join("trace").join(id).join("requests.jsonl");
    let wire = fs::read_to_string(trace(&loss.original.record)).unwrap();
    let pair: Vec<Value> = wire
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert!(
        pair.len() == 2
            && pair[0]["kind"] == "request"
            && pair[0]["n"] == 1
            && pair[0]["turn"] == 1
            && pair[1]["kind"] == "response"
            && pair[1]["n"] == 1
            && pair[1]["ok"] == true
            && pair[1]["usage"] == loss.pending["usage"]
    );

    fork_open(root, &server, graph, &source, 1);
    let others: Vec<_> = fs::read_dir(root.join("sessions"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|d| d != &source)
        .collect();
    let [child] = others.as_slice() else {
        panic!("expected one branch")
    };
    let branch = ForkImage::capture(child);
    assert!(branch.files["messages.json"] == loss.original.files["messages.json"]);
    rows.push(loss.sample(&branch, 1, ForkImage::capture(&source) == loss.original));
    // Inspect the branch twice while the source still owns the pending file.
    for (dir, peer, first) in [(child, &source, 2), (&source, child, 4)] {
        let frozen = ForkImage::capture(peer);
        let mut prior = ForkImage::capture(dir);
        for phase in first..first + 2 {
            fork_open(root, &server, graph, dir, phase);
            let after = ForkImage::capture(dir);
            assert!(
                after.directory == prior.directory
                    && after.record == prior.record
                    && after.provider == prior.provider
            );
            assert!(after.journal.starts_with(&prior.journal));
            if phase == 4 {
                assert!(prior.files.remove(PENDING).is_some());
                assert!(after.files["transcript.json"] == branch.files["transcript.json"]);
                assert!(after.files["messages.json"] == branch.files["messages.json"]);
            }
            // A stale checkpoint permits deletion, not another save or merge.
            if phase != 4 || cut == Cut::Merged as u8 {
                assert!(prior.files == after.files);
            }
            rows.push(loss.sample(&after, phase, ForkImage::capture(peer) == frozen));
            prior = after;
        }
    }
    assert!(fs::read_to_string(trace(&loss.original.record)).unwrap() == wire);
    assert!(!trace(&branch.record).try_exists().unwrap());
    assert_eq!(fs::read_dir(root.join("sessions")).unwrap().count(), 2);
    if ordinal {
        return vec![loss.ordinal(root, &server, &source, child, &wire)];
    }
    rows
}

#[test]
fn pending_fork() {
    if let Ok(id) = env::var(FORK_ID) {
        assert!(
            env::args_os()
                .skip(1)
                .eq(FORK_ARGS.map(std::ffi::OsString::from))
        );
        let mut args: Vec<&str> = vec!["coder", "--plain", "--timeout-s", "5", "--resume", &id];
        if env::var(GRAPH).unwrap() == "true" {
            args.extend(["--session-program", "coder.sgl"]);
        }
        if env::var(FORK_PHASE).unwrap() == "1" {
            args.push("--fork");
        }
        assert_eq!(
            crate::dispatch(crate::Cli::try_parse_from(args).unwrap()).unwrap(),
            ExitCode::SUCCESS
        );
        return;
    }
    let mut rows = Vec::new();
    for graph in [false, true] {
        for cut in [Cut::Reserved, Cut::Recorded, Cut::Debited, Cut::Merged] {
            rows.extend(fork_case(graph, cut));
        }
    }
    assert!(rows.len() == 48 && rows.iter().all(|row| row.len() == 34));
    crate::receipts::observe("pendingFork.json", &rows);
}

const ORDINAL_STATS: &str = "CODER_TEST_FORK_ORDINAL_STATS";
const ORDINAL_ARGS: [&str; 3] = [
    "--exact",
    "agent::tool_cut::goal::fork_ordinal",
    "--nocapture",
];

// Read the CLI aggregate in an isolated home; do not infer stats from the
// child's lifetime meter or assume an enumeration order for shared stamps.
fn ordinal_stats(root: &Path, server: &Server) -> [u64; 6] {
    let child = Process(
        fork_driver(root)
            .args(ORDINAL_ARGS)
            .env(ORDINAL_STATS, "1")
            .stdin(Stdio::null())
            .spawn()
            .unwrap(),
    );
    let text = fork_wait(child, server, |_| panic!("wire traffic during stats"));
    let (_, row) = text.split_once("Coder · ").unwrap();
    let fields: Vec<_> = row.lines().next().unwrap().split(" · ").collect();
    let number = |i: usize, label: &str| {
        let (n, unit) = fields[i].split_once(' ').unwrap();
        assert!(unit.trim_end_matches('s') == label);
        n.parse::<u64>().unwrap()
    };
    let usd = fields[4]
        .strip_prefix('$')
        .unwrap()
        .strip_suffix(" known cost")
        .unwrap();
    let (whole, fraction) = usd.split_once('.').unwrap();
    assert_eq!(fraction.len(), 6);
    let micros = whole.parse::<u64>().unwrap() * 1_000_000 + fraction.parse::<u64>().unwrap();
    [
        number(1, "call"),
        number(2, "input"),
        number(3, "output"),
        micros,
        number(5, "unpriced"),
        number(6, "session"),
    ]
}

impl ForkLoss {
    // The inherited request number belongs to the source, including when
    // receipt repair appended that usage *after* the child's fork marker.
    fn ordinal(
        &self,
        root: &Path,
        server: &Server,
        source: &Path,
        child: &Path,
        source_wire: &str,
    ) -> Vec<u64> {
        use sha2::{Digest, Sha256};
        let parent = ForkImage::capture(source);
        let before = ForkImage::capture(child);
        let prefix = journal(child);
        let position = |kind: &str| prefix.iter().position(|e| e["type"] == kind).unwrap();
        let inherited = &prefix[position("usage")];
        let repaired = position("usage") > position("fork_origin");
        assert_eq!(repaired, self.cut == Cut::Debited as u8);
        let stamp = &self.pending["stamp"]["id"];
        assert!(
            inherited["billing_id"] == *stamp
                && inherited["request"] == 1
                && inherited["turn"] == 1
        );
        let old = before.json(META);
        assert!(old["last_billing_id"] == *stamp && old["thread_goal"].is_null());
        let trace = |record: &str| root.join("trace").join(record).join("requests.jsonl");
        let local = trace(&before.record);
        assert!(!local.try_exists().unwrap());
        let command = "/goal --budget 100 inspect branch";
        let run = fork_start(root, self.graph, child, 6, command);
        let mut posts = 0u64;
        let mut issued = None;
        let text = fork_wait(run, server, |mut req| {
            posts += 1;
            assert_eq!(posts, 1, "unexpected replay");
            assert!(req.method() == &tiny_http::Method::Post && req.url() == "/responses");
            assert!(!req.headers().iter().any(|h| h.field.equiv("authorization")));
            let header = req
                .headers()
                .iter()
                .find(|h| h.field.equiv("session_id"))
                .unwrap();
            assert!(uuid::Uuid::parse_str(header.value.as_str()).unwrap() == before.provider);
            let mut raw = Vec::new();
            req.as_reader().read_to_end(&mut raw).unwrap();
            let packet: Value = serde_json::from_slice(&raw).unwrap();
            assert!(
                packet["prompt_cache_key"] == old["session_id"]
                    && packet["model"] == "local"
                    && packet["stream"] == false
                    && packet["store"] == false
                    && packet["tools"][1]["name"] == "update_goal"
            );
            let input = packet["input"].as_array().unwrap();
            let prior = before.json("transcript.json");
            let [prompt] = input
                .strip_prefix(prior["items"].as_array().unwrap().as_slice())
                .unwrap()
            else {
                panic!("expected one new prompt")
            };
            assert!(
                prompt["role"] == "user"
                    && prompt["content"][0]["text"]
                        .as_str()
                        .unwrap()
                        .contains("inspect branch")
            );
            let held = journal(child);
            let [opened, user, call] = held.strip_prefix(prefix.as_slice()).unwrap() else {
                panic!("unexpected held suffix")
            };
            assert!(
                opened["id"] == before.record
                    && opened["resumed"] == true
                    && user["recall_text"] == command
                    && user["text"] == prompt["content"][0]["text"]
                    && call["kind"] == "request_start"
            );
            let ask = read(&local);
            assert!(
                ask["kind"] == "request"
                    && ask["bytes"] == raw.len()
                    && ask["sha"] == crate::session::hex(&Sha256::digest(&raw))
            );
            assert!(
                ask["n"] == inherited["request"] && ask["turn"] == 2 && call["turn"] == ask["turn"]
            );
            let active = read(&child.join(META));
            assert!(
                active["session_id"] == old["session_id"]
                    && active["model_calls"] == old["model_calls"]
                    && active["transcript_edit_pending"] == false
            );
            assert!(packet["input"] == read(&child.join("transcript.json"))["items"]);
            assert!(
                active["last_billing_id"] == *stamp
                    && active["thread_goal"]["objective"] == "inspect branch"
                    && active["thread_goal"]["token_budget"] == 100
                    && active["thread_goal"]["status"] == "active"
                    && active["thread_goal"]["tokens_used"] == 0
            );
            assert!(ForkImage::capture(source) == parent);
            issued = Some((ask, held));
            req.respond(
                Response::from_string(r#"{"error":{"message":"rejected"}}"#).with_status_code(400),
            )
            .unwrap();
        });
        assert!(text.contains("Goal · paused"));
        let (ask, held) = issued.unwrap();
        let wire = fs::read_to_string(local).unwrap();
        let pair: Vec<Value> = wire
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        assert!(pair.len() == 2 && pair[0] == ask);
        let failure = &pair[1];
        assert!(
            failure["kind"] == "response"
                && failure["n"] == ask["n"]
                && failure["ok"] == false
                && failure["status"] == 400
        );
        assert!(failure.get("usage").is_none() && failure.get("response").is_none());
        let log = journal(child);
        assert!(log.starts_with(&held));
        let delta = &log[prefix.len()..];
        let order = ["session", "user", "model_call", "sigil_graph", "result"];
        assert!(
            delta.iter().map(|e| e["type"].as_str().unwrap()).eq(order
                .into_iter()
                .filter(|k| self.graph || *k != "sigil_graph"))
        );
        if self.graph {
            assert!(
                delta[3]["exit"] == "InvalidInput"
                    && delta[3]["revision"] == crate::program::FULL_REVISION
            );
        }
        let result = delta.last().unwrap();
        let after = ForkImage::capture(child);
        let m = after.json(META);
        assert!(after.journal.starts_with(&before.journal));
        assert!(
            after.directory == before.directory
                && after.record == before.record
                && after.provider == before.provider
        );
        assert!(
            result["session"] == after.record
                && result["status"] == "error"
                && result["summary"] == m["finish_summary"]
                && m["status"] == "error"
        );
        assert!(m["thread_goal"]["status"] == "paused" && m["thread_goal"]["tokens_used"] == 0);
        assert!(m["billing_receipt"].is_null() && !after.files.contains_key(PENDING));
        for key in [
            "model_calls",
            "turn",
            "input_tokens",
            "cached_tokens",
            "cache_write_tokens",
            "output_tokens",
            "cost_usd",
            "cost_known",
            "usage_complete",
        ] {
            assert!(
                m[key] == old[key] && result["usage"][key] == m[key],
                "changed meter: {key}"
            );
        }
        assert!(m["tool_calls"] == old["tool_calls"] && m["bash_calls"] == old["bash_calls"]);
        let same = m["last_billing_id"] == *stamp;
        let distinct = after.provider != parent.provider;
        // Both records can supply one stamp, but the child alone contributes
        // only a repaired post-marker row, never the copied prefix.
        let both = ordinal_stats(root, server);
        let parked = root.join("parked-source");
        fs::rename(source, &parked).unwrap();
        let alone = ordinal_stats(root, server);
        fs::rename(&parked, source).unwrap();
        let stable = ForkImage::capture(source) == parent
            && fs::read_to_string(trace(&parent.record)).unwrap() == source_wire;
        assert!(same && distinct && stable && ForkImage::capture(child) == after);
        assert!(server.try_recv().unwrap().is_none());
        assert_eq!(both, [1, 100, 7, 10_000, 0, 1]);
        assert_eq!(alone, if repaired { both } else { [0; 6] });
        let count = |kind: &str| events(delta, kind).len() as u64;
        let mut row = vec![
            self.graph.into(),
            self.cut.into(),
            self.posts,
            posts,
            repaired.into(),
            inherited["request"].as_u64().unwrap(),
            inherited["turn"].as_u64().unwrap(),
            ask["n"].as_u64().unwrap(),
            ask["turn"].as_u64().unwrap(),
            failure["ok"].as_bool().unwrap().into(),
            failure["status"].as_u64().unwrap(),
            count("model_call"),
            count("usage"),
            count("tool_start"),
            m["model_calls"].as_u64().unwrap(),
            (m["cost_usd"].as_f64().unwrap() * 1_000_000.0).round() as u64,
            same.into(),
            stable.into(),
            distinct.into(),
            (result["status"] == "error").into(),
        ];
        row.extend(both);
        row.extend(alone);
        row
    }
}

#[test]
fn fork_ordinal() {
    if env::var_os(ORDINAL_STATS).is_some() {
        assert!(
            env::args_os()
                .skip(1)
                .eq(ORDINAL_ARGS.map(std::ffi::OsString::from))
        );
        let cli = crate::Cli::try_parse_from(["coder", "stats"]).unwrap();
        assert_eq!(crate::dispatch(cli).unwrap(), ExitCode::SUCCESS);
        return;
    }
    let mut rows = Vec::new();
    for graph in [false, true] {
        for cut in [Cut::Debited, Cut::Merged] {
            rows.extend(fork_run(graph, cut, true));
        }
    }
    assert!(rows.len() == 4 && rows.iter().all(|r| r.len() == 32));
    crate::receipts::observe("forkOrdinal.json", &rows);
}
