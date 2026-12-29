//! Interrupt a goal update around the metadata commit and journal repair.

// Rust guideline compliant 2026-08-12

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
