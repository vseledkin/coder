//! Cut a second goal reply after one settled, ordinary progress message.

// Rust guideline compliant 2026-08-12

use super::{CUT, Cut, Host, META, MISSING, PENDING, Process, configure, events, journal, read};
use clap::Parser;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    cell::Cell,
    env, fs,
    io::Write,
    os::unix::fs::MetadataExt,
    path::Path,
    process::{Command, ExitCode, Stdio},
    time::{Duration, Instant},
};
use tiny_http::{Header, Method, Request, Response, Server};

const CHILD: &str = "CODER_TEST_MIXED_RECOVERY";
const GRAPH: &str = "CODER_TEST_MIXED_GRAPH";
const ARGS: [&str; 3] = [
    "--exact",
    "agent::tool_cut::goal::mixed::mixed_recovery",
    "--nocapture",
];
const INPUT: &str = "/goal --budget 100 check the receipt";
const PROGRESS: &str = "first section checked";
const RESERVED: u8 = Cut::Reserved as u8;
const RECORDED: u8 = Cut::Recorded as u8;
const DEBITED: u8 = Cut::Debited as u8;
const CLEARED: u8 = Cut::ReceiptCleared as u8;
type Row = [u64; 24];

// An ordinary progress reply also crosses Debited. Arm only on the dispatch
// thread that has just durably reserved the singleton tool of reply two.
thread_local! {
    static DEFER: Cell<bool> = const { Cell::new(false) };
}

pub(in crate::agent::tool_cut) fn after_boundary(point: u8) {
    if point == RESERVED && DEFER.replace(false) {
        assert_eq!(CUT.get(), 0);
        CUT.set(DEBITED);
    }
}

fn child(cut: u8) {
    assert!(
        env::args_os()
            .skip(1)
            .eq(ARGS.map(std::ffi::OsString::from))
    );
    assert!(matches!(cut, 0 | RESERVED | RECORDED | DEBITED | CLEARED));
    let mut args = vec![
        "coder",
        "--plain",
        "--context-policy",
        "full",
        "--max-turns",
        "3",
        "--timeout-s",
        "10",
    ];
    if env::var(GRAPH).unwrap().parse::<bool>().unwrap() {
        args.extend(["--session-program", "coder.sgl"]);
    }
    if matches!(cut, 0 | CLEARED) {
        args.push("--continue");
    }
    let cli = crate::Cli::try_parse_from(args).unwrap();
    if cut == DEBITED {
        DEFER.set(true);
    } else {
        CUT.set(cut);
    }
    assert_eq!(crate::dispatch(cli).unwrap(), ExitCode::SUCCESS);
    assert_eq!(cut, 0, "missed requested interruption");
}

fn usage(output: u64) -> Value {
    json!({"input_tokens":100,"input_tokens_details":{"cached_tokens":80,"cache_write_tokens":5},"output_tokens":output})
}

fn progress() -> Value {
    json!({"type":"message","role":"assistant","content":[{"type":"output_text","text":PROGRESS}]})
}

fn update() -> Value {
    json!({"type":"function_call","name":"update_goal","call_id":"finish","arguments":json!({"status":"complete"}).to_string()})
}

fn pair(tail: &[Value]) -> u64 {
    let [call, result] = tail else {
        panic!("expected exactly one tool pair")
    };
    assert!(*call == update());
    assert_eq!(result["type"], "function_call_output");
    assert!(result["call_id"] == call["call_id"]);
    if result["output"] == MISSING {
        return 1;
    }
    let preview: Value = serde_json::from_str(result["output"].as_str().unwrap()).unwrap();
    assert_eq!(preview["status"], "complete");
    assert!(preview["objective"] == "check the receipt");
    assert_eq!(preview["token_budget"], 100);
    assert_eq!(preview["tokens_used"], 55);
    assert_eq!(preview["remaining_tokens"], 45);
    assert_eq!(preview["estimated"], false);
    2
}

// Compare the exact measured deltas, not a recomputed dollar estimate.
fn charge(e: &Value, turn: u64) {
    assert_eq!(e["type"], "usage");
    assert_eq!(e["turn"], turn);
    assert!(e["purpose"].is_null());
    assert!(e["ts"].is_number());
    assert!(e["billing_id"].as_str().is_some_and(|id| !id.is_empty()));
    assert_eq!(e["request_model"], "local");
    assert_eq!(e["auth"], "none");
    assert_eq!(e["input_tokens"], 100);
    assert_eq!(e["cached_tokens"], 80);
    assert_eq!(e["cache_write_tokens"], 5);
    assert_eq!(e["output_tokens"], 6 + turn);
    assert_eq!(e["cache_measured"], true);
    assert_eq!(e["usage_complete"], true);
    assert_eq!(e["cost_known"], false);
    assert!(e["cost_usd"].is_null());
}

struct Image {
    directory: (u64, u64),
    record: String,
    meta: Value,
    items: Vec<Value>,
    pending: Option<Value>,
    log: Vec<Value>,
    transport: Vec<Value>,
}

impl Image {
    fn capture(root: &Path) -> Self {
        let dir = Host::NativePrint.directory(root);
        let stat = fs::metadata(&dir).unwrap();
        let record = read(&dir.join("session.json"))["id"]
            .as_str()
            .unwrap()
            .to_owned();
        assert!(dir.file_name().unwrap() == record.as_str());
        let meta = read(&dir.join(META));
        let raw = fs::read(dir.join("transcript.json")).unwrap();
        assert_eq!(meta["transcript_bytes"], raw.len());
        assert!(meta["transcript_sha"] == crate::session::hex(&Sha256::digest(&raw)));
        assert_eq!(meta["transcript_edit_pending"], false);
        let items = serde_json::from_slice::<Value>(&raw).unwrap()["items"]
            .as_array()
            .unwrap()
            .clone();
        let file = dir.join(PENDING);
        let pending = file.try_exists().unwrap().then(|| read(&file));
        let transport = fs::read_to_string(root.join("trace").join(&record).join("requests.jsonl"))
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        Self {
            directory: (stat.dev(), stat.ino()),
            record,
            meta,
            items,
            pending,
            log: journal(&dir),
            transport,
        }
    }

    fn count(&self, kind: &str) -> u64 {
        self.log.iter().filter(|e| e["type"] == kind).count() as u64
    }

    fn wire_items(&self) -> Vec<Value> {
        let mut items = self.items.clone();
        for item in &mut items {
            if item["type"] == "message"
                && let Some(id) = item.as_object_mut().unwrap().remove("id")
            {
                assert!(id.is_null());
            }
        }
        items
    }

    // The peer has not released its reply. The corresponding trace entry
    // must already describe these actual bytes, with no response yet.
    fn request(&self, req: &mut Request, n: usize) -> Vec<Value> {
        assert_eq!(req.method(), &Method::Post);
        assert_eq!(req.url(), "/responses");
        assert!(!req.headers().iter().any(|h| h.field.equiv("authorization")));
        let header = req
            .headers()
            .iter()
            .find(|h| h.field.equiv("session_id"))
            .unwrap();
        let session = uuid::Uuid::parse_str(header.value.as_str()).unwrap();
        assert!(!session.is_nil() && self.meta["session_id"] == session.simple().to_string());
        let mut bytes = Vec::new();
        req.as_reader().read_to_end(&mut bytes).unwrap();
        let trace = self.transport.last().unwrap();
        assert_eq!(trace["kind"], "request");
        assert_eq!(trace["n"], n);
        assert_eq!(trace["bytes"], bytes.len());
        assert!(trace["sha"] == crate::session::hex(&Sha256::digest(&bytes)));
        let body: Value = serde_json::from_slice(&bytes).unwrap();
        assert!(body["prompt_cache_key"] == self.meta["session_id"]);
        assert_eq!(body["model"], "local");
        assert_eq!(body["stream"], false);
        assert!(body["tools"] == json!(crate::goal::tools()));
        let input = body["input"].as_array().unwrap();
        assert_eq!(input.len(), 2 * n - 1);
        assert_eq!(input[0]["role"], "user");
        let prompt = input[0]["content"][0]["text"].as_str().unwrap();
        assert!(
            prompt.contains("check the receipt")
                && prompt.ends_with("Token budget: 100; remaining: 100.")
        );
        if n == 2 {
            assert!(input[1] == progress());
            assert_eq!(input[2]["role"], "developer");
            assert_eq!(input[2]["content"][0]["type"], "input_text");
            let note = input[2]["content"][0]["text"].as_str().unwrap();
            assert!(
                note.starts_with("[harness] Goal turn 2. ")
                    && note.ends_with("Token budget: 100; remaining: 73.")
            );
        }
        assert!(*input == self.wire_items());
        input.clone()
    }

    fn check_transport(&self, posts: usize, held: bool) {
        assert_eq!(self.transport.len(), 2 * posts - usize::from(held));
        for (index, pair) in self.transport.chunks(2).enumerate() {
            let n = index + 1;
            assert_eq!(pair[0]["kind"], "request");
            assert_eq!(pair[0]["n"], n);
            assert_eq!(pair[0]["turn"], n);
            if let Some(response) = pair.get(1) {
                assert_eq!(response["kind"], "response");
                assert_eq!(response["ok"], true);
                assert_eq!(response["n"], n);
                assert_eq!(response["usage"], usage(6 + n as u64));
            }
        }
    }

    fn check_journal(&self, cut: u8, stage: u8, frozen: Option<&Value>) {
        let mut types = vec!["session", "user", "model_call"];
        if stage >= 1 {
            types.extend(["assistant", "usage", "goal_continuation", "model_call"]);
        }
        if stage >= 2 && cut != RESERVED {
            types.push("tool_start");
            if cut == DEBITED {
                types.push("tool_end");
            }
        }
        if stage >= 3 && cut == DEBITED {
            types.extend(["session", "usage"]);
        }
        if stage >= 4 {
            types.push("session");
            if cut != DEBITED {
                types.push("usage");
            }
            types.push("recovery");
        }
        if stage == 5 {
            types.push("session");
        }
        assert_eq!(
            self.log
                .iter()
                .map(|e| e["type"].as_str().unwrap())
                .collect::<Vec<_>>(),
            types
        );
        for (i, event) in events(&self.log, "session").iter().enumerate() {
            assert!(event["id"] == self.record);
            assert_eq!(event["resumed"], i != 0);
        }
        assert!(self.log[1]["text"] == self.items[0]["content"][0]["text"]);
        assert!(self.log[1]["recall_text"] == INPUT);
        if stage >= 1 {
            assert!(self.log[3]["text"] == PROGRESS);
        }
        for start in events(&self.log, "tool_start") {
            let call = &frozen.unwrap()["tail"][0];
            assert!(start["name"] == call["name"] && start["call_id"] == call["call_id"]);
            assert!(start["args"] == call["arguments"]);
        }
        for end in events(&self.log, "tool_end") {
            let tail = &frozen.unwrap()["tail"];
            assert!(end["name"] == tail[0]["name"] && end["call_id"] == tail[1]["call_id"]);
            assert!(end["result"] == tail[1]["output"]);
            assert!(end["exit_code"].is_null());
        }
        for event in events(&self.log, "recovery") {
            assert_eq!(event["reason"], "interrupted tool call");
        }
    }
}

impl Image {
    fn generation(&self) -> u64 {
        self.meta["generation"].as_u64().unwrap()
    }

    fn check_checkpoint(&self, prefix: &Image, cut: u8) {
        let p = self.pending.as_ref().expect("missing pending checkpoint");
        assert_eq!(p["generation"], prefix.generation());
        assert_eq!(p["usage"], usage(8));
        assert_eq!(p["billing"]["provider"], crate::config::RESPONSES);
        assert_eq!(p["billing"]["model"], "local");
        assert_eq!(p["billing"]["auth"], "none");
        assert_eq!(p["billing"]["fallback"], true);
        assert!(p["billing"]["pricing"].is_null());
        assert_eq!(p["billing"]["window"], prefix.meta["context_window"]);
        assert_eq!(p["bash_calls"], 0);
        assert_eq!(p["tool_calls"], u64::from(cut != RESERVED));
        assert!(p["stamp"]["id"].as_str().is_some_and(|id| !id.is_empty()));
        assert!(p["stamp"]["ts"].is_number());
        assert_eq!(
            pair(p["tail"].as_array().unwrap()),
            if cut == RESERVED { 1 } else { 2 }
        );
    }

    // Normalize against the first posting already present at POST 2 and the
    // second stamp captured at loss. Neither is inferred from final totals.
    fn billing(&self, prefix: &Image, loss: Option<&Image>) -> [u64; 4] {
        let first = events(&prefix.log, "usage").first().copied();
        let second = loss.map(|s| &s.pending.as_ref().unwrap()["stamp"]);
        let distinct = first
            .zip(second)
            .is_some_and(|(a, b)| a["billing_id"] != b["id"]);
        assert_eq!(distinct, loss.is_some());
        let identity = |id: &Value| -> u64 {
            if id.is_null() {
                0
            } else if first.is_some_and(|a| *id == a["billing_id"]) {
                1
            } else if second.is_some_and(|b| *id == b["id"]) {
                2
            } else {
                panic!("unrecognized billing identity")
            }
        };
        let last = identity(&self.meta["last_billing_id"]);
        let receipt = &self.meta["billing_receipt"];
        let intent = identity(&receipt["billing_id"]);
        if !receipt.is_null() {
            charge(receipt, 2);
            assert_eq!(intent, 2);
            assert!(receipt["ts"] == second.unwrap()["ts"]);
            assert_eq!(receipt["request"], 2);
        }
        let mut order = 0;
        for (i, entry) in events(&self.log, "usage").into_iter().enumerate() {
            charge(entry, i as u64 + 1);
            assert_eq!(entry["kind"], "model_call");
            let code = identity(&entry["billing_id"]);
            assert_eq!(code, i as u64 + 1);
            order = 10 * order + code;
            if code == 1 {
                assert!(entry == first.unwrap());
                assert_eq!(entry["request"], 1);
            } else {
                assert!(entry["ts"] == second.unwrap()["ts"]);
                let saved = &loss.unwrap().meta["billing_receipt"];
                if saved.is_null() {
                    // Recovery calls account before any new Transport opens a
                    // trace. It must not attribute the debit to another POST.
                    assert!(entry.get("request").is_none());
                } else {
                    // Session::log adds time and kind to the saved event.
                    for (key, value) in saved.as_object().unwrap() {
                        assert!(
                            entry.get(key.as_str()) == Some(value),
                            "receipt field changed: {key}"
                        );
                    }
                }
            }
        }
        [last, intent, u64::from(distinct), order]
    }

    fn goal(&self, cut: u8, stage: u8) -> u64 {
        let m = &self.meta;
        let g = &m["thread_goal"];
        let committed = cut == DEBITED && stage >= 2;
        let charged = committed || stage >= 4;
        let calls = u64::from(stage >= 1) + u64::from(charged);
        assert_eq!(m["turn"], calls);
        assert_eq!(m["model_calls"], calls);
        assert_eq!(m["input_tokens"], 100 * calls);
        assert_eq!(m["cached_tokens"], 80 * calls);
        assert_eq!(m["cache_write_tokens"], 5 * calls);
        assert_eq!(m["output_tokens"], 7 * calls + u64::from(charged));
        assert_eq!(m["tool_calls"], u64::from(charged && cut != RESERVED));
        assert_eq!(m["bash_calls"], 0);
        if calls != 0 {
            assert_eq!(m["cost_known"], false);
            assert_eq!(m["usage_complete"], true);
        }
        assert!(g["objective"] == "check the receipt");
        assert_eq!(g["token_budget"], 100);
        assert_eq!(g["estimated"], false);
        assert_eq!(g["tokens_used"], 27 * calls + u64::from(charged));
        let status = match g["status"].as_str().unwrap() {
            "active" => 0,
            "paused" => 1,
            "complete" => 2,
            _ => panic!("unexpected goal state"),
        };
        assert_eq!(status, if committed { 2 } else { u64::from(stage >= 4) });
        // merge_turn(done=false) saves running. Only a still-active goal
        // goes through the subsequent stop(false) and idle metadata save.
        let idle = stage == 3 || (stage >= 4 && !committed);
        assert_eq!(m["status"], if idle { "idle" } else { "running" });
        status
    }
}

#[derive(Default)]
struct History {
    graph: bool,
    cut: u8,
    inputs: Vec<Vec<Value>>,
    samples: Vec<Image>,
    rows: Vec<Row>,
}

impl History {
    fn sample(&mut self, root: &Path, stage: u8, request: Option<&mut Request>) {
        let s = Image::capture(root);
        let held = request.is_some();
        assert_eq!(held, stage < 2);
        if let Some(req) = request {
            let input = s.request(req, self.inputs.len() + 1);
            if let Some(previous) = self.inputs.last() {
                assert!(input.starts_with(previous));
            }
            self.inputs.push(input);
        }
        let posts = self.inputs.len();
        assert_eq!(posts, if stage == 0 { 1 } else { 2 });
        s.check_transport(posts, held);
        if let Some(prior) = self.samples.last() {
            assert!(s.record == prior.record && s.directory == prior.directory);
            assert!(s.meta["session_id"] == prior.meta["session_id"]);
            assert!(s.items.starts_with(&prior.items));
            assert!(s.log.starts_with(&prior.log));
            assert!(s.transport.starts_with(&prior.transport));
            if stage == 5 {
                assert!(s.items == prior.items && s.meta == prior.meta);
            }
        }
        let first = self.samples.first().unwrap_or(&s);
        assert!(first.generation() > 0);
        let prefix = self.samples.get(1).unwrap_or(&s);
        if stage >= 1 {
            // One save for the answer, another for the developer reminder.
            assert_eq!(prefix.generation(), first.generation() + 2);
            assert!(prefix.items[1].get("id").is_some_and(Value::is_null));
        }
        let wire = self.inputs.last().unwrap();
        let common = s
            .wire_items()
            .iter()
            .zip(wire)
            .take_while(|(a, b)| a == b)
            .count();
        assert_eq!(common, wire.len());
        assert!(s.items.starts_with(&prefix.items));
        let loss = (stage >= 2).then(|| self.samples.get(2).unwrap_or(&s));
        let frozen = loss.map(|image| image.pending.as_ref().expect("missing loss checkpoint"));
        let present = s.pending.is_some();
        assert_eq!(present, matches!(stage, 2 | 3));
        if present {
            s.check_checkpoint(prefix, self.cut);
            assert!(s.pending.as_ref() == frozen);
        }
        let same_generation = frozen.is_some_and(|p| p["generation"] == s.meta["generation"]);
        assert_eq!(s.generation(), prefix.generation() + u64::from(stage >= 4));
        assert_eq!(same_generation, present);
        let suffix = &s.items[prefix.items.len()..];
        let pair_image = if stage >= 4 {
            assert!(suffix == frozen.unwrap()["tail"].as_array().unwrap().as_slice());
            pair(suffix)
        } else {
            assert!(suffix.is_empty());
            s.pending
                .as_ref()
                .map_or(0, |p| pair(p["tail"].as_array().unwrap()))
        };
        s.check_journal(self.cut, stage, frozen);
        let status = s.goal(self.cut, stage);
        let [last, receipt, distinct, order] = s.billing(prefix, loss);
        assert_eq!(last, s.meta["model_calls"].as_u64().unwrap());
        assert_eq!(
            receipt,
            if self.cut == DEBITED && stage == 2 {
                2
            } else {
                0
            }
        );
        let number = |key: &str| s.meta[key].as_u64().unwrap();
        self.rows.push([
            u64::from(self.graph),
            u64::from(self.cut),
            u64::from(stage),
            posts as u64,
            s.items.len() as u64,
            common as u64,
            pair_image,
            number("tool_calls"),
            number("model_calls"),
            number("output_tokens"),
            s.meta["thread_goal"]["tokens_used"].as_u64().unwrap(),
            status,
            last,
            receipt,
            distinct,
            u64::from(same_generation),
            u64::from(present),
            s.count("model_call"),
            s.count("goal_continuation"),
            order,
            s.count("tool_start"),
            s.count("tool_end"),
            s.count("recovery"),
            s.count("session"),
        ]);
        self.samples.push(s);
    }

    // Only the initial dispatch can make requests. Read every actual POST
    // while its reply is held. Timeouts never establish absence of traffic.
    fn dispatch(&mut self, root: &Path, server: &Server, stage: u8) {
        let cut = match stage {
            2 => self.cut,
            3 if self.cut == DEBITED => CLEARED,
            4 | 5 => 0,
            _ => panic!("invalid child stage"),
        };
        let mut process = Process(
            Command::new(env::current_exe().unwrap())
                .args(ARGS)
                .current_dir(root)
                .env_clear()
                .env("PATH", "/usr/bin:/bin")
                .env("HOME", root)
                .env("CODER_HOME", root)
                .env("TMPDIR", root)
                .env(CHILD, cut.to_string())
                .env(GRAPH, self.graph.to_string())
                .stdin(Stdio::piped())
                .stdout(Stdio::null())
                .spawn()
                .unwrap(),
        );
        let input = if stage == 2 { INPUT } else { "/goal" };
        writeln!(process.0.stdin.take().unwrap(), "{input}").unwrap();
        let clock = Instant::now();
        let exit = loop {
            if let Some(status) = process.0.try_wait().unwrap() {
                break status;
            }
            assert!(
                clock.elapsed() < Duration::from_secs(16),
                "mixed child watchdog at stage {stage}"
            );
            let Some(mut req) = server.recv_timeout(Duration::from_millis(10)).unwrap() else {
                continue;
            };
            assert_eq!(stage, 2, "reopen submitted a request");
            let (point, output, tokens) = match self.inputs.len() {
                0 => (0, progress(), 7),
                1 => (1, update(), 8),
                _ => panic!("extra POST"),
            };
            self.sample(root, point, Some(&mut req));
            let reply = json!({"status":"completed","output":[output],"usage":usage(tokens)});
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
        assert!(server.try_recv().unwrap().is_none(), "request left at exit");
        assert_eq!(self.inputs.len(), 2);
        self.sample(root, stage, None);
    }
}

#[test]
fn mixed_recovery() {
    if let Ok(value) = env::var(CHILD) {
        return child(value.parse().unwrap());
    }
    let mut rows = Vec::new();
    for graph in [false, true] {
        for cut in [RESERVED, RECORDED, DEBITED] {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path();
            let server = Server::http("127.0.0.1:0").unwrap();
            configure(root, &server, graph);
            let mut history = History {
                graph,
                cut,
                ..History::default()
            };
            history.dispatch(root, &server, 2);
            if cut == DEBITED {
                history.dispatch(root, &server, 3);
            }
            history.dispatch(root, &server, 4);
            history.dispatch(root, &server, 5);
            rows.extend(history.rows);
        }
    }
    assert_eq!(rows.len(), 32);
    crate::receipts::observe("mixedRecovery.json", &rows);
}
