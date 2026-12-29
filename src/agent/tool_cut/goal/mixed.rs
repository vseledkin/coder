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

// Append at module scope after mixed_recovery. Its existing exact-test child
// is the dispatch adapter; only this new parent emits the restart receipt.
fn restart_post(before: &Image, live: &Image, req: &mut Request) {
    assert_eq!(req.method(), &Method::Post);
    assert_eq!(req.url(), "/responses");
    assert!(!req.headers().iter().any(|h| h.field.equiv("authorization")));
    let header = req
        .headers()
        .iter()
        .find(|h| h.field.equiv("session_id"))
        .unwrap();
    let provider = uuid::Uuid::parse_str(header.value.as_str()).unwrap();
    assert!(!provider.is_nil() && before.meta["session_id"] == provider.simple().to_string());
    let mut raw = Vec::new();
    req.as_reader().read_to_end(&mut raw).unwrap();
    let packet: Value = serde_json::from_slice(&raw).unwrap();
    assert!(packet["prompt_cache_key"] == before.meta["session_id"]);
    assert!(packet["model"] == "local" && packet["stream"] == false && packet["store"] == false);
    assert!(packet["tools"] == json!(crate::goal::tools()));
    assert!(
        packet["tools"]
            .as_array()
            .unwrap()
            .iter()
            .map(|t| t["name"].as_str().unwrap())
            .eq(["get_goal", "update_goal"])
    );
    assert!(live.record == before.record && live.directory == before.directory);
    assert!(live.transport.starts_with(&before.transport) && live.log.starts_with(&before.log));
    assert!(live.meta["session_id"] == before.meta["session_id"]);
    live.check_transport(3, true);
    let post = &live.transport[4];
    assert!(
        post["bytes"] == raw.len() && post["sha"] == crate::session::hex(&Sha256::digest(&raw))
    );
    // Transport reuses the preceding request's three items. The old pair
    // has been merged by recovery but has not previously appeared on wire.
    assert!(post["keep"] == 3 && post["items"] == 6 && post["add"].as_array().unwrap().len() == 3);
    let input = packet["input"].as_array().unwrap();
    let prefix = before.wire_items();
    let Some([last]) = input.strip_prefix(prefix.as_slice()) else {
        panic!("restart must append one user to the recovered five-item history")
    };
    assert!(prefix.len() == 5 && *input == live.wire_items());
    let original = prefix[0]["content"][0]["text"].as_str().unwrap();
    let lead = original
        .strip_suffix("Token budget: 100; remaining: 100.")
        .unwrap();
    let prompt = format!("{lead}Token budget: 100; remaining: 45.");
    assert!(
        *last
            == json!({"type":"message","role":"user","content":[{"type":"input_text","text":prompt}]})
    );
    let [open, user, call] = &live.log[before.log.len()..] else {
        panic!("unexpected journal at restart POST")
    };
    assert!(open["type"] == "session" && open["resumed"] == true && open["id"] == before.record);
    assert!(
        user["type"] == "user" && user["text"] == prompt && user["recall_text"] == "/goal resume"
    );
    assert!(user["steered"] == false && user["queued"] == false);
    assert!(call["type"] == "model_call" && call["turn"] == post["turn"]);
    assert_eq!(live.generation(), before.generation() + 1);
    assert_eq!(live.meta["thread_goal"]["status"], "active");
    assert_eq!(live.meta["thread_goal"]["tokens_used"], 55);
    for key in [
        "model_calls",
        "turn",
        "last_billing_id",
        "tool_calls",
        "input_tokens",
        "cached_tokens",
        "cache_write_tokens",
        "output_tokens",
    ] {
        assert!(
            live.meta[key] == before.meta[key],
            "premature change: {key}"
        );
    }
}

// Unlike History::dispatch stages 4 and 5, send an explicit user command.
// A completed goal must reject the command, not just exit with no traffic.
fn restart_attempt(
    root: &Path,
    server: &Server,
    graph: bool,
    before: &Image,
) -> (Option<Image>, Image, bool) {
    use std::io::Read;
    let admit = match before.meta["thread_goal"]["status"].as_str().unwrap() {
        "paused" => true,
        "complete" => false,
        _ => panic!("unexpected restart state"),
    };
    let messages = || read(&Host::NativePrint.directory(root).join("messages.json"));
    let prior = messages();
    assert_eq!(
        prior.as_array().unwrap().len(),
        before.count("user") as usize
    );
    assert_eq!(prior[0]["recall_text"], INPUT);
    let mut process = Process(
        Command::new(env::current_exe().unwrap())
            .args(ARGS)
            .current_dir(root)
            .env_clear()
            .env("PATH", "/usr/bin:/bin")
            .env("HOME", root)
            .env("CODER_HOME", root)
            .env("TMPDIR", root)
            .env(CHILD, "0")
            .env(GRAPH, graph.to_string())
            .stdin(Stdio::piped())
            .stdout(Stdio::null())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap(),
    );
    let mut errors = process.0.stderr.take().unwrap();
    let diagnostic = std::thread::spawn(move || {
        let mut text = String::new();
        errors.read_to_string(&mut text).unwrap();
        let denial = "/goal failed, Goal complete. Set a new goal with /goal OBJECTIVE";
        (
            text.matches("/goal failed,").count(),
            text.matches(denial).count(),
        )
    });
    writeln!(process.0.stdin.take().unwrap(), "/goal resume").unwrap();
    let mut next = update();
    next["call_id"] = json!("restart");
    let reply = json!({"status":"completed","output":[next],"usage":usage(9)});
    let mut held = None;
    let clock = Instant::now();
    loop {
        if let Some(exit) = process.0.try_wait().unwrap() {
            assert!(exit.success());
            break;
        }
        assert!(
            clock.elapsed() < Duration::from_secs(16),
            "restart child watchdog"
        );
        let Some(mut req) = server.recv_timeout(Duration::from_millis(10)).unwrap() else {
            continue;
        };
        assert!(admit && held.is_none(), "unexpected restart POST");
        let live = Image::capture(root);
        restart_post(before, &live, &mut req);
        held = Some(live);
        req.respond(
            Response::from_string(reply.to_string())
                .with_header(Header::from_bytes("Content-Type", "application/json").unwrap()),
        )
        .unwrap();
    }
    assert!(
        server.try_recv().unwrap().is_none(),
        "POST left after child exit"
    );
    let (failures, denials) = diagnostic.join().unwrap();
    assert_eq!(failures, denials);
    assert_eq!(denials, usize::from(!admit));
    assert_eq!(held.is_some(), admit);
    let after = Image::capture(root);
    let added = after.log.strip_prefix(before.log.as_slice()).unwrap();
    assert!(
        added[0]["type"] == "session"
            && added[0]["id"] == before.record
            && added[0]["resumed"] == true
    );
    let saved = messages();
    if let Some(live) = &held {
        let mut kinds = vec![
            "session",
            "user",
            "model_call",
            "tool_start",
            "tool_end",
            "usage",
        ];
        if graph {
            kinds.push("sigil_graph");
        }
        kinds.push("result");
        assert!(added.iter().map(|e| e["type"].as_str().unwrap()).eq(kinds));
        let Some([message]) = saved
            .as_array()
            .unwrap()
            .strip_prefix(prior.as_array().unwrap().as_slice())
        else {
            panic!("missing explicit restart message")
        };
        assert!(
            message["items"] == 5
                && message["recall_text"] == "/goal resume"
                && message["text"] == added[1]["text"]
        );
        let Some([call, result]) = after.items.strip_prefix(live.items.as_slice()) else {
            panic!("expected a new singleton tool pair")
        };
        assert!(
            *call == next
                && added[3]["call_id"] == next["call_id"]
                && added[3]["name"] == next["name"]
        );
        assert!(added[3]["args"] == next["arguments"] && added[4]["call_id"] == next["call_id"]);
        assert!(
            *result
                == json!({"type":"function_call_output","call_id":"restart","output":added[4]["result"]})
        );
        let preview: Value = serde_json::from_str(result["output"].as_str().unwrap()).unwrap();
        assert!(
            preview["status"] == "complete"
                && preview["tokens_used"] == 84
                && preview["remaining_tokens"] == 16
        );
        assert!(preview["objective"] == "check the receipt" && preview["estimated"] == false);
        assert_eq!(after.generation(), live.generation() + 1);
        assert_eq!(after.meta["status"], "idle");
        assert_eq!(after.meta["thread_goal"]["status"], "complete");
        assert_eq!(after.meta["thread_goal"]["tokens_used"], 84);
        after.check_transport(3, false);
        let response = &after.transport[5];
        assert!(
            response["response"]
                == crate::session::hex(&Sha256::digest(serde_json::to_vec(&reply).unwrap()))
        );
        assert!(
            added[5]["request"] == response["n"]
                && added[5]["billing_id"] == after.meta["last_billing_id"]
        );
        if graph {
            assert!(
                added[6]["exit"] == "success"
                    && added[6]["revision"] == crate::program::FULL_REVISION
            );
        }
        let end = added.last().unwrap();
        assert!(end["status"] == "done" && end["session"] == before.record);
        for key in [
            "turn",
            "model_calls",
            "input_tokens",
            "cached_tokens",
            "cache_write_tokens",
            "output_tokens",
            "cost_known",
            "usage_complete",
        ] {
            assert!(
                end["usage"][key] == after.meta[key],
                "restart result mismatch: {key}"
            );
        }
    } else {
        assert_eq!(added.len(), 1);
        assert!(after.meta == before.meta && after.items == before.items && saved == prior);
        assert!(after.transport == before.transport);
    }
    (held, after, denials == 1)
}

#[test]
fn mixed_restart() {
    let mut rows: Vec<[u64; 28]> = Vec::new();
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
            let base = history.samples.last().unwrap();
            let frozen = history.samples[2].pending.as_ref().unwrap();
            let first = &history.samples[1].meta["last_billing_id"];
            let second = &frozen["stamp"]["id"];
            let (held, end, denied) = restart_attempt(root, &server, graph, base);
            assert_eq!(denied, cut == DEBITED);
            let (extra, final_image, refused) = restart_attempt(root, &server, graph, &end);
            assert!(extra.is_none() && refused);
            let merged = &history.samples[history.samples.len() - 2];
            let mut prior = merged;
            for (stage, image, denial) in [
                (4, Some(merged), false),
                (5, Some(base), false),
                (6, held.as_ref(), false),
                (7, Some(&end), denied),
                (8, Some(&final_image), refused),
            ] {
                let Some(s) = image else { continue };
                assert!(s.directory == prior.directory && s.record == prior.record);
                assert!(s.meta["session_id"] == prior.meta["session_id"]);
                assert!(s.items.starts_with(&prior.items) && s.log.starts_with(&prior.log));
                assert!(s.transport.starts_with(&prior.transport));
                assert!(s.pending.is_none() && s.meta["billing_receipt"].is_null());
                let goal = &s.meta["thread_goal"];
                let status = match goal["status"].as_str().unwrap() {
                    "active" => 0,
                    "paused" => 1,
                    "complete" => 2,
                    _ => panic!("unexpected goal state"),
                };
                assert!(
                    goal["objective"] == "check the receipt"
                        && goal["token_budget"] == 100
                        && goal["estimated"] == false
                );
                let charges = events(&s.log, "usage");
                let posted = cut != DEBITED && stage >= 7;
                let calls = 2 + u64::from(posted);
                assert_eq!(charges.len() as u64, calls);
                let mut order = 0;
                let mut requests = [0; 3];
                for (i, e) in charges.iter().enumerate() {
                    charge(e, i as u64 + 1);
                    let id = &e["billing_id"];
                    let class = if id == first {
                        1
                    } else if id == second {
                        2
                    } else {
                        3
                    };
                    assert_eq!(class, i as u64 + 1);
                    order = order * 10 + class;
                    if i == 1 && cut != DEBITED {
                        // No open transport during pending-only recovery.
                        assert!(e.get("request").is_none());
                    } else {
                        requests[i] = e["request"].as_u64().unwrap();
                        assert_eq!(requests[i], i as u64 + 1);
                        assert!(e["request"] == s.transport[2 * i + 1]["n"]);
                    }
                }
                let m = &s.meta;
                let running = m["status"] == "running";
                assert!(running || m["status"] == "idle");
                assert_eq!(running, cut == DEBITED || stage == 6);
                assert_eq!(s.count("model_call"), calls + u64::from(stage == 6));
                assert!(m["last_billing_id"] == charges.last().unwrap()["billing_id"]);
                assert!(m["turn"] == calls && m["model_calls"] == calls);
                assert!(m["usage_complete"] == true && m["cost_known"] == false);
                assert!(m["input_tokens"] == 100 * calls && m["cached_tokens"] == 80 * calls);
                assert!(
                    m["cache_write_tokens"] == 5 * calls
                        && m["output_tokens"] == if posted { 24 } else { 15 }
                );
                assert!(
                    m["bash_calls"] == 0
                        && m["tool_calls"] == u64::from(cut != RESERVED) + u64::from(posted)
                );
                let pair_kind = pair(&s.items[3..5]);
                assert!(s.items[3..5] == frozen["tail"].as_array().unwrap()[..]);
                let n =
                    |kind: &str| s.transport.iter().filter(|e| e["kind"] == kind).count() as u64;
                let resumes = events(&s.log, "user")
                    .iter()
                    .filter(|e| e["recall_text"] == "/goal resume")
                    .count();
                rows.push([
                    graph.into(),
                    cut.into(),
                    stage,
                    n("request"),
                    n("response"),
                    resumes as u64,
                    s.count("session"),
                    s.items.len() as u64,
                    s.generation() - base.generation(),
                    pair_kind,
                    m["model_calls"].as_u64().unwrap(),
                    goal["tokens_used"].as_u64().unwrap(),
                    status,
                    m["tool_calls"].as_u64().unwrap(),
                    charges.len() as u64,
                    requests[0],
                    requests[1],
                    requests[2],
                    order,
                    s.count("goal_continuation"),
                    s.count("tool_start"),
                    s.count("tool_end"),
                    s.count("recovery"),
                    s.count("sigil_graph"),
                    s.count("result"),
                    denial.into(),
                    running.into(),
                    s.count("model_call"),
                ]);
                prior = s;
            }
        }
    }
    assert_eq!(rows.len(), 28);
    crate::receipts::observe("mixedRestart.json", &rows);
}
