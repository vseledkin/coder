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
    editor(graph, None)
}

fn editor(
    graph: bool,
    cap: Option<u64>,
) -> (Fixture, &'static [&'static str], Peer, String, Value) {
    let f = Fixture::new();
    let cwd = f.home.path().join("project");
    fs::create_dir(&cwd).unwrap();
    let mut config = json!({"provider":"openai-responses","api_base":f.base,"auth":"none",
        "model":MODEL,"stream":false,"session_titles":"off","mid_turn_steering":false,
        "project_instructions":false,"shell_environment_policy":{"inherit":"none"}});
    let mut command = f.cmd(&[]);
    if let Some(cap) = cap {
        command.arg("--max-cost-usd").arg(format!("0.{cap:06}"));
        config["status_line"] = json!(false);
        config["progress_updates"] = json!(false);
        config["unbounded_connection_retries"] = json!(false);
        config["request_max_retries"] = json!(0);
        config["stream_max_retries"] = json!(0);
    }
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
    command.args(args);
    let registration = |mode: &str| {
        json!({"cwd":cwd,"mcpServers":[{"name":"counter","command":"/bin/sh",
            "args":["-c",WORKER],"env":[{"name":"EDITOR_COUNTER_MODE","value":mode}]}]})
    };
    let mut peer = Peer::start(command);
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

// A cost rejection and a failure in submit can have the same RPC code and
// zero new POSTs. Only the latter may have replaced the cancelled broker.
mod renewal {
    use super::*;
    use nix::{sys::stat::Mode, unistd::mkfifo};
    use sha2::{Digest, Sha256};
    use std::{
        io::ErrorKind,
        os::unix::fs::{FileTypeExt, MetadataExt, OpenOptionsExt},
        path::{Path, PathBuf},
        sync::mpsc,
        time::Duration,
    };
    use wait_timeout::ChildExt;

    const GATE: &str = "{ printf ready; IFS= read -r release; } < renewal-gate";
    const WAIT: Duration = Duration::from_secs(10);
    const QUOTE: u64 = 15_625;
    const NEXT: &str = "next counter";
    const RETRY: &str = "repaired counter";

    #[derive(Debug, PartialEq, Eq, Clone, Copy)]
    #[repr(u64)]
    enum Reply {
        End,
        Reached,
        Failed,
        Cancelled,
    }

    fn usage(n: usize) -> Value {
        json!({"input_tokens":40,"output_tokens":2,"cost_usd":0.015625,
            "input_tokens_details":{"cached_tokens":if n == 1 {8} else {0},"cache_write_tokens":0}})
    }

    fn micros(cost: &Value) -> u64 {
        (cost.as_f64().unwrap() * 1e6).round() as u64
    }

    fn digest(bytes: &[u8]) -> String {
        Sha256::digest(bytes)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect()
    }

    fn ordinal(line: &str) -> u64 {
        let n = line.trim().strip_prefix("live-").unwrap().parse().unwrap();
        assert!(n > 0);
        n
    }

    // Keep the old inode allocated, even if the publisher replaces the file.
    struct Marker {
        pin: fs::File,
        contents: String,
        socket: String,
        present: bool,
    }

    impl Marker {
        fn read(dir: &Path) -> Self {
            let pin = fs::File::open(dir.join(".state/acp-mcp.json")).unwrap();
            let contents = std::io::read_to_string(&pin).unwrap();
            let mut value: Value = serde_json::from_str(&contents).unwrap();
            let socket = value["socket"].take().as_str().unwrap().to_owned();
            assert!(
                !socket.is_empty()
                    && value["names"] == json!(["counter"])
                    && value["removed"] == json!([])
            );
            check_private(&value, &socket);
            let present = match fs::symlink_metadata(&socket) {
                Ok(meta) => {
                    assert!(meta.file_type().is_socket());
                    true
                }
                Err(e) => {
                    assert_eq!(e.kind(), ErrorKind::NotFound);
                    false
                }
            };
            Self {
                pin,
                contents,
                socket,
                present,
            }
        }
        fn identity(&self) -> (u64, u64) {
            let meta = self.pin.metadata().unwrap();
            (meta.dev(), meta.ino())
        }
        fn same(&self, other: &Self) -> bool {
            self.identity() == other.identity() && self.contents == other.contents
        }
    }

    fn records(path: PathBuf) -> Vec<Value> {
        fs::read_to_string(path)
            .unwrap()
            .lines()
            .map(|s| serde_json::from_str(s).unwrap())
            .collect()
    }

    #[derive(PartialEq)]
    struct Image {
        journal: Vec<Value>,
        trace: Vec<Value>,
        meta: Value,
        history: Value,
        messages: Value,
    }

    impl Image {
        fn events(&self, kind: &str) -> Vec<&Value> {
            self.journal.iter().filter(|e| e["type"] == kind).collect()
        }
        // Both error paths have opened the session, but neither submitted text.
        fn only_resume(&self, before: &Self) -> bool {
            matches!(self.journal.strip_prefix(before.journal.as_slice()), Some([e]) if e["type"]=="session" && e["resumed"]==true)
                && self.trace == before.trace
                && self.meta == before.meta
                && self.history == before.history
                && self.messages == before.messages
        }
        fn settled(&self, graph: bool, calls: usize) {
            let usage_rows = self.events("usage");
            assert_eq!(usage_rows.len(), calls);
            assert_eq!(self.events("model_call").len(), calls);
            assert_eq!(self.trace.len(), 2 * calls);
            let mut stamps = HashSet::new();
            for (i, row) in usage_rows.iter().enumerate() {
                let n = i + 1;
                let ask = &self.trace[2 * i];
                let answer = &self.trace[2 * i + 1];
                let expected = usage(n);
                assert!(ask["kind"] == "request" && ask["turn"] == n && ask["n"] == n);
                assert!(answer["kind"] == "response" && answer["n"] == n && answer["ok"] == true);
                assert!(answer["usage"] == expected && row["request"] == n && row["turn"] == n);
                let id = row["billing_id"].as_str().unwrap();
                assert!(!id.is_empty() && stamps.insert(id));
                for key in ["input_tokens", "output_tokens", "cost_usd"] {
                    assert!(row[key] == expected[key]);
                }
                for key in ["cached_tokens", "cache_write_tokens"] {
                    assert!(row[key] == expected["input_tokens_details"][key]);
                }
                assert!(row["provider_cost_usd"] == expected["cost_usd"]);
                for key in ["usage_complete", "cost_known", "cache_measured"] {
                    assert!(row[key] == true);
                }
            }
            let m = &self.meta;
            assert!(m["status"] == "idle" && m["model_calls"] == calls && m["turn"] == calls);
            assert!(m["last_billing_id"] == usage_rows.last().unwrap()["billing_id"]);
            assert!(m["input_tokens"] == 40 * calls && m["output_tokens"] == 2 * calls);
            assert!(m["cached_tokens"] == 8 && m["cache_write_tokens"] == 0);
            assert!(
                m["cost_known"] == true
                    && m["usage_complete"] == true
                    && m["billing_receipt"].is_null()
            );
            assert_eq!(micros(&m["cost_usd"]), calls as u64 * QUOTE);
            assert_eq!(m["cost_limit_extra_usd"].as_f64(), Some(0.0));
            let mut order =
                String::from("user model_call tool_start tool_end tool_start tool_end usage");
            if graph {
                order.push_str(" sigil_graph");
            }
            order.push_str(" interrupt result");
            if calls > 1 {
                order.push_str(
                    " user model_call tool_start tool_end usage model_call assistant usage",
                );
                if graph {
                    order.push_str(" sigil_graph");
                }
                order.push_str(" result");
            }
            let types = self
                .journal
                .iter()
                .map(|e| e["type"].as_str().unwrap())
                .filter(|&k| k != "session");
            assert!(types.eq(order.split_whitespace()));
            for (i, event) in self.events("sigil_graph").iter().enumerate() {
                assert!(event["exit"] == if i == 0 { "LoopbackFailure" } else { "success" });
                assert!(event["revision"] == digest(&fs::read(PROGRAM).unwrap()));
            }
            assert!(self.events("result")[0]["status"] == "interrupted");
            if calls > 1 {
                assert!(self.events("result")[1]["status"] == "done");
            }
        }
    }

    struct Trial<'a> {
        f: &'a Fixture,
        peer: Peer,
        sid: String,
        dir: PathBuf,
        original: Marker,
        posts: usize,
        tool_ids: HashSet<String>,
        repair: bool,
    }

    impl Trial<'_> {
        fn read(&self, file: &str) -> Value {
            serde_json::from_slice(&fs::read(self.dir.join(file)).unwrap()).unwrap()
        }
        fn trace(&self) -> Vec<Value> {
            records(
                self.f
                    .home
                    .path()
                    .join(format!("trace/{}/requests.jsonl", self.sid)),
            )
        }
        fn image(&self) -> Image {
            assert!(self.f.server.try_recv().unwrap().is_none());
            Image {
                journal: records(self.dir.join("log/journal.jsonl")),
                trace: self.trace(),
                meta: self.read(".state/meta.json"),
                history: self.read("transcript.json"),
                messages: self.read("messages.json"),
            }
        }
        fn prompt(&mut self, id: u64, question: &str) {
            self.peer.send(
                id,
                "session/prompt",
                json!({"sessionId":self.sid,"prompt":[{"type":"text","text":question}]}),
            );
        }
        fn frame(&self) -> Value {
            let msg = self.peer.rx.recv_timeout(WAIT).unwrap();
            assert!(msg["jsonrpc"] == "2.0");
            msg
        }
        fn result(&self, id: u64) -> Reply {
            let msg = self.frame();
            assert!(msg["id"] == id && msg.get("method").is_none());
            if let Some(error) = msg.get("error") {
                assert!(msg.get("result").is_none() && error["code"] == -32603);
                match error["message"].as_str().unwrap() {
                    "Session cost limit reached." => Reply::Reached,
                    "Coder could not complete this turn." => Reply::Failed,
                    _ => panic!("unexpected ACP error"),
                }
            } else {
                match msg["result"]["stopReason"].as_str().unwrap() {
                    "end_turn" => Reply::End,
                    "cancelled" => Reply::Cancelled,
                    _ => panic!("unexpected ACP stop"),
                }
            }
        }
        fn update(&self, kind: &str) -> Value {
            let mut msg = self.frame();
            assert!(
                msg.get("id").is_none()
                    && msg["method"] == "session/update"
                    && msg["params"]["sessionId"] == self.sid
            );
            let event = msg["params"]["update"].take();
            assert!(event["sessionUpdate"] == kind);
            event
        }
        fn start(&mut self, cmd: &str) -> String {
            let event = self.update("tool_call");
            assert!(event["status"] == "in_progress" && event["rawInput"]["command"] == cmd);
            let id = event["toolCallId"].as_str().unwrap().to_owned();
            assert!(!id.is_empty() && self.tool_ids.insert(id.clone()));
            id
        }
        fn output(&self, id: &str, status: &str) -> String {
            // Progress is cumulative and may arrive in more than one read.
            let mut prefix = String::new();
            loop {
                let event = self.update("tool_call_update");
                assert!(event["toolCallId"] == id);
                let value = event["content"][0]["content"]["text"].as_str().unwrap();
                if event["status"] == status && (status != "in_progress" || value == "ready") {
                    return value.to_owned();
                }
                assert!(
                    event["status"] == "in_progress"
                        && value.starts_with(&prefix)
                        && value.len() > prefix.len()
                );
                prefix = value.to_owned();
            }
        }
        fn exchange(&mut self, mut response: Value) -> Value {
            let mut req = self.f.request("/responses");
            assert!(
                req.method() == &tiny_http::Method::Post && header(&req, "Authorization").is_none()
            );
            let provider = uuid::Uuid::parse_str(header(&req, "session_id").unwrap()).unwrap();
            let mut raw = Vec::new();
            req.as_reader().read_to_end(&mut raw).unwrap();
            let body: Value = serde_json::from_slice(&raw).unwrap();
            self.posts += 1;
            let trace = self.trace();
            let ask = trace.last().unwrap();
            assert!(
                ask["kind"] == "request"
                    && ask["n"] == self.posts
                    && ask["bytes"] == raw.len()
                    && ask["sha"] == digest(&raw)
            );
            assert!(
                body["prompt_cache_key"] == provider.simple().to_string()
                    && body["prompt_cache_key"] == self.read(".state/meta.json")["session_id"]
            );
            assert!(
                body["model"] == MODEL
                    && body["stream"] == false
                    && body["store"] == false
                    && body["tools"].as_array().unwrap().len() == 1
                    && body["tools"][0]["name"] == "bash"
            );
            assert!(body["input"] == self.read("transcript.json")["items"]);
            if self.repair && self.posts > 1 {
                assert!(!body.to_string().contains(NEXT));
            }
            let active = Marker::read(&self.dir);
            assert!(active.present);
            check_private(&body, &self.original.socket);
            check_private(&body, &active.socket);
            let info = self.read("session.json");
            assert!(info["acp_mcp_names"] == json!(["counter"]));
            for value in [
                &info,
                &self.read("config.json"),
                &self.f.read("config.json"),
            ] {
                check_private(value, &active.socket);
            }

            response["usage"] = usage(self.posts);
            reply(req, 200, response);
            body["input"].as_array().unwrap().last().unwrap().clone()
        }
        fn count(&mut self, question: &str) -> u64 {
            let first = self.posts == 0;
            let exe = env!("CARGO_BIN_EXE_coder").replace('\'', "'\"'\"'");
            let command = format!("'{exe}' mcp call counter next");
            let mut response = bash(&command);
            response["output"][0]["call_id"] = json!(if first { "initial" } else { "again" });
            if first {
                response["output"]
                    .as_array_mut()
                    .unwrap()
                    .push(bash(GATE)["output"][0].take());
            }
            let user = self.exchange(response);
            assert!(user["role"] == "user");
            let content = user["content"][0]["text"].as_str().unwrap();
            if first {
                assert!(
                    content.contains("Available servers:\n- counter\n")
                        && content.trim_end().ends_with(question)
                );
            } else {
                assert!(content == question);
            }
            let id = self.start(&command);
            ordinal(&self.output(&id, "completed"))
        }
        fn finish(&mut self, id: u64, question: &str) -> (Reply, u64) {
            let count = self.count(question);
            let output = self.exchange(text("done"));
            assert!(output["type"] == "function_call_output" && output["call_id"] == "again");
            assert!(self.update("agent_message_chunk")["content"]["text"] == "done");
            let result = self.result(id);
            // Done is sent only after the worker has released its session.
            let image = self.image();
            let end = image.events("tool_end").pop().unwrap();
            assert!(
                end["call_id"] == "again"
                    && end["exit_code"] == 0
                    && end["result"] == output["output"]
            );
            let line = end["result"].as_str().unwrap().lines().next().unwrap();
            assert_eq!(ordinal(line), count);
            (result, count)
        }
        fn probe(&self) -> u64 {
            // A real session-bound CLI client, not an ACP prompt. This consumes
            // one count on a live worker and must never start a broker itself.
            let mut child = self
                .f
                .cmd(&["mcp", "call", "counter", "next", "--timeout", "5"])
                .env("CODER_SESSION", &self.dir)
                .spawn()
                .unwrap();
            if child.wait_timeout(WAIT).unwrap().is_none() {
                let _ = child.kill();
                let _ = child.wait();
                panic!("counter stalled");
            }
            let out = child.wait_with_output().unwrap();
            if out.status.success() {
                ordinal(std::str::from_utf8(&out.stdout).unwrap())
            } else {
                assert!(
                    out.status.code() == Some(1)
                        && out.stdout.is_empty()
                        && String::from_utf8_lossy(&out.stderr)
                            .contains("Please reconnect the ACP client")
                );
                0
            }
        }
    }

    struct Cancellation {
        initial: u64,
        pending: bool,
        cancelled: bool,
        stale: Marker,
        paid: Image,
    }

    fn cancel(t: &mut Trial<'_>, graph: bool) -> Cancellation {
        // The group opens the FIFO before printing. A silent writer prevents EOF.
        let gate = t.f.home.path().join("project/renewal-gate");
        mkfifo(&gate, Mode::S_IRUSR | Mode::S_IWUSR).unwrap();
        let reader = fs::OpenOptions::new()
            .read(true)
            .custom_flags(nix::libc::O_NONBLOCK)
            .open(&gate)
            .unwrap();
        let writer = fs::OpenOptions::new()
            .write(true)
            .custom_flags(nix::libc::O_NONBLOCK)
            .open(&gate)
            .unwrap();
        t.prompt(3, "hold counter");
        let initial = t.count("hold counter");
        assert_eq!(initial, 1);
        let tool = t.start(GATE);
        assert!(t.output(&tool, "in_progress") == "ready");
        let cue = Marker::read(&t.dir);
        assert!(cue.same(&t.original) && cue.present);
        let saved = t.read(".state/pending.json");
        let stamp = &saved["stamp"]["id"];
        let pending = saved["usage"] == usage(1) && stamp.as_str().is_some_and(|s| !s.is_empty());
        assert!(pending);
        let held = t.image();
        assert_eq!(held.events("user").len(), 1);
        assert_eq!(held.events("model_call").len(), 1);
        let starts = held.events("tool_start");
        assert_eq!(starts.len(), 2);
        assert!(starts[0]["call_id"] == "initial" && starts[1]["call_id"] == "edit");
        let ends = held.events("tool_end");
        assert_eq!(ends.len(), 1);
        assert!(ends[0]["call_id"] == "initial" && ends[0]["exit_code"] == 0);
        assert!(held.trace.len() == 2 && held.trace[1]["ok"] == true);
        assert!(held.trace[1]["usage"] == saved["usage"] && held.events("usage").is_empty());
        assert!(held.meta["model_calls"] == 0 && micros(&held.meta["cost_usd"]) == 0);
        let tail = saved["tail"].as_array().unwrap();
        assert_eq!(tail.len(), 4);
        for i in 0..2 {
            assert!(
                tail[i]["type"] == "function_call" && tail[i]["call_id"] == starts[i]["call_id"]
            );
            assert!(
                tail[i + 2]["type"] == "function_call_output"
                    && tail[i + 2]["call_id"] == tail[i]["call_id"]
            );
        }
        assert!(tail[2]["output"] == ends[0]["result"]);
        assert!(tail[2]["output"].as_str().unwrap().starts_with("live-1\n"));
        let missing = tail[3]["output"].as_str().unwrap();
        assert!(missing.starts_with("[harness] Interrupted before"));
        t.peer.send(0, "session/cancel", json!({"sessionId":t.sid}));
        assert!(t.output(&tool, "failed") == "bash: Interrupted");
        let cancelled = t.result(3) == Reply::Cancelled;
        assert!(cancelled);
        drop((reader, writer));
        let stale = Marker::read(&t.dir);
        assert!(stale.same(&t.original) && !stale.present);
        let paid = t.image();
        paid.settled(graph, 1);
        assert!(paid.journal.starts_with(&held.journal) && paid.trace == held.trace);
        assert!(
            paid.events("usage")[0]["billing_id"] == *stamp
                && !t.dir.join(".state/pending.json").try_exists().unwrap()
        );
        let items = paid.history["items"].as_array().unwrap();
        let end = paid.events("tool_end")[1];
        assert!(
            end["call_id"] == "edit"
                && end["exit_code"].is_null()
                && end["result"] == "bash: Interrupted"
        );
        assert!(items.len() == 6 && items[1..4] == tail[..3]);
        assert!(items[4]["output"] == end["result"] && items[4]["call_id"] == "edit");
        let note = "[harness] the user interrupted your previous turn.";
        assert!(items[5]["role"] == "developer" && items[5]["content"][0]["text"] == note);

        Cancellation {
            initial,
            pending,
            cancelled,
            stale,
            paid,
        }
    }

    pub(super) fn run(graph: bool, cap: u64, wrong: bool) -> [u64; 16] {
        let (f, _, peer, sid, _) = editor(graph, Some(cap));
        assert!(f.server.try_recv().unwrap().is_none());
        assert!(peer.events.is_empty());
        let dir = f.home.path().join("sessions").join(&sid);
        let original = Marker::read(&dir);
        assert!(original.present);
        let mut t = Trial {
            f: &f,
            peer,
            sid,
            dir,
            original,
            posts: 0,
            tool_ids: HashSet::new(),
            repair: wrong,
        };
        let Cancellation {
            initial,
            pending,
            cancelled,
            stale,
            paid,
        } = cancel(&mut t, graph);

        // A regular object passes layout checks, but submit requires an array.
        let index = t.dir.join("messages.json");
        let bytes = fs::read(&index).unwrap();
        if wrong {
            fs::write(&index, b"{}").unwrap();
        }
        let before = t.image();
        if wrong {
            assert!(before.messages == json!({}));
        } else {
            assert!(before == paid);
        }
        let posts = t.posts;
        assert_eq!(posts, 1);
        let room = cap > QUOTE;
        t.prompt(4, NEXT);
        let (reply4, mut next) = if room && !wrong {
            t.finish(4, NEXT)
        } else {
            (t.result(4), 0)
        };
        let current = Marker::read(&t.dir);
        let after = t.image();
        let changed = current.identity() != t.original.identity();
        let posts4 = t.posts - posts;
        let usage4 = after.events("usage").len() - before.events("usage").len();
        assert_eq!(changed, room);
        assert_eq!(current.present, room);
        if !room {
            assert!(current.same(&stale));
        }
        if room && !wrong {
            assert_eq!((reply4, next, posts4, usage4), (Reply::End, 1, 2, 2));
        } else {
            assert_eq!(reply4, if room { Reply::Failed } else { Reply::Reached });
            assert!(after.only_resume(&before) && posts4 == 0 && usage4 == 0);
        }
        if wrong {
            fs::write(&index, &bytes).unwrap();
            assert!(fs::read(&index).unwrap() == bytes);
        }
        let restored = t.image();
        if wrong {
            assert!(restored.only_resume(&paid));
        }
        let probe = t.probe();
        // Fresh worker after failed submit; normal success already consumed one.
        let expected = match (room, wrong) {
            (false, _) => 0,
            (true, true) => 1,
            (true, false) => 2,
        };
        assert_eq!(probe, expected);
        assert!(t.image() == restored);
        if room && wrong {
            t.prompt(5, RETRY);
            let (reply5, count) = t.finish(5, RETRY);
            assert_eq!((reply5, count), (Reply::End, 2));
            next = count;
        }
        let final_state = t.image();
        if wrong || !room {
            let observed = json!([
                final_state.history,
                final_state.meta,
                final_state.messages,
                final_state.journal
            ]);
            assert!(!observed.to_string().contains(NEXT));
        }
        assert!(final_state.journal.starts_with(&paid.journal));
        assert!(final_state.trace.starts_with(&paid.trace));
        assert!(final_state.meta["session_id"] == paid.meta["session_id"]);
        final_state.settled(graph, t.posts);
        assert_eq!(micros(&final_state.meta["cost_usd"]), cap);
        assert!(!t.dir.join(".state/pending.json").try_exists().unwrap());
        let binding = Marker::read(&t.dir);
        assert!(binding.same(&current) && binding.present == current.present);
        t.prompt(6, "denied counter");
        let denied = t.result(6) == Reply::Reached;
        let last = Marker::read(&t.dir);
        let preserved = denied
            && binding.same(&last)
            && binding.present == last.present
            && t.image().only_resume(&final_state);
        assert!(preserved);
        // Keep the real receiver alive while Peer closes stdin and reaps ACP.
        let rx = std::mem::replace(&mut t.peer.rx, mpsc::channel().1);
        drop(t.peer);
        assert!(matches!(
            rx.recv_timeout(WAIT),
            Err(mpsc::RecvTimeoutError::Disconnected)
        ));
        assert!(f.server.try_recv().unwrap().is_none());
        [
            graph.into(),
            cap,
            wrong.into(),
            initial,
            pending.into(),
            cancelled.into(),
            stale.present.into(),
            micros(&paid.meta["cost_usd"]),
            reply4 as u64,
            changed.into(),
            current.present.into(),
            posts4 as u64,
            usage4 as u64,
            probe,
            next,
            preserved.into(),
        ]
    }
}

#[test]
fn renewal_spending() {
    let mut rows = Vec::new();
    for graph in [false, true] {
        for cap in [15_625, 46_875] {
            for wrong in [false, true] {
                rows.push(renewal::run(graph, cap, wrong));
            }
        }
    }
    assert_eq!(rows.len(), 8);
    receipts::observe("editorRenewal.json", &rows);
}
