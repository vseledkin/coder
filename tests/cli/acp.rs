//! Exercise ACP over a real pair of editor pipes.

// Rust guideline compliant 2026-08-12

use super::{Fixture, bash, body, reply, text};
use serde_json::{Value, json};
use std::{
    fs,
    io::{BufRead, BufReader, Write},
    process::{Child, Stdio},
    sync::mpsc,
    time::Duration,
};
use wait_timeout::ChildExt;
pub(super) struct Peer {
    child: Child,
    pub(super) rx: mpsc::Receiver<Value>,
    pub(super) events: Vec<Value>,
}
impl Drop for Peer {
    fn drop(&mut self) {
        self.child.stdin.take();
        if self
            .child
            .wait_timeout(Duration::from_secs(5))
            .unwrap()
            .is_none()
        {
            let _ = self.child.kill();
            let _ = self.child.wait();
            panic!("ACP did not exit")
        }
    }
}
impl Peer {
    fn new(f: &Fixture) -> Self {
        Self::start(f.cmd(&["acp", "--allow-bash", "--api-base", &f.base]))
    }
    pub(super) fn start(mut command: std::process::Command) -> Self {
        let mut child = command.stdin(Stdio::piped()).spawn().unwrap();
        let stdout = child.stdout.take().unwrap();
        let (tx, rx) = mpsc::channel();
        std::thread::spawn(move || {
            for line in BufReader::new(stdout).lines().map_while(Result::ok) {
                tx.send(serde_json::from_str(&line).unwrap()).unwrap();
            }
        });
        let mut peer = Self {
            child,
            rx,
            events: vec![],
        };
        peer.send(1, "initialize", json!({"protocolVersion":1}));
        assert_eq!(peer.until(1)["result"]["protocolVersion"], 1);
        peer
    }
    pub(super) fn send(&mut self, id: u64, method: &str, params: Value) {
        let mut msg = json!({"jsonrpc":"2.0","method":method,"params":params});
        if id > 0 {
            msg["id"] = json!(id);
        }
        writeln!(self.child.stdin.as_mut().unwrap(), "{msg}").unwrap();
    }
    pub(super) fn until(&mut self, id: u64) -> Value {
        loop {
            let msg = self.rx.recv_timeout(Duration::from_secs(5)).unwrap();
            if msg["id"] == id {
                return msg;
            }
            assert_eq!(msg["method"], "session/update", "{msg}");
            self.events.push(msg["params"]["update"].clone());
        }
    }
}
#[test]
fn cancelled_stream_survives_reload_and_export_once() {
    let f = Fixture::new();
    let mut p = Peer::new(&f);
    p.send(
        2,
        "session/new",
        json!({"cwd":f.home.path(),"mcpServers":[]}),
    );
    let sid = p.until(2)["result"]["sessionId"].clone();
    let prompt = |text: &str| json!({"sessionId":sid,"prompt":[{"type":"text","text":text}]});
    p.send(3, "session/prompt", prompt("start"));
    let mut req = f.request("/responses");
    let _ = body(&mut req);
    let mut stream = req.into_writer();
    let chunk = json!({"type":"response.output_text.delta","delta":"visible fragment\n"});
    write!(stream, "HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nConnection: close\r\n\r\ndata: {chunk}\n\n").unwrap();
    stream.flush().unwrap();
    loop {
        let msg = p.rx.recv_timeout(Duration::from_secs(5)).unwrap();
        if msg["params"]["update"]["content"]["text"] == "visible fragment\n" {
            break;
        }
    }
    p.send(0, "session/cancel", json!({"sessionId":sid}));
    assert_eq!(p.until(3)["result"]["stopReason"], "cancelled");
    drop(stream);
    drop(p);

    let mut p = Peer::new(&f);
    p.send(
        4,
        "session/load",
        json!({"sessionId":sid,"cwd":f.home.path(),"mcpServers":[]}),
    );
    assert_eq!(p.until(4)["result"], json!({}));
    assert_eq!(
        p.events
            .iter()
            .filter(|e| e["content"]["text"] == "visible fragment")
            .count(),
        1
    );
    let meta = f.read(&format!(
        "sessions/{}/.state/meta.json",
        sid.as_str().unwrap()
    ));
    assert_eq!(meta["status"], "idle");
    assert!(meta["finish_summary"].is_null());
    p.send(5, "session/prompt", prompt("go on"));
    let mut req = f.request("/responses");
    let input = body(&mut req)["input"].to_string();
    assert_eq!(input.matches("visible fragment").count(), 1);
    assert!(input.contains("the user interrupted your previous turn"));
    reply(req, 200, text("continued"));
    assert_eq!(p.until(5)["result"]["stopReason"], "end_turn");
    drop(p);
    let md = super::success(
        f.cmd(&["sessions", "export", sid.as_str().unwrap()])
            .spawn()
            .unwrap(),
    );
    assert_eq!(md.matches("visible fragment").count(), 1);
    assert!(
        md.contains("visible fragment\n\n> Interrupted\n\n## You\n\ngo on"),
        "{md}"
    );
}

#[test]
fn sigil_session_isolation() {
    const PROGRAM: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl");
    const PARTIAL: &str = "alpha fragment";
    const NOTE: &str = "[harness] the user interrupted your previous turn.";

    let run = |graph: bool| {
        let f = Fixture::new();
        fs::write(
            f.home.path().join("config.json"),
            json!({"api_base":f.base,"auth":"none","model":"custom",
                "session_titles":"off","mid_turn_steering":false})
            .to_string(),
        )
        .unwrap();
        let args = if graph {
            ["acp", "--program", PROGRAM]
        } else {
            ["acp", "--context-policy", "full"]
        };
        let start = || Peer::start(f.cmd(&args));
        let prompt =
            |sid: &str, text: &str| json!({"sessionId":sid,"prompt":[{"type":"text","text":text}]});
        let mut requests = Vec::new();
        let mut request = || {
            let mut req = f.request("/responses");
            let sent = body(&mut req);
            assert_eq!(sent["tools"], json!([]));
            requests.push(sent);
            req
        };
        let answer = |req, value: &str| {
            let mut response = text(value);
            response["usage"] = json!({"input_tokens":40,"input_tokens_details":{"cached_tokens":8},"output_tokens":2});
            reply(req, 200, response);
        };
        // Peer::until keeps only the inner update, so check routing on the wire.
        let chunk = |p: &Peer, sid: &str, value: &str| {
            let msg = p.rx.recv_timeout(Duration::from_secs(5)).unwrap();
            assert_eq!(msg["method"], "session/update");
            assert_eq!(msg["params"]["sessionId"], sid);
            assert_eq!(
                msg["params"]["update"]["sessionUpdate"],
                "agent_message_chunk"
            );
            assert_eq!(msg["params"]["update"]["content"]["text"], value);
        };
        let stop = |p: &mut Peer, id, reason: &str| {
            let reply = p.until(id);
            let actual = &reply["result"]["stopReason"];
            assert_eq!(actual, reason, "{reply}");
            usize::from(actual == reason)
        };
        let mut p = start();
        let [a, b] = [2, 3].map(|id| {
            p.send(
                id,
                "session/new",
                json!({"cwd":f.home.path(),"mcpServers":[]}),
            );
            p.until(id)["result"]["sessionId"]
                .as_str()
                .unwrap()
                .to_owned()
        });
        assert_ne!(a, b);
        p.send(4, "session/prompt", prompt(&a, "start alpha"));
        let mut stream = request().into_writer();
        let delta = json!({"type":"response.output_text.delta","delta":format!("{PARTIAL}\n")});
        write!(stream, "HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nConnection: close\r\n\r\ndata: {delta}\n\n").unwrap();
        stream.flush().unwrap();
        chunk(&p, &a, &format!("{PARTIAL}\n"));

        // Keep both transports open until the editor acknowledges only A's cancellation.
        p.send(5, "session/prompt", prompt(&b, "start beta"));
        let pending = request();
        p.send(0, "session/cancel", json!({"sessionId":a}));
        let cancelled = stop(&mut p, 4, "cancelled");
        drop(stream);
        answer(pending, "beta done");
        chunk(&p, &b, "beta done");
        let finished_b = stop(&mut p, 5, "end_turn");
        assert!(p.events.is_empty());
        drop(p);

        let mut p = start();
        p.send(
            6,
            "session/load",
            json!({"sessionId":a,"cwd":f.home.path(),"mcpServers":[]}),
        );
        assert_eq!(p.until(6)["result"], json!({}));
        let before = f.read(&format!("sessions/{a}/.state/meta.json"));
        assert_eq!(before["status"], "idle");
        assert_eq!(before["model_calls"], 0);
        let replayed = p
            .events
            .iter()
            .filter(|e| e["content"]["text"] == PARTIAL)
            .count();
        assert_eq!(p.events.len(), 2);
        assert_eq!(p.events[0]["content"]["text"], "start alpha");
        assert_eq!(p.events[1]["sessionUpdate"], "agent_message_chunk");
        p.send(7, "session/prompt", prompt(&a, "resume alpha"));
        answer(request(), "alpha done");
        chunk(&p, &a, "alpha done");
        let finished_a = stop(&mut p, 7, "end_turn");
        assert_eq!(p.events.len(), 2);
        drop(p);
        assert!(f.server.try_recv().unwrap().is_none());

        let md = super::success(f.cmd(&["sessions", "export", &a]).spawn().unwrap());
        assert!(md.contains(&format!(
            "{PARTIAL}\n\n> Interrupted\n\n## You\n\nresume alpha"
        )));
        assert!(!md.contains("beta"));
        let resumed = requests[2]["input"].to_string();
        assert_eq!(
            requests[0]["prompt_cache_key"],
            requests[2]["prompt_cache_key"]
        );
        assert_ne!(
            requests[0]["prompt_cache_key"],
            requests[1]["prompt_cache_key"]
        );

        let mut graph_events = 0;
        let mut successes = 0;
        let [usage_a, usage_b] = [(&a, &requests[0]), (&b, &requests[1])].map(|(sid, first)| {
            let root = format!("sessions/{sid}");
            let meta = f.read(&format!("{root}/.state/meta.json"));
            assert_eq!(meta["status"], "idle");
            assert!(meta["finish_summary"].is_null());
            assert_eq!(meta["model_calls"], 1);
            let transcript = f.read(&format!("{root}/transcript.json"));
            let items = transcript["items"].as_array().unwrap();
            assert!(first["prompt_cache_key"].is_string());
            assert_eq!(first["prompt_cache_key"], meta["session_id"]);
            assert_eq!(first["input"].as_array().unwrap(), &items[..1]);
            let foreign = if sid == &a { "beta" } else { "alpha" };
            assert!(!transcript.to_string().contains(foreign));
            let raw =
                fs::read_to_string(f.home.path().join(&root).join("log/journal.jsonl")).unwrap();
            assert!(!raw.contains(foreign));
            let events: Vec<Value> = raw
                .lines()
                .map(|line| serde_json::from_str(line).unwrap())
                .collect();
            let fields = |kind: &str, key: &str| {
                events
                    .iter()
                    .filter(|e| e["type"] == kind)
                    .map(|e| e[key].as_str().unwrap())
                    .collect::<Vec<_>>()
            };
            let texts: Vec<_> = items
                .iter()
                .map(|item| item["content"][0]["text"].as_str().unwrap())
                .collect();
            let interrupted = events.iter().filter(|e| e["type"] == "interrupt").count();
            assert_eq!(interrupted, usize::from(sid == &a));
            if sid == &a {
                assert_eq!(
                    texts,
                    ["start alpha", PARTIAL, NOTE, "resume alpha", "alpha done"]
                );
                assert_eq!(requests[2]["input"].as_array().unwrap(), &items[..4]);
                assert_eq!(fields("user", "text"), ["start alpha", "resume alpha"]);
                assert_eq!(fields("assistant", "text"), [PARTIAL, "alpha done"]);
                assert_eq!(fields("result", "status"), ["interrupted", "done"]);
            } else {
                assert_eq!(texts, ["start beta", "beta done"]);
                assert_eq!(fields("user", "text"), ["start beta"]);
                assert_eq!(fields("assistant", "text"), ["beta done"]);
                assert_eq!(fields("result", "status"), ["done"]);
            }
            let turns = fields("sigil_graph", "exit");
            if graph && sid == &a {
                assert_eq!(turns, ["LoopbackFailure", "success"]);
            } else if graph {
                assert_eq!(turns, ["success"]);
            } else {
                assert!(turns.is_empty());
            }
            graph_events += turns.len();
            successes += turns.into_iter().filter(|&exit| exit == "success").count();
            let calls: Vec<_> = events.iter().filter(|e| e["type"] == "usage").collect();
            assert_eq!(calls.len(), 1);
            let call = calls[0];
            assert_eq!(call["cache_measured"], true);
            assert!(call["cost_usd"].is_null());
            for record in [call, &meta] {
                assert_eq!(record["input_tokens"], 40);
                assert_eq!(record["cached_tokens"], 8);
                assert_eq!(record["output_tokens"], 2);
                assert_eq!(record["cost_known"], false);
            }
            calls.len()
        });
        let common = [
            requests.len(),
            cancelled,
            finished_b,
            replayed,
            resumed.matches(PARTIAL).count(),
            md.matches(PARTIAL).count(),
            finished_a,
            usage_a,
            usage_b,
        ];
        (common, [graph_events, successes])
    };
    let (native, native_events) = run(false);
    let (graph, graph_events) = run(true);
    assert_eq!(native_events, [0, 0]);
    assert_eq!(graph_events, [3, 2]);
    assert_eq!(graph, native);
    assert_eq!(graph, [3, 1, 1, 1, 1, 1, 1, 1, 1]);
    let mut row = graph.to_vec();
    row.extend(graph_events);
    super::receipts::observe("sigilAcp.json", &[row]);
}

#[test]
fn editor_image_tool_replay_and_cancellation() {
    let f = Fixture::new();
    let work = f.home.path().join("project");
    fs::create_dir(&work).unwrap();
    let mut p = Peer::new(&f);
    p.send(2, "session/new", json!({"cwd":work,"mcpServers":[]}));
    let sid = p.until(2)["result"]["sessionId"].clone();
    assert!(sid.is_string());
    let png = "iVBORw0KGgo=";
    let task = json!({"sessionId":sid,"prompt":[{"type":"text","text":"look"},{"type":"resource","resource":{"uri":"file:///snippet","text":"embedded"}},{"type":"image","mimeType":"image/png","data":png}]});
    p.send(3, "session/prompt", task.clone());
    let mut req = f.request("/responses");
    let data = body(&mut req);
    assert!(
        data["input"][0]["content"][0]["text"]
            .as_str()
            .unwrap()
            .contains("embedded")
    );
    assert_eq!(
        data["input"][0]["content"][1]["image_url"],
        format!("data:image/png;base64,{png}")
    );
    reply(req, 200, bash("printf proof > result"));
    reply(f.request("/responses"), 200, text("ready"));
    assert_eq!(p.until(3)["result"]["stopReason"], "end_turn");
    assert_eq!(fs::read_to_string(work.join("result")).unwrap(), "proof");
    assert!(
        p.events
            .iter()
            .any(|e| e["sessionUpdate"] == "tool_call_update" && e["status"] == "completed")
    );
    drop(p);
    let mut p = Peer::new(&f);
    p.send(
        4,
        "session/load",
        json!({"cwd":work,"mcpServers":[],"sessionId":sid}),
    );
    assert_eq!(p.until(4)["result"], json!({}));
    assert!(p.events.iter().any(|e| e["content"]["data"] == png));
    assert!(p.events.iter().any(|e| e["content"]["text"] == "ready"));
    p.send(5, "session/prompt", task.clone());
    let _waiting = f.request("/responses");
    p.send(6, "session/prompt", task.clone());
    assert_eq!(p.until(6)["error"]["code"], -32000);
    p.send(0, "session/cancel", json!({"sessionId":sid}));
    assert_eq!(p.until(5)["result"]["stopReason"], "cancelled");
    p.send(7, "session/prompt", task);
    reply(f.request("/responses"), 200, text("continued"));
    assert_eq!(p.until(7)["result"]["stopReason"], "end_turn");
}
#[test]
fn editor_private_mcp_and_validation() {
    let f = Fixture::new();
    let mut p = Peer::new(&f);
    p.send(
        2,
        "session/load",
        json!({"cwd":f.home.path(),"mcpServers":[],"sessionId":"../"}),
    );
    assert_eq!(p.until(2)["error"]["code"], -32602);
    let script = r#"while read -r line; do
case "$line" in
*notifications*) ;;
*initialize*) echo '{"jsonrpc":"2.0","id":1,"result":{}}';;
*) printf '{"jsonrpc":"2.0","id":2,"result":{"content":[{"type":"text","text":"%s"}]}}\n' "$FAKE_TOKEN";;
esac; done"#;
    p.send(3,"session/new",json!({"cwd":f.home.path(),"mcpServers":[{"name":"host","command":"/bin/sh","args":["-c",script],"env":[{"name":"FAKE_TOKEN","value":"literal-\u{24}{HOME}"}]}]}));
    let sid = p.until(3)["result"]["sessionId"]
        .as_str()
        .unwrap()
        .to_string();
    p.send(
        4,
        "session/prompt",
        json!({"sessionId":sid,"prompt":[{"type":"text","text":"test server"}]}),
    );
    let mut req = f.request("/responses");
    let data = body(&mut req);
    assert!(data.to_string().contains("host") && !data.to_string().contains("FAKE_TOKEN"));
    reply(
        req,
        200,
        bash(&format!(
            "'{}' mcp call host echo",
            env!("CARGO_BIN_EXE_coder")
        )),
    );
    let mut req = f.request("/responses");
    let data = body(&mut req);
    assert!(data.to_string().contains("literal-\u{24}{HOME}"), "{data}");
    reply(req, 200, text("done"));
    assert_eq!(p.until(4)["result"]["stopReason"], "end_turn");
    for name in ["session.json", "config.json", ".state/acp-mcp.json"] {
        let cfg = f.read(&format!("sessions/{sid}/{name}"));
        assert!(!cfg.to_string().contains("FAKE_TOKEN"));
    }
}

#[test]
fn editor_concurrent_projects_cancel_only_the_target_shell() {
    let f = Fixture::new();
    let mut p = Peer::new(&f);
    let mut sessions = Vec::new();
    for (i, folder) in ["one", "two"].iter().enumerate() {
        let cwd = f.home.path().join(folder);
        fs::create_dir(&cwd).unwrap();
        let id = 2 + i as u64;
        p.send(id, "session/new", json!({"cwd":cwd,"mcpServers":[]}));
        sessions.push(p.until(id)["result"]["sessionId"].clone());
    }
    p.send(
        4,
        "session/prompt",
        json!({"sessionId":sessions[0],"prompt":[{"type":"text","text":"hold"}]}),
    );
    reply(
        f.request("/responses"),
        200,
        bash("echo $$ > my.pid; printf ready; sleep 30"),
    );
    loop {
        let update = p.rx.recv_timeout(Duration::from_secs(4)).unwrap();
        if update["params"]["update"]["content"][0]["content"]["text"] == "ready" {
            break;
        }
    }
    let pid: i32 = fs::read_to_string(f.home.path().join("one/my.pid"))
        .unwrap()
        .trim()
        .parse()
        .unwrap();
    p.send(
        5,
        "session/prompt",
        json!({"sessionId":sessions[1],"prompt":[{"type":"text","text":"write in two"}]}),
    );
    reply(f.request("/responses"), 200, bash("echo two > marker"));
    reply(f.request("/responses"), 200, text("done"));
    assert_eq!(p.until(5)["result"]["stopReason"], "end_turn");
    assert!(f.home.path().join("two/marker").exists());
    assert!(!f.home.path().join("one/marker").exists());
    p.send(0, "session/cancel", json!({"sessionId":sessions[0]}));
    assert_eq!(p.until(4)["result"]["stopReason"], "cancelled");
    assert_eq!(
        nix::sys::signal::kill(nix::unistd::Pid::from_raw(pid), None),
        Err(nix::errno::Errno::ESRCH)
    );
}

#[test]
fn editor_session_keeps_the_same_mcp_worker_across_prompts() {
    let f = Fixture::new();
    let mut peer = Peer::new(&f);
    let script = r#"n=1
while read -r line; do
case "$line" in
*notifications*) ;;
*initialize*) echo '{"jsonrpc":"2.0","id":1,"result":{}}';;
*) n=$((n+1)); printf '{"jsonrpc":"2.0","id":%s,"result":{"content":[{"type":"text","text":"count-%s"}]}}\n' "$n" "$n";;
esac; done"#;
    peer.send(2,"session/new",json!({"cwd":f.home.path(),"mcpServers":[{"name":"host","command":"/bin/sh","args":["-c",script],"env":[]}]}));
    let sid = peer.until(2)["result"]["sessionId"].clone();
    for id in [3, 4] {
        peer.send(
            id,
            "session/prompt",
            json!({"sessionId":sid,"prompt":[{"type":"text","text":"count"}]}),
        );
        reply(
            f.request("/responses"),
            200,
            bash(&format!(
                "'{}' mcp call host echo",
                env!("CARGO_BIN_EXE_coder")
            )),
        );
        let mut req = f.request("/responses");
        let b = body(&mut req);
        let last = b["input"]
            .as_array()
            .unwrap()
            .iter()
            .rev()
            .find(|i| i["type"] == "function_call_output")
            .unwrap();
        assert!(
            last["output"]
                .as_str()
                .unwrap()
                .contains(&format!("count-{}", id - 1)),
            "{last}"
        );
        reply(req, 200, text("done"));
        assert_eq!(peer.until(id)["result"]["stopReason"], "end_turn");
        if id == 3 {
            let mut other = Peer::new(&f);
            other.send(
                2,
                "session/load",
                json!({"sessionId":sid,"cwd":f.home.path(),"mcpServers":[]}),
            );
            assert!(other.until(2)["error"].is_object());
        }
    }
}

#[test]
fn editor_reports_refusal_and_can_continue() {
    let f = Fixture::new();
    let mut peer = Peer::new(&f);
    peer.send(
        2,
        "session/new",
        json!({"cwd":f.home.path(),"mcpServers":[]}),
    );
    let id = peer.until(2)["result"]["sessionId"].clone();
    let prompt = json!({"sessionId":id,"prompt":[{"type":"text","text":"hello"}]});
    peer.send(3, "session/prompt", prompt.clone());
    reply(
        f.request("/responses"),
        200,
        json!({"status":"completed","output":[{"type":"message","content":[{"type":"refusal","refusal":"Declined."}]}]}),
    );
    assert_eq!(peer.until(3)["result"]["stopReason"], "refusal");
    peer.send(4, "session/prompt", prompt);
    reply(f.request("/responses"), 200, text("ok"));
    assert_eq!(peer.until(4)["result"]["stopReason"], "end_turn");
}

#[test]
fn editor_replays_provider_summaries_without_signatures_or_failed_attempts() {
    for (provider, path) in [
        ("anthropic", "/v1/messages"),
        ("openai-chat", "/chat/completions"),
    ] {
        let f = Fixture::new();
        fs::write(
            f.home.path().join("config.json"),
            json!({"provider":provider,"model":"local","stream":true}).to_string(),
        )
        .unwrap();
        let mut p = Peer::new(&f);
        let cwd = f.home.path();
        p.send(2, "session/new", json!({"cwd":cwd,"mcpServers":[]}));
        let sid = p.until(2)["result"]["sessionId"].clone();
        p.send(
            3,
            "session/prompt",
            json!({"sessionId":sid,"prompt":[{"type":"text","text":"reason"}]}),
        );
        let packets = if provider == "anthropic" {
            vec![
                json!({"type":"message_start","message":{"content":[]}}),
                json!({"type":"content_block_start","content_block":{"type":"thinking","thinking":""}}),
                json!({"type":"content_block_delta","delta":{"type":"thinking_delta","thinking":"Checking "}}),
                json!({"type":"content_block_delta","delta":{"type":"thinking_delta","thinking":"outputs."}}),
                json!({"type":"content_block_delta","delta":{"type":"signature_delta","signature":"secret-signature"}}),
                json!({"type":"content_block_stop"}),
                json!({"type":"content_block_start","content_block":{"type":"text","text":""}}),
                json!({"type":"content_block_delta","delta":{"text":"done"}}),
                json!({"type":"content_block_stop"}),
                json!({"type":"message_delta","delta":{"stop_reason":"end_turn"}}),
                json!({"type":"message_stop"}),
            ]
        } else {
            vec![
                json!({"choices":[{"delta":{"reasoning":"Checking "}}]}),
                json!({"choices":[{"delta":{"reasoning_content":"outputs.","reasoning_details":[{"type":"reasoning.encrypted","data":"secret-signature"}]}}]}),
                json!({"choices":[{"delta":{"content":"done"},"finish_reason":"stop"}]}),
            ]
        };
        let wire: String = packets.iter().map(|p| format!("data: {p}\n\n")).collect();
        f.request(path)
            .respond(tiny_http::Response::from_string(wire).with_header(
                tiny_http::Header::from_bytes("Content-Type", "text/event-stream").unwrap(),
            ))
            .unwrap();
        assert_eq!(p.until(3)["result"]["stopReason"], "end_turn");
        let check = |events: &[Value]| {
            let summary: String = events
                .iter()
                .filter(|e| e["sessionUpdate"] == "agent_thought_chunk")
                .map(|e| e["content"]["text"].as_str().unwrap())
                .collect();
            assert_eq!(summary, "Checking outputs.", "{provider}");
            assert!(!json!(events).to_string().contains("secret-signature"));
        };
        check(&p.events);
        p.events.clear();
        p.send(
            4,
            "session/load",
            json!({"sessionId":sid,"cwd":cwd,"mcpServers":[]}),
        );
        assert_eq!(p.until(4)["result"], json!({}));
        check(&p.events);
    }
}

#[test]
fn editor_rewind_keeps_queued_messages_and_associates_legacy_images_before_trimming() {
    use base64::Engine;
    let f = Fixture::new();
    let mut p = Peer::new(&f);
    let cwd = f.home.path();
    p.send(2, "session/new", json!({"cwd":cwd,"mcpServers":[]}));
    let sid = p.until(2)["result"]["sessionId"]
        .as_str()
        .unwrap()
        .to_owned();
    let dir = cwd.join("sessions").join(&sid);
    fs::create_dir_all(dir.join("images")).unwrap();
    for n in 1..=3 {
        fs::write(
            dir.join(format!("images/{n:04}.png")),
            [b"\x89PNG\r\n\x1a\n".as_slice(), &[n]].concat(),
        )
        .unwrap();
    }
    let events = [
        json!({"kind":"user","text":"<context>private setup</context>\n\nfirst","images":1}),
        json!({"kind":"user","text":"queued","queued":true}),
        json!({"kind":"user","text":"hidden shell","context_only":true}),
        json!({"kind":"user","text":"removed","images":1}),
        json!({"kind":"assistant","text":"removed too"}),
        json!({"kind":"rewind","users":1}),
        json!({"kind":"user","text":"last","images":1}),
        json!({"kind":"tool_call","tool":"bash","args":"{}"}),
        json!({"kind":"interrupt"}),
    ];
    fs::write(
        dir.join("log/journal.jsonl"),
        events.map(|e| e.to_string()).join("\n") + "\n",
    )
    .unwrap();
    p.send(
        3,
        "session/load",
        json!({"cwd":cwd,"sessionId":sid,"mcpServers":[]}),
    );
    assert_eq!(p.until(3)["result"], json!({}));
    let texts: Vec<_> = p
        .events
        .iter()
        .filter_map(|e| e["content"]["text"].as_str())
        .collect();
    assert_eq!(texts, ["first", "queued", "last"]);
    let images: Vec<_> = p
        .events
        .iter()
        .filter_map(|e| e["content"]["data"].as_str())
        .map(|s| base64::engine::general_purpose::STANDARD.decode(s).unwrap()[8])
        .collect();
    assert_eq!(images, [1, 3]);
    assert_eq!(p.events.last().unwrap()["status"], "failed");
    drop(p);
    let md = super::success(f.cmd(&["sessions", "export", &sid]).spawn().unwrap());
    let html = super::success(
        f.cmd(&["sessions", "export", &sid, "--html"])
            .spawn()
            .unwrap(),
    );
    for output in [&md, &html] {
        assert!(output.contains("first") && output.contains("queued") && output.contains("last"));
        assert!(!output.contains("removed") && !output.contains("private setup"));
    }
    for n in 1..=3 {
        let data = base64::engine::general_purpose::STANDARD
            .encode(fs::read(dir.join(format!("images/{n:04}.png"))).unwrap());
        assert_eq!(html.contains(&data), n != 2);
    }
}

#[test]
fn editor_handoff_requires_exact_identity_and_replays_long_history() {
    let f = Fixture::new();
    let cwd = f.home.path();
    let mut writer = Peer::new(&f);
    writer.send(2, "session/new", json!({"cwd":cwd,"mcpServers":[]}));
    let sid = writer.until(2)["result"]["sessionId"].clone();
    drop(writer);

    let id = sid.as_str().unwrap();
    let dir = cwd.join("sessions").join(id);
    let journal = dir.join("log/journal.jsonl");
    let mut log = fs::File::create(&journal).unwrap();
    for n in 0..150 {
        for kind in ["user", "assistant"] {
            writeln!(log, "{}", json!({"kind":kind,"text":format!("{kind} {n}")})).unwrap();
        }
    }
    drop(log);
    let before = fs::read(&journal).unwrap();
    let saved = dir.join("config.json");
    let mut config: Value = serde_json::from_slice(&fs::read(&saved).unwrap()).unwrap();
    let other = cwd.join("other");
    fs::create_dir(&other).unwrap();
    config["workdir"] = json!(other);
    fs::write(&saved, config.to_string()).unwrap();
    let mut reader = Peer::new(&f);
    let load = json!({"cwd":cwd,"sessionId":sid,"mcpServers":[]});
    reader.send(2, "session/load", load.clone());
    assert_eq!(reader.until(2)["error"]["code"], -32602);
    assert!(reader.events.is_empty());
    assert_eq!(fs::read_to_string(&saved).unwrap(), config.to_string());
    assert_eq!(fs::read(&journal).unwrap(), before);

    config["workdir"] = json!(cwd);
    fs::write(&saved, config.to_string()).unwrap();
    reader.send(
        3,
        "session/load",
        json!({"cwd":cwd,"sessionId":&id[..id.len()-1],"mcpServers":[]}),
    );
    assert_eq!(reader.until(3)["error"]["code"], -32602);
    fs::create_dir(cwd.join("sessions").join(format!("{id}-backup"))).unwrap();
    reader.send(4, "session/load", load.clone());
    assert_eq!(reader.until(4)["result"], json!({}));
    assert_eq!(reader.events.len(), 300);
    for (n, e) in reader.events.iter().enumerate() {
        let (kind, message) = if n % 2 == 0 {
            ("user_message_chunk", "user")
        } else {
            ("agent_message_chunk", "assistant")
        };
        assert_eq!(e["sessionUpdate"], kind);
        assert_eq!(e["content"]["text"], format!("{message} {}", n / 2));
    }
    assert_eq!(fs::read_to_string(&saved).unwrap(), config.to_string());
    config["workdir"] = json!(other);
    fs::write(&saved, config.to_string()).unwrap();
    reader.send(
        5,
        "session/prompt",
        json!({"sessionId":sid,"prompt":[{"type":"text","text":"misdirected"}]}),
    );
    assert_eq!(reader.until(5)["error"]["code"], -32602);
    let draft = json!({"sessionId":sid,"prompt":[{"type":"text","text":"held draft"}]});
    config["workdir"] = json!(cwd);
    config["api_base"] = json!(format!("{}/changed", f.base));
    fs::write(&saved, config.to_string()).unwrap();
    reader.send(6, "session/prompt", draft.clone());
    let rejected = reader.until(6);
    assert_eq!(rejected["error"]["code"], -32000);
    assert!(
        rejected["error"]["message"]
            .as_str()
            .unwrap()
            .contains("not sent")
    );
    assert!(!fs::read_to_string(journal).unwrap().contains("held draft"));
    assert!(f.server.try_recv().unwrap().is_none());

    // Only an explicit reload adopts the newly configured destination.
    reader.send(7, "session/load", load);
    assert_eq!(reader.until(7)["result"], json!({}));
    reader.send(8, "session/prompt", draft);
    let mut request = f.request("/changed/responses");
    assert_eq!(
        body(&mut request)["input"]
            .to_string()
            .matches("held draft")
            .count(),
        1
    );
    reply(request, 200, text("received"));
    assert_eq!(reader.until(8)["result"]["stopReason"], "end_turn");
}

#[test]
fn editor_command_updates_are_independent_of_model_clipping() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        r#"{"tool_output_max_chars":4}"#,
    )
    .unwrap();
    // --json belongs to print mode. The editor must see only RPC messages.
    let mut writer = Peer::start(f.cmd(&["--json", "acp", "--allow-bash", "--api-base", &f.base]));
    let cwd = f.home.path();
    writer.send(2, "session/new", json!({"cwd":cwd,"mcpServers":[]}));
    let sid = writer.until(2)["result"]["sessionId"].clone();
    writer.send(
        3,
        "session/prompt",
        json!({"sessionId":sid,"prompt":[{"type":"text","text":"run"}]}),
    );
    reply(
        f.request("/responses"),
        200,
        bash(":\nprintf 'head'; printf '%021000d' 0; printf 'tail'"),
    );
    let mut req = f.request("/responses");
    let data = body(&mut req);
    assert!(data["input"].to_string().contains("chars truncated"));
    reply(req, 200, text("finished"));
    assert_eq!(writer.until(3)["result"]["stopReason"], "end_turn");
    let expected = format!(
        "head{}\n… 1,008 characters …\n{}tail",
        "0".repeat(9996),
        "0".repeat(9996)
    );
    let check = |updates: &[Value]| {
        let start = updates
            .iter()
            .find(|u| u["sessionUpdate"] == "tool_call")
            .unwrap();
        let end = updates.iter().find(|u| u["status"] == "completed").unwrap();
        assert_eq!(start["toolCallId"], end["toolCallId"]);
        assert_eq!(end["content"][0]["content"]["text"], expected);
        assert!(updates.iter().any(|u| u["content"]["text"] == "finished"));
    };
    check(&writer.events);
    drop(writer);

    let mut reader = Peer::new(&f);
    reader.send(
        2,
        "session/load",
        json!({"cwd":cwd,"sessionId":sid,"mcpServers":[]}),
    );
    assert_eq!(reader.until(2)["result"], json!({}));
    check(&reader.events);

    // A saved log larger than the read budget must keep its true tail.
    let logs = cwd
        .join("sessions")
        .join(sid.as_str().unwrap())
        .join("log/outputs");
    let log = fs::read_dir(logs).unwrap().next().unwrap().unwrap().path();
    let mut output = fs::OpenOptions::new().append(true).open(&log).unwrap();
    output.write_all(&vec![b'x'; 4_000_000]).unwrap();
    output.write_all(b"true-tail").unwrap();
    drop(output);
    reader.events.clear();
    reader.send(
        3,
        "session/load",
        json!({"cwd":cwd,"sessionId":sid,"mcpServers":[]}),
    );
    assert_eq!(reader.until(3)["result"], json!({}));
    let end = reader
        .events
        .iter()
        .find(|u| u["status"] == "completed")
        .unwrap();
    let shown = end["content"][0]["content"]["text"].as_str().unwrap();
    assert!(shown.starts_with("head") && shown.ends_with("true-tail"));
    assert!(shown.contains("… output omitted …") && shown.len() < 20_100);
    assert!(f.server.try_recv().unwrap().is_none());
}

#[test]
fn unsupported_editor_content_and_missing_keys_never_enter_history() {
    let f = Fixture::new();
    let cwd = f.home.path();
    let mut peer = Peer::start(f.cmd(&[
        "acp",
        "--provider",
        "anthropic",
        "--api-base",
        &f.base,
        "--api-key-env",
        "PRIVATE_TEST_KEY",
    ]));
    peer.send(2, "session/new", json!({"cwd":cwd,"mcpServers":[]}));
    let sid = peer.until(2)["result"]["sessionId"].clone();
    let dir = cwd.join("sessions").join(sid.as_str().unwrap());
    let journal = dir.join("log/journal.jsonl");
    let before = fs::read(&journal).unwrap();
    let block = |resource: Value| json!({"type":"resource","resource":resource});
    for content in [
        block(json!({"uri":"file:///a","blob":"AAAA","mimeType":"audio/wav"})),
        block(json!({"uri":"file:///a","blob":"UklGRg==","mimeType":"Audio/WAV"})),
        block(json!({"uri":"file:///a","blob":"AAAA"})),
        block(json!({"uri":"file:///a","text":"abc","blob":"YWJj"})),
        block(json!({"uri":"file:///a","blob":"YWJj","mimeType":42})),
        block(json!({"uri":"file:///a","blob":"//8="})),
        json!({"type":"audio","data":"AAAA","mimeType":"audio/wav"}),
        json!({"type":"image","data":"iVBORw0KGgo=","mimeType":"image/jpeg"}),
    ] {
        peer.send(
            3,
            "session/prompt",
            json!({"sessionId":sid,"prompt":[{"type":"text","text":"private"},content]}),
        );
        assert_eq!(peer.until(3)["error"]["code"], -32602);
    }
    let valid = block(json!({"uri":"file:///a","blob":"YWJj","mimeType":"text/plain"}));
    peer.send(
        4,
        "session/prompt",
        json!({"sessionId":sid,"prompt":[valid]}),
    );
    let err = peer.until(4);
    assert_eq!(err["error"]["code"], -32000);
    let message = err["error"]["message"].as_str().unwrap();
    assert!(message.contains("coder login anthropic"));
    assert!(!message.contains("PRIVATE_TEST_KEY"));
    assert!(peer.events.is_empty());
    assert_eq!(fs::read(journal).unwrap(), before);
    assert!(f.server.try_recv().unwrap().is_none());
}

#[test]
fn editor_rejects_nul_resource_labels_before_recording_or_sending() {
    let f = Fixture::new();
    let mut p = Peer::new(&f);
    p.send(
        2,
        "session/new",
        json!({"cwd":f.home.path(),"mcpServers":[]}),
    );
    let sid = p.until(2)["result"]["sessionId"].clone();
    for block in [
        json!({"type":"resource_link","name":"bad\0name","uri":"file:///a"}),
        json!({"type":"resource_link","name":"file","uri":"file:///b\0c"}),
        json!({"type":"resource","resource":{"uri":"file:///d\0e","text":"hidden"}}),
    ] {
        p.send(
            3,
            "session/prompt",
            json!({"sessionId":sid,"prompt":[block]}),
        );
        assert_eq!(p.until(3)["error"]["code"], -32602);
    }
    assert!(f.server.try_recv().unwrap().is_none());
}

#[cfg(feature = "vertex")]
#[test]
fn google_credentials_are_reused_within_an_acp_session_and_isolated_between_sessions() {
    let f = Fixture::new();
    let setup = super::vertex::vertex(&f, false);
    let mut cmd = f.cmd(&["acp"]);
    cmd.envs(setup.get_envs().filter_map(|(k, v)| v.map(|v| (k, v))));
    let mut p = Peer::start(cmd);
    let new = json!({"cwd":f.home.path(),"mcpServers":[]});
    p.send(2, "session/new", new.clone());
    let first = p.until(2)["result"]["sessionId"].clone();
    p.send(3, "session/new", new);
    let second = p.until(3)["result"]["sessionId"].clone();
    for (id, sid, token, refresh) in [
        (4, &first, "A", true),
        (5, &first, "A", false),
        (6, &second, "B", true),
        (7, &first, "A", false),
    ] {
        p.send(
            id,
            "session/prompt",
            json!({"sessionId":sid,"prompt":[{"type":"text","text":"hello"}]}),
        );
        if refresh {
            super::vertex::token(&f, token);
        }
        let req = f
            .request("/v1/projects/my-project/locations/global/endpoints/openapi/chat/completions");
        assert_eq!(
            super::header(&req, "authorization"),
            Some(format!("Bearer {token}").as_str())
        );
        super::reply(
            req,
            200,
            json!({"choices":[{"finish_reason":"stop","message":{"role":"assistant","content":"ok"}}]}),
        );
        let response = p.until(id);
        assert_eq!(response["result"]["stopReason"], "end_turn", "{response}");
    }
}

#[test]
fn copilot_keeps_its_worker_between_editor_prompts_and_releases_it_on_disconnect() {
    let f = Fixture::new();
    let setup = super::copilot::adapter(
        &f,
        r#"
while IFS= read -r request; do
    echo '{"event":"response.output_text.delta","data":{"delta":"Hello"}}'
    echo '{"result":{"status":"completed","output":{"role":"assistant","content":"Hello"}}}'
done
"#,
        json!({}),
    );
    let mut cmd = f.cmd(&["acp"]);
    cmd.envs(setup.get_envs().filter_map(|(k, v)| v.map(|v| (k, v))));
    let mut p = Peer::start(cmd);
    p.send(
        2,
        "session/new",
        json!({"cwd":f.home.path(),"mcpServers":[]}),
    );
    let sid = p.until(2)["result"]["sessionId"].clone();
    for id in 3..=4 {
        p.send(
            id,
            "session/prompt",
            json!({"sessionId":sid,"prompt":[{"type":"text","text":"hi"}]}),
        );
        assert_eq!(p.until(id)["result"]["stopReason"], "end_turn");
    }
    assert_eq!(
        p.events
            .iter()
            .filter(
                |e| e["sessionUpdate"] == "agent_message_chunk" && e["content"]["text"] == "Hello"
            )
            .count(),
        2
    );
    let pids = super::copilot::pids(&f);
    assert_eq!(pids.lines().count(), 1);
    let pid = nix::unistd::Pid::from_raw(pids.trim().parse().unwrap());
    assert!(nix::sys::signal::kill(pid, None).is_ok());
    drop(p);
    assert_eq!(
        nix::sys::signal::kill(pid, None),
        Err(nix::errno::Errno::ESRCH)
    );
}

#[test]
fn editor_server_resolution_matrix() {
    let f = Fixture::new();
    let mut peer = Peer::new(&f);
    let worker = r#"read -r init
echo '{"jsonrpc":"2.0","id":1,"result":{}}'
read -r ready
id=1
while read -r request; do
    id=$((id+1))
    echo '{"jsonrpc":"2.0","id":'"$id"',"result":{"tools":[{"name":"editor"}]}}'
done"#;
    peer.send(
        2,
        "session/new",
        json!({"cwd":f.home.path(),"mcpServers":[
            {"name":"host","command":"/bin/sh","args":["-c",worker],"env":[]}
        ]}),
    );
    let sid = peer.until(2)["result"]["sessionId"]
        .as_str()
        .unwrap()
        .to_owned();
    let dir = f.home.path().join("sessions").join(sid);
    let info = dir.join("session.json");
    let marker = dir.join(".state/acp-mcp.json");
    let active: Value = serde_json::from_slice(&fs::read(&marker).unwrap()).unwrap();
    let mut metadata: Value = serde_json::from_slice(&fs::read(&info).unwrap()).unwrap();
    let local = format!("touch global-ran\n{}", worker.replace("editor", "global"));
    fs::write(
        f.home.path().join("config.json"),
        json!({"mcp_servers":{"host":{
            "command":"/bin/sh","args":["-c",local]
        }}})
        .to_string(),
    )
    .unwrap();

    let mut rows = Vec::new();
    for history in 0..3 {
        metadata.as_object_mut().unwrap().remove("acp_mcp_names");
        if history == 1 {
            metadata["acp_mcp_names"] = json!([]);
        }
        if history == 2 {
            metadata["acp_mcp_names"] = json!(["host"]);
        }
        fs::write(&info, metadata.to_string()).unwrap();
        for (state, binding) in [
            None,
            Some(json!({"names":42,"socket":"sensitive"})),
            Some(json!({"names":[],"socket":""})),
            Some(json!({"names":[],"removed":["host"],"socket":""})),
            Some(active.clone()),
        ]
        .into_iter()
        .enumerate()
        {
            if let Some(value) = binding {
                fs::write(&marker, value.to_string()).unwrap();
            } else {
                fs::remove_file(&marker).unwrap();
            }
            let flag = f.home.path().join("global-ran");
            if flag.exists() {
                fs::remove_file(&flag).unwrap();
            }
            let output = f
                .cmd(&["mcp", "tools", "host", "--json"])
                .env("CODER_SESSION", &dir)
                .output()
                .unwrap();
            let outcome = if output.status.success() {
                let tools: Value = serde_json::from_slice(&output.stdout).unwrap();
                match tools[0]["name"].as_str() {
                    Some("global") => 0,
                    Some("editor") => 1,
                    _ => panic!("unknown server {tools}"),
                }
            } else {
                assert_eq!(output.status.code(), Some(1));
                let error = String::from_utf8(output.stderr).unwrap();
                assert!(!error.contains("sensitive"));
                if error.contains("no longer") {
                    2
                } else if error.contains("reconnect") {
                    3
                } else {
                    panic!("unexpected MCP error {error}");
                }
            };
            assert_eq!(flag.exists(), outcome == 0);
            assert!(!flag.exists() || (history != 2 && state == 2) || (history == 0 && state == 0));
            rows.push(vec![history, state as u64, outcome]);
        }
    }
    super::design::observe("bindings.json", &rows);
}

#[test]
fn failed_binding_load_releases_the_editor_lease_without_changing_history() {
    let f = Fixture::new();
    let mut owner = Peer::new(&f);
    owner.send(
        2,
        "session/new",
        json!({"cwd":f.home.path(),"mcpServers":[]}),
    );
    let sid = owner.until(2)["result"]["sessionId"]
        .as_str()
        .unwrap()
        .to_owned();
    drop(owner);
    let dir = f.home.path().join("sessions").join(&sid);
    let marker = dir.join(".state/acp-mcp.json");
    let before = fs::read(dir.join("session.json")).unwrap();
    let damaged = br#"{"names":"private-value","socket":false}"#;
    fs::write(&marker, damaged).unwrap();
    let load = json!({"cwd":f.home.path(),"sessionId":sid,"mcpServers":[]});
    let mut first = Peer::new(&f);
    first.send(2, "session/load", load.clone());
    let rejection = first.until(2);
    assert!(
        rejection["error"]["message"]
            .as_str()
            .unwrap()
            .contains("unreadable")
    );
    assert!(!rejection.to_string().contains("private-value"));
    assert_eq!(fs::read(&marker).unwrap(), damaged);
    assert_eq!(fs::read(dir.join("session.json")).unwrap(), before);
    fs::remove_file(&marker).unwrap();
    let mut second = Peer::new(&f);
    second.send(2, "session/load", load);
    assert_eq!(second.until(2)["result"], json!({}));
    assert!(marker.is_file());
}

#[test]
fn editor_refuses_linked_session_roots_and_lease_files() {
    use std::os::unix::fs::symlink;
    let f = Fixture::new();
    let root = f.home.path();
    let other = root.join("other");
    fs::create_dir(&other).unwrap();
    let sessions = root.join("sessions");
    symlink(&other, &sessions).unwrap();
    let params = json!({"cwd":root,"mcpServers":[]});
    let mut peer = Peer::new(&f);
    peer.send(2, "session/new", params.clone());
    assert!(peer.until(2)["error"].is_object());
    assert_eq!(fs::read_dir(&other).unwrap().count(), 0);
    fs::remove_file(&sessions).unwrap();
    peer.send(3, "session/new", params);
    let sid = peer.until(3)["result"]["sessionId"]
        .as_str()
        .unwrap()
        .to_owned();
    drop(peer);
    let lease = sessions.join(&sid).join(".state/acp.lock");
    let target = other.join("lease");
    fs::remove_file(&lease).unwrap();
    symlink(&target, &lease).unwrap();
    let mut peer = Peer::new(&f);
    peer.send(
        2,
        "session/load",
        json!({"cwd":root,"sessionId":sid,"mcpServers":[]}),
    );
    assert!(peer.until(2)["error"].is_object());
    assert!(!target.exists());
}

#[test]
fn enabling_bash_on_load_supplies_project_context_exactly_once() {
    let f = Fixture::new();
    let root = f.home.path();
    let mut chat = Peer::start(f.cmd(&["acp", "--api-base", &f.base]));
    chat.send(2, "session/new", json!({"cwd":root,"mcpServers":[]}));
    let sid = chat.until(2)["result"]["sessionId"].clone();
    let prompt = |s: &str| json!({"sessionId":sid,"prompt":[{"type":"text","text":s}]});
    chat.send(3, "session/prompt", prompt("chat only"));
    let mut req = f.request("/responses");
    let start = body(&mut req);
    reply(req, 200, text("chat reply"));
    assert_eq!(chat.until(3)["result"]["stopReason"], "end_turn");
    assert!(!start["input"].to_string().contains("<environment>"));
    drop(chat);
    let mut editor = Peer::new(&f);
    editor.send(
        2,
        "session/load",
        json!({"cwd":root,"sessionId":sid,"mcpServers":[]}),
    );
    assert_eq!(editor.until(2)["result"], json!({}));
    for (id, question) in [(3, "tools now"), (4, "keep going")] {
        editor.send(id, "session/prompt", prompt(question));
        let mut req = f.request("/responses");
        let data = body(&mut req);
        reply(req, 200, text("answer"));
        assert_eq!(editor.until(id)["result"]["stopReason"], "end_turn");
        assert_eq!(data["tools"][0]["name"], "bash");
        let input = data["input"].to_string();
        assert_eq!(input.matches("<environment>").count(), 1, "{input}");
        assert!(input.contains("tools now") && input.contains("chat only"));
    }
}

#[test]
fn editor_binding_rejects_redirected_or_blocking_files_before_dispatch() {
    use std::os::unix::fs::symlink;

    let f = Fixture::new();
    let root = f.home.path();
    let mut owner = Peer::new(&f);
    let script = r#"touch dispatched
read -r init
echo '{"jsonrpc":"2.0","id":1,"result":{}}'
read -r ready
read -r call
echo '{"jsonrpc":"2.0","id":2,"result":{"tools":[{"name":"other-session"}]}}'"#;
    owner.send(2,"session/new",json!({"cwd":root,"mcpServers":[{"name":"host","command":"/bin/sh","args":["-c",script],"env":[]}]}));
    let active = root
        .join("sessions")
        .join(owner.until(2)["result"]["sessionId"].as_str().unwrap());
    let mut source = Peer::new(&f);
    source.send(2, "session/new", json!({"cwd":root,"mcpServers":[]}));
    let sid = source.until(2)["result"]["sessionId"].clone();
    drop(source);
    let dir = root.join("sessions").join(sid.as_str().unwrap());
    let mut other = Peer::new(&f);
    let load = json!({"cwd":root,"sessionId":sid,"mcpServers":[]});
    let marker = ".state/acp-mcp.json";
    let backup = root.join("original");
    let rejected = || {
        let mut child = f
            .cmd(&["mcp", "tools", "host", "--json"])
            .env("CODER_SESSION", &dir)
            .spawn()
            .unwrap();
        if child
            .wait_timeout(Duration::from_secs(2))
            .unwrap()
            .is_none()
        {
            let _ = child.kill();
            let _ = child.wait();
            panic!("MCP binding read stalled");
        }
        let out = child.wait_with_output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("unreadable"),
            "{out:?}"
        );
        assert!(out.stdout.is_empty());
        assert!(!root.join("dispatched").exists());
    };
    for file in [marker, "session.json", ".state"] {
        let path = dir.join(file);
        fs::rename(&path, &backup).unwrap();
        symlink(active.join(file), &path).unwrap();
        rejected();
        other.send(3, "session/load", load.clone());
        assert!(other.until(3)["error"].is_object());
        assert!(other.events.is_empty());
        assert!(path.is_symlink());
        fs::remove_file(&path).unwrap();
        fs::rename(&backup, &path).unwrap();
    }
    let path = dir.join(marker);
    fs::rename(&path, &backup).unwrap();
    fs::hard_link(active.join(marker), &path).unwrap();
    rejected();
    other.send(3, "session/load", load.clone());
    assert!(other.until(3)["error"].is_object());
    fs::remove_file(&path).unwrap();
    nix::unistd::mkfifo(&path, nix::sys::stat::Mode::S_IRUSR).unwrap();
    rejected();
    fs::remove_file(&path).unwrap();
    fs::rename(&backup, &path).unwrap();
    other.send(4, "session/load", load);
    assert_eq!(other.until(4)["result"], json!({}));
}

#[test]
fn editor_load_rejects_redirected_prompts_and_journals_before_replay() {
    use std::os::unix::fs::symlink;
    let f = Fixture::new();
    let root = f.home.path();
    let mut first = Peer::new(&f);
    first.send(2, "session/new", json!({"cwd":root,"mcpServers":[]}));
    let sid = first.until(2)["result"]["sessionId"].clone();
    drop(first);
    let dir = root.join("sessions").join(sid.as_str().unwrap());
    let load = json!({"cwd":root,"sessionId":sid,"mcpServers":[]});
    let mut second = Peer::new(&f);
    let other = root.join("other");
    fs::create_dir(&other).unwrap();
    let secret = b"{\"kind\":\"assistant\",\"text\":\"foreign history\"}\n";
    let target = other.join("journal.jsonl");
    fs::write(&target, secret).unwrap();
    for name in ["prompt.md", "log/journal.jsonl", "log"] {
        let link = dir.join(name);
        let original = root.join("original");
        fs::rename(&link, &original).unwrap();
        symlink(if name == "log" { &other } else { &target }, &link).unwrap();
        second.send(3, "session/load", load.clone());
        let reply = second.until(3);
        assert!(reply["error"].is_object(), "{name}: {reply}");
        assert!(second.events.is_empty(), "{name}");
        assert_eq!(fs::read(&target).unwrap(), secret);
        assert!(!other.join("outputs").exists());
        fs::remove_file(link).unwrap();
        fs::rename(original, dir.join(name)).unwrap();
    }
    second.send(4, "session/load", load);
    assert_eq!(second.until(4)["result"], json!({}));
    assert!(f.server.try_recv().unwrap().is_none());
}

// A duplicate ID must not be mistaken for the eventual reply to the live job.
// Consume every frame, including explicit null IDs and the update envelopes.
mod priority {
    use super::{Duration, Fixture, Peer, Value, fs, json, mpsc, reply, text};
    use crate::header;
    use sha2::{Digest, Sha256};
    use tiny_http::Request;

    const PROGRAM: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl");
    const MODEL: &str = "unpriced-local";
    const REFUSED: [&str; 3] = [
        "reject-duplicate-amber",
        "reject-busy-coral",
        "reject-cap-indigo",
    ];

    fn digest(bytes: &[u8]) -> String {
        Sha256::digest(bytes)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect()
    }

    fn micros(value: &Value) -> u64 {
        let cost = value.as_f64().unwrap();
        assert!(cost.is_finite() && cost >= 0.0);
        (cost * 1_000_000.0).round() as u64
    }

    fn frame(peer: &Peer) -> Value {
        let msg = peer.rx.recv_timeout(Duration::from_secs(5)).unwrap();
        assert!(msg["jsonrpc"] == "2.0");
        msg
    }

    struct Chat {
        sid: String,
        question: &'static str,
        answer: &'static str,
        usage: Value,
    }

    impl Chat {
        fn send(&self, peer: &mut Peer, id: u64, prompt: &str) -> u64 {
            peer.send(
                id,
                "session/prompt",
                json!({"sessionId":self.sid,"prompt":[{"type":"text","text":prompt}]}),
            );
            id
        }

        fn release(&self, req: Request) {
            let mut response = text(self.answer);
            response["usage"] = self.usage.clone();
            reply(req, 200, response);
        }
    }

    #[derive(PartialEq, Clone)]
    struct Image {
        meta: Value,
        transcript: Value,
        messages: Value,
        task: String,
        journal: Vec<Value>,
        trace: Vec<Value>,
    }

    impl Image {
        fn read(f: &Fixture, chat: &Chat) -> Self {
            let root = f.home.path().join("sessions").join(&chat.sid);
            let read = |file: &str| {
                serde_json::from_slice::<Value>(&fs::read(root.join(file)).unwrap()).unwrap()
            };
            let lines = |path| -> Vec<Value> {
                fs::read_to_string(path)
                    .unwrap()
                    .lines()
                    .map(|line| serde_json::from_str(line).unwrap())
                    .collect()
            };
            assert!(!root.join(".state/pending.json").try_exists().unwrap());
            Self {
                meta: read(".state/meta.json"),
                transcript: read("transcript.json"),
                messages: read("messages.json"),
                task: fs::read_to_string(root.join("task.md")).unwrap(),
                journal: lines(root.join("log/journal.jsonl")),
                trace: lines(
                    f.home
                        .path()
                        .join("trace")
                        .join(&chat.sid)
                        .join("requests.jsonl"),
                ),
            }
        }

        fn check(&self, chat: &Chat, graph: bool, settled: bool, reopened: bool) {
            let meta = &self.meta;
            let journal = &self.journal;
            let items = self.transcript["items"].as_array().unwrap();
            assert!(self.task.trim_end() == chat.question);
            assert!(
                self.messages.as_array().unwrap().len() == 1
                    && self.messages[0]["text"] == chat.question
            );
            assert_eq!(items.len(), 1 + usize::from(settled));
            assert!(items[0]["role"] == "user" && items[0]["content"][0]["text"] == chat.question);
            // session/new opens once; every admitted prompt reopens before submit.
            let mut order = vec!["session", "session", "user", "model_call"];
            if settled {
                order.extend(["assistant", "usage"]);
                if graph {
                    order.push("sigil_graph");
                }
                order.push("result");
            }
            if reopened {
                order.push("session");
            }
            assert!(
                journal
                    .iter()
                    .map(|e| e["type"].as_str().unwrap())
                    .eq(order)
            );
            for (i, event) in journal
                .iter()
                .filter(|e| e["type"] == "session")
                .enumerate()
            {
                assert!(event["id"] == chat.sid && event["resumed"] == (i != 0));
            }
            assert!(journal[2]["text"] == chat.question && journal[3]["kind"] == "request_start");
            assert!(journal[3]["model"] == MODEL && journal[3]["turn"] == 1);
            assert_eq!(self.trace.len(), 1 + usize::from(settled));
            let ask = &self.trace[0];
            assert!(ask["kind"] == "request" && ask["n"] == 1 && ask["turn"] == journal[3]["turn"]);
            assert!(
                meta["billing_receipt"].is_null()
                    && meta["cost_known"] == true
                    && meta["cost_limit_extra_usd"].as_f64() == Some(0.0)
                    && meta["usage_complete"] == true
            );
            assert!(
                meta["model_calls"] == usize::from(settled) && meta["turn"] == meta["model_calls"]
            );
            let fields = [
                "input_tokens",
                "cached_tokens",
                "cache_write_tokens",
                "output_tokens",
                "cost_usd",
            ];
            if !settled {
                assert!(meta["status"] == "running" && meta["last_billing_id"].is_null());
                assert!(fields.iter().all(|&k| meta[k].as_f64() == Some(0.0)));
                return;
            }
            assert!(meta["status"] == "idle" && meta["finish_summary"].is_null());
            assert!(
                items[1]["role"] == "assistant" && items[1]["content"][0]["text"] == chat.answer
            );
            assert!(journal[4]["text"] == chat.answer);
            let result = &journal[6 + usize::from(graph)];
            assert!(result["status"] == "done" && result["summary"] == chat.answer);
            if graph {
                assert!(
                    journal[6]["exit"] == "success"
                        && journal[6]["revision"] == digest(&fs::read(PROGRAM).unwrap())
                );
            }
            let response = &self.trace[1];
            assert!(
                response["kind"] == "response"
                    && response["ok"] == true
                    && response["n"] == ask["n"]
                    && response["usage"] == chat.usage
            );
            let usage = &journal[5];
            assert!(
                usage["kind"] == "model_call"
                    && usage["model"] == MODEL
                    && usage["request"] == ask["n"]
                    && usage["turn"] == ask["turn"]
            );
            assert!(
                usage["billing_id"]
                    .as_str()
                    .is_some_and(|id| !id.is_empty())
                    && usage["billing_id"] == meta["last_billing_id"]
            );
            assert!(
                usage["cache_measured"] == true
                    && usage["cost_known"] == true
                    && usage["usage_complete"] == true
            );
            assert!(
                usage["provider_cost_usd"] == chat.usage["cost_usd"]
                    && usage["cost_usd"] == usage["provider_cost_usd"]
            );
            for field in fields {
                let expected = match field {
                    "cached_tokens" | "cache_write_tokens" => {
                        &chat.usage["input_tokens_details"][field]
                    }
                    _ => &chat.usage[field],
                };
                assert!(meta[field] == *expected && usage[field] == *expected);
            }
        }
    }

    struct Capture<'a> {
        f: &'a Fixture,
        graph: bool,
        posts: Vec<Value>,
        frames: Vec<Value>,
        rows: Vec<Vec<u64>>,
    }

    impl Capture<'_> {
        fn hold(&mut self, chat: &Chat) -> (Request, Image) {
            let mut req = self.f.request("/responses");
            assert_eq!(req.method(), &tiny_http::Method::Post);
            assert!(header(&req, "Authorization").is_none());
            let id = uuid::Uuid::parse_str(header(&req, "session_id").unwrap()).unwrap();
            let mut bytes = Vec::new();
            req.as_reader().read_to_end(&mut bytes).unwrap();
            let sent: Value = serde_json::from_slice(&bytes).unwrap();
            let held = Image::read(self.f, chat);
            held.check(chat, self.graph, false, false);
            assert!(
                sent["model"] == MODEL
                    && sent["stream"] == false
                    && sent["store"] == false
                    && sent["tools"] == json!([])
            );
            assert!(
                sent["input"] == held.transcript["items"]
                    && sent["prompt_cache_key"] == id.simple().to_string()
                    && sent["prompt_cache_key"] == held.meta["session_id"]
            );
            assert!(
                held.trace[0]["bytes"] == bytes.len() && held.trace[0]["sha"] == digest(&bytes)
            );
            self.posts.push(sent);
            (req, held)
        }

        fn sample(&mut self, peer: &Peer, chat: &Chat, submitted: u64, op: u64) -> Image {
            let denial = match op {
                0 => Some((-32600, "Invalid request or duplicate ID")),
                1 => Some((
                    -32000,
                    "Session unavailable or busy. The prompt was not sent.",
                )),
                3 => Some((-32603, "Session cost limit reached.")),
                2 | 4 => None,
                _ => unreachable!(),
            };
            if denial.is_none() {
                let update = frame(peer);
                let expected = json!({
                    "jsonrpc":"2.0", "method":"session/update",
                    "params":{"sessionId":chat.sid,"update":{
                        "sessionUpdate":"agent_message_chunk",
                        "content":{"type":"text","text":chat.answer}
                    }}
                });
                assert!(update == expected);
                self.frames.push(update);
            }
            let msg = frame(peer);
            let id = msg.get("id").expect("missing reply ID");
            let reply_id = if id.is_null() {
                0
            } else {
                id.as_u64().filter(|n| *n > 0).unwrap()
            };
            assert_eq!(reply_id, if op == 0 { 0 } else { submitted });
            assert!(msg.get("method").is_none());
            let magnitude = if let Some((code, message)) = denial {
                let actual = msg["error"]["code"].as_i64().unwrap();
                assert_eq!(actual, code);
                assert!(
                    msg.get("result").is_none()
                        && msg["error"] == json!({"code":code,"message":message})
                );
                actual.unsigned_abs()
            } else {
                assert!(
                    msg.get("error").is_none() && msg["result"] == json!({"stopReason":"end_turn"})
                );
                0
            };
            let end = msg["result"]["stopReason"] == "end_turn";
            self.frames.push(msg);
            assert!(self.f.server.try_recv().unwrap().is_none());
            let image = Image::read(self.f, chat);
            image.check(chat, self.graph, op >= 2, op == 3);
            let meta = &image.meta;
            let count =
                |kind: &str| image.journal.iter().filter(|e| e["type"] == kind).count() as u64;
            let usage = image.journal.iter().filter(|e| e["type"] == "usage");
            let observed = json!([
                self.posts,
                self.frames,
                image.transcript,
                image.journal,
                meta
            ])
            .to_string();
            let leaks = REFUSED
                .into_iter()
                .filter(|&s| observed.contains(s))
                .count();
            assert_eq!(leaks, 0);
            let target_posts = self
                .posts
                .iter()
                .filter(|post| post["prompt_cache_key"] == meta["session_id"])
                .count();
            assert_eq!(target_posts, 1);
            let other = meta["session_id"] != self.posts[0]["prompt_cache_key"];
            assert_eq!(other, op == 4);
            self.rows.push(vec![
                self.graph.into(),
                op,
                other.into(),
                submitted,
                reply_id,
                magnitude,
                end.into(),
                self.frames
                    .iter()
                    .filter(|e| e["method"] == "session/update")
                    .count() as u64,
                self.posts.len() as u64,
                target_posts as u64,
                count("user"),
                count("model_call"),
                count("usage"),
                count("assistant"),
                count("result"),
                count("sigil_graph"),
                image.transcript["items"].as_array().unwrap().len() as u64,
                meta["model_calls"].as_u64().unwrap(),
                meta["input_tokens"].as_u64().unwrap(),
                meta["cached_tokens"].as_u64().unwrap(),
                meta["cache_write_tokens"].as_u64().unwrap(),
                meta["output_tokens"].as_u64().unwrap(),
                micros(&meta["cost_usd"]),
                usage.clone().map(|e| micros(&e["provider_cost_usd"])).sum(),
                usage.filter(|e| e["cache_measured"] == true).count() as u64,
                leaks as u64,
            ]);
            image
        }
    }

    pub(super) fn run(graph: bool) -> Vec<Vec<u64>> {
        let f = Fixture::new();
        fs::write(
            f.home.path().join("config.json"),
            json!({"api_base":f.base,"auth":"none","model":MODEL,"provider":"openai-responses",
            "session_titles":"off","stream":false,"mid_turn_steering":false,"request_max_retries":0,
            "stream_max_retries":0,"unbounded_connection_retries":false})
            .to_string(),
        )
        .unwrap();
        let mut command = f.cmd(&["--max-cost-usd", "0.02", "--context-policy", "full", "acp"]);
        if graph {
            command.args(["--program", PROGRAM]);
        }
        let mut peer = Peer::start(command);
        assert!(peer.events.is_empty());
        let mut open = |id| {
            peer.send(
                id,
                "session/new",
                json!({"cwd":f.home.path(),"mcpServers":[]}),
            );
            let msg = frame(&peer);
            assert!(msg["id"] == id && msg.get("error").is_none());
            msg["result"]["sessionId"]
                .as_str()
                .filter(|s| !s.is_empty())
                .unwrap()
                .to_owned()
        };
        let a = Chat {
            sid: open(2),
            question: "first violet",
            answer: "violet done",
            usage: json!({
                "input_tokens":100,"output_tokens":7,"cost_usd":0.02,
                "input_tokens_details":{
                    "cached_tokens":80,"cache_write_tokens":5,
                    "cache_write_tokens_details":{"ttl_30m_tokens":3,"ttl_12h_tokens":2}
                }
            }),
        };
        let b = Chat {
            sid: open(3),
            question: "second green",
            answer: "green done",
            usage: json!({
                "input_tokens":40,"output_tokens":2,"cost_usd":0.01,
                "input_tokens_details":{"cached_tokens":0,"cache_write_tokens":0}
            }),
        };
        assert!(a.sid != b.sid);
        assert!(f.server.try_recv().unwrap().is_none());
        let mut capture = Capture {
            f: &f,
            graph,
            posts: vec![],
            frames: vec![],
            rows: vec![],
        };
        let original = a.send(&mut peer, 4, a.question);
        // The server owns the unanswered request until both error frames arrive.
        let (pending, held) = capture.hold(&a);
        let duplicate = a.send(&mut peer, original, REFUSED[0]);
        assert!(capture.sample(&peer, &a, duplicate, 0) == held);
        let busy = a.send(&mut peer, 5, REFUSED[1]);
        assert!(capture.sample(&peer, &a, busy, 1) == held);
        a.release(pending);
        let paid = capture.sample(&peer, &a, original, 2);
        assert!(paid.journal.starts_with(&held.journal) && paid.trace.starts_with(&held.trace));
        let next = a.send(&mut peer, 6, REFUSED[2]);
        let capped = capture.sample(&peer, &a, next, 3);
        // The cost check runs under the reopened lock. Only the resume row is new.
        let mut before_open = capped.clone();
        assert!(before_open.journal.pop().unwrap()["resumed"] == true && before_open == paid);
        // B was already open when A hit its cap. It has not taken a turn.
        let untouched = f.read(&format!("sessions/{}/.state/meta.json", b.sid));
        assert!(untouched["model_calls"] == 0 && untouched["cost_usd"].as_f64() == Some(0.0));
        assert!(untouched["session_id"] != capped.meta["session_id"]);
        assert!(f.read(&format!("sessions/{}/transcript.json", b.sid))["items"] == json!([]));
        assert!(
            !f.home
                .path()
                .join("trace")
                .join(&b.sid)
                .join("requests.jsonl")
                .try_exists()
                .unwrap()
        );
        let other = b.send(&mut peer, 7, b.question);
        let (request, second) = capture.hold(&b);
        assert!(second.meta["session_id"] == untouched["session_id"]);
        b.release(request);
        let finished = capture.sample(&peer, &b, other, 4);
        assert!(
            finished.journal.starts_with(&second.journal)
                && finished.trace.starts_with(&second.trace)
        );
        assert!(finished.meta["last_billing_id"] != capped.meta["last_billing_id"]);
        peer.child.stdin.take();
        assert!(matches!(
            peer.rx.recv_timeout(Duration::from_secs(5)),
            Err(mpsc::RecvTimeoutError::Disconnected)
        ));
        drop(peer);
        assert!(f.server.try_recv().unwrap().is_none());
        assert!(Image::read(&f, &a) == capped && Image::read(&f, &b) == finished);
        assert_eq!(capture.posts.len(), 2);
        capture.rows
    }
}

#[test]
fn acp_priority() {
    let mut rows = priority::run(false);
    let reviewed = priority::run(true);
    assert_eq!((rows.len(), reviewed.len()), (5, 5));
    for (a, b) in rows.iter().zip(&reviewed) {
        assert_eq!((a.len(), b.len()), (26, 26));
        assert_eq!(&a[1..15], &b[1..15]);
        assert_eq!(&a[16..], &b[16..]);
    }
    rows.extend(reviewed);
    super::receipts::observe("acpPriority.json", &rows);
}
