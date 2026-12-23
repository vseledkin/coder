//! Drive multiple follow-ups through a real terminal while controlling WebSocket boundaries.

// Rust guideline compliant 2026-08-12

use super::{
    Fixture, bash, body, design::observe, reply, runtime::session, terminal::Terminal, text,
};
use serde_json::{Value, json};
use std::{
    fs, io,
    net::{TcpListener, TcpStream},
    time::{Duration, Instant},
};
use tokio_tungstenite::tungstenite::{Message, WebSocket, accept};

type Socket = WebSocket<TcpStream>;

fn receive(socket: &mut Socket) -> Value {
    serde_json::from_str(socket.read().unwrap().to_text().unwrap()).unwrap()
}

fn send(socket: &mut Socket, packet: Value) {
    socket.send(Message::text(packet.to_string())).unwrap();
}

fn open(server: &TcpListener) -> (Socket, Value) {
    let deadline = Instant::now() + Duration::from_secs(7);
    let tcp = loop {
        match server.accept() {
            Ok((tcp, _)) => break tcp,
            Err(e) if e.kind() == io::ErrorKind::WouldBlock && Instant::now() < deadline => {
                std::thread::sleep(Duration::from_millis(10));
            }
            Err(e) => panic!("Missing WebSocket request: {e}"),
        }
    };
    tcp.set_nonblocking(false).unwrap();
    tcp.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
    let mut socket = accept(tcp).unwrap();
    let request = receive(&mut socket);
    assert_eq!(request["type"], "response.create");
    send(
        &mut socket,
        json!({"type":"response.created","response":{"id":"initial"}}),
    );
    (socket, request)
}

fn complete(socket: &mut Socket, mut reply: Value) {
    reply["usage"] = json!({"input_tokens":12,"output_tokens":3});
    send(
        socket,
        json!({"type":"response.completed","response":reply}),
    );
}

const PROMPTS: [&str; 3] = ["first note", "Inspect second", "last note"];
const TYPED: [&str; 3] = ["first note", "/inspect second", "last note"];

#[derive(Clone, Copy, PartialEq)]
enum End {
    Answer,
    Tool,
    Disconnect,
    Split,
    Cancel,
    Refusal,
}

fn recover(terminal: &mut Terminal) {
    terminal.wait_for("back in the input", "enter queues a message");
    let screen = terminal.visible();
    assert!(screen.contains("independent-marker"), "{screen}");
    for line in TYPED {
        assert_eq!(screen.matches(line).count(), 1, "{screen}");
    }
    terminal.send("\r");
}

fn draft(req: &Value) -> Vec<u64> {
    let input = &req["input"];
    for fragment in ["initial reply", "temporary fragment", "independent-marker"] {
        assert!(!input.to_string().contains(fragment), "{input}");
    }
    let last = input.as_array().unwrap().last().unwrap();
    last["content"][0]["text"]
        .as_str()
        .unwrap()
        .split("\n\n")
        .flat_map(|line| [TYPED.iter().position(|&p| p == line).unwrap() as u64, 2])
        .collect()
}

fn run(mask: u64, end: End) -> Vec<u64> {
    let f = Fixture::new();
    let server = TcpListener::bind("127.0.0.1:0").unwrap();
    server.set_nonblocking(true).unwrap();
    let home = f.home.path();
    fs::create_dir(home.join("commands")).unwrap();
    fs::write(home.join("commands/inspect.md"), "Inspect $ARGUMENTS").unwrap();
    fs::write(
        home.join("config.json"),
        json!({
            "api_base":format!("http://{}",server.local_addr().unwrap()),
            "mid_turn_steering":true,"session_titles":"off","stream_max_retries":0,
            "request_max_retries":0,"unbounded_connection_retries":false,
            "projects":{(home.canonicalize().unwrap().to_str().unwrap()):"trusted"}
        })
        .to_string(),
    )
    .unwrap();
    let mut terminal = Terminal::sized(&f, &["--allow-bash"], 50, 124);
    terminal.wait("Ask anything");
    terminal.send("begin\r");
    let (mut ws, _) = open(&server);
    terminal.wait("esc to interrupt");
    terminal.send("first note\r/inspect second\rlast note\r");
    for prompt in PROMPTS {
        assert_eq!(
            receive(&mut ws),
            json!({"type":"response.steer","previous_response_id":"initial","input":prompt})
        );
    }
    fs::write(home.join("commands/inspect.md"), "Changed after submission").unwrap();
    if matches!(end, End::Disconnect | End::Cancel) {
        send(
            &mut ws,
            json!({"type":"response.output_text.delta","delta":"initial reply"}),
        );
    }
    for i in 0..3 {
        if i == 2 && end != End::Tool {
            // A final acknowledgement can arrive after the response has ended.
            complete(&mut ws, text("initial reply"));
            if end == End::Split {
                send(
                    &mut ws,
                    json!({"type":"response.created","response":{"id":"middle"}}),
                );
                complete(&mut ws, text("middle reply"));
            }
        }
        let kind = if mask & (1 << i) != 0 {
            "response.steer.accepted"
        } else {
            "response.steer.failed"
        };
        let mut ack = json!({"type":kind});
        if kind == "response.steer.failed" && i != 0 {
            // The error belongs to this steer, not the model's reply.
            ack["error"] = json!({"code":"invalid_request_error","message":"already finishing"});
        }
        send(&mut ws, ack);
    }
    if end == End::Tool {
        complete(&mut ws, bash("printf tool-output"));
    } else if mask != 0 {
        send(
            &mut ws,
            json!({"type":"response.created","response":{"id":"continuation"}}),
        );
        if matches!(end, End::Answer | End::Split) {
            complete(&mut ws, text("continued reply"));
        } else if end == End::Refusal {
            complete(
                &mut ws,
                json!({"status":"completed","output":[
                    {"type":"message","content":[{"type":"refusal","refusal":"Declined."}]}
                ]}),
            );
        } else {
            send(
                &mut ws,
                json!({"type":"response.output_text.delta","delta":"temporary fragment"}),
            );
            terminal.wait("temporary fragment");
            assert!(terminal.visible().contains("initial reply"));
            terminal.send("!!printf independent-$(printf marker)\r");
            terminal.wait("exit 0");
            if end == End::Cancel {
                terminal.send("\x1b");
                terminal.wait("Interrupted");
            }
        }
    }
    drop(ws);

    let mut restored = vec![];
    if end == End::Disconnect {
        // A broken socket exhausts the zero stream retry budget. Reject the
        // HTTP fallback so the user can inspect and resubmit the restored draft.
        server.set_nonblocking(false).unwrap();
        let http = tiny_http::Server::from_listener(server, None).unwrap();
        let request = || http.recv_timeout(Duration::from_secs(6)).unwrap().unwrap();
        let mut fallback = request();
        assert_eq!(fallback.method().as_str(), "POST");
        assert!(
            !body(&mut fallback)["input"]
                .to_string()
                .contains("first note")
        );
        reply(fallback, 400, json!({"error":{"message":"test failure"}}));
        recover(&mut terminal);
        let mut retry = request();
        restored = draft(&body(&mut retry));
        reply(retry, 200, text("recovered"));
    } else if end == End::Cancel {
        recover(&mut terminal);
        let (mut next, req) = open(&server);
        restored = draft(&req);
        complete(&mut next, text("recovered"));
    } else if end == End::Refusal {
        // Only the middle steer was rejected. It must still be editable
        // by its original spelling after the final response refuses.
        terminal.wait_for("1 back in the input", "enter queues a message");
        let screen = terminal.visible();
        let returned = screen
            .lines()
            .rev()
            .find_map(|line| line.trim().strip_prefix("› "))
            .unwrap();
        let id = TYPED
            .iter()
            .position(|&p| p == returned)
            .unwrap_or_else(|| panic!("{screen}"));
        terminal.send("\r");
        let (mut next, req) = open(&server);
        let last = req["input"].as_array().unwrap().last().unwrap();
        assert_eq!(
            last["content"][0]["text"],
            "Changed after submission\n\nsecond"
        );
        restored.extend([id as u64, 2]);
        complete(&mut next, text("recovered"));
    } else if mask != 7 || end == End::Tool {
        let (mut next, req) = open(&server);
        let users: Vec<_> = req["input"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|item| item["role"] == "user")
            .skip(1)
            .map(|item| item["content"][0]["text"].as_str().unwrap())
            .collect();
        if end == End::Tool {
            assert_eq!(users, PROMPTS);
        } else {
            let mut expected = vec![];
            let mut deferred = vec![];
            for (i, prompt) in PROMPTS.iter().enumerate() {
                if mask & (1 << i) != 0 {
                    expected.push(*prompt);
                } else {
                    deferred.push(*prompt);
                }
            }
            let batch = deferred.join("\n\n");
            expected.push(&batch);
            assert_eq!(users, expected);
        }
        assert!(
            !req["input"]
                .to_string()
                .contains("Changed after submission")
        );
        complete(&mut next, text("next reply"));
        terminal.wait("next reply");
    }
    terminal.wait("Worked for");
    let screen = terminal.visible();
    terminal.finish();
    let dir = session(&f);
    let meta: Value =
        serde_json::from_slice(&fs::read(dir.join(".state/meta.json")).unwrap()).unwrap();
    let mut row = vec![mask, end as u64, meta["model_calls"].as_u64().unwrap()];
    let journal: Vec<Value> = fs::read_to_string(dir.join("log/journal.jsonl"))
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    for reply in [
        "initial reply",
        "middle reply",
        "continued reply",
        "temporary fragment",
    ] {
        let copies = screen.matches(reply).count();
        assert_eq!(
            copies,
            journal
                .iter()
                .filter(|e| e["kind"] == "assistant" && e["text"] == reply)
                .count(),
            "{screen}\n{journal:?}"
        );
        row.push(copies as u64);
    }
    let mut batch = 0;
    for event in journal {
        if event["kind"] == "assistant" {
            batch += 1;
        }
        if event["kind"] == "user" && event["queued"] == true {
            let id = PROMPTS.iter().position(|s| event["text"] == *s).unwrap() as u64;
            row.extend([id, if event["steered"] == true { batch } else { 0 }]);
        } else if end == End::Answer && event["kind"] == "user" && batch > 0 {
            for line in event["text"].as_str().unwrap().split("\n\n") {
                let id = PROMPTS.iter().position(|&s| s == line).unwrap() as u64;
                row.extend([id, 0]);
            }
        }
    }
    row.extend(restored);
    let messages: Vec<Value> =
        serde_json::from_slice(&fs::read(dir.join("messages.json")).unwrap()).unwrap();
    row.push(messages.len() as u64);
    row
}

#[test]
fn batch_delivery_and_recovery() {
    let mut rows = Vec::new();
    for mask in 0..8 {
        rows.push(run(mask, End::Answer));
    }
    rows.push(run(7, End::Tool));
    rows.push(run(5, End::Disconnect));
    rows.push(run(7, End::Split));
    rows.push(run(7, End::Cancel));
    rows.push(run(5, End::Refusal));
    observe("steering.json", &rows);
}

// Even when steering is configured, a capped request must use ordinary HTTP.
// The tool runs in the current turn; the next admission precedes queue delivery.
fn budget(graph: bool, cap: Option<u64>) -> Vec<u64> {
    const PROGRAM: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl");
    const NOTE: &str = "hold pending note";
    const LIVE: &str = "live accepted note";
    let f = Fixture::new();
    let home = f.home.path().canonicalize().unwrap();
    let server = TcpListener::bind("127.0.0.1:0").unwrap();
    server.set_nonblocking(true).unwrap();
    let base = if cap.is_some() {
        f.base.clone()
    } else {
        format!("http://{}", server.local_addr().unwrap())
    };
    let settings = json!({"api_base":base,"mid_turn_steering":true,"model":"unpriced-local","auth":"none",
        "session_titles":"off","project_instructions":false,"status_line":false,"progress_updates":false,
        "projects":{(home.to_str().unwrap()):"trusted"}, "shell_environment_policy":{"inherit":"none"},
        "max_cost_usd":cap.map(|c| c as f64/100.),"stream_max_retries":0,"request_max_retries":0,
        "unbounded_connection_retries":false});
    fs::write(home.join("config.json"), settings.to_string()).unwrap();
    let args = if graph {
        ["--terminal-program", PROGRAM, "--allow-bash"]
    } else {
        ["--context-policy", "full", "--allow-bash"]
    };
    let mut terminal = Terminal::sized(&f, &args, 45, 126);
    terminal.wait("Ask anything");
    terminal.send("start work\r");
    let measured = |mut payload: Value, first: bool| {
        payload["usage"] = json!({"input_tokens":40,"output_tokens":2,"input_tokens_details":{"cached_tokens":if first {8} else {0}},"cost_usd":if first {0.02} else {0.01}});
        payload
    };
    let call = bash("printf x >> marker; printf finished");
    let first = if cap.is_none() {
        let (mut ws, first) = open(&server);
        terminal.wait("esc to interrupt");
        terminal.send(&format!("{LIVE}\r{NOTE}\r"));
        for note in [LIVE, NOTE] {
            assert_eq!(
                receive(&mut ws),
                json!({"type":"response.steer","previous_response_id":"initial","input":note})
            );
        }
        send(&mut ws, json!({"type":"response.steer.accepted"}));
        send(&mut ws, json!({"type":"response.steer.failed"}));
        send(
            &mut ws,
            json!({"type":"response.completed","response":measured(text("initial reply"),true)}),
        );
        send(
            &mut ws,
            json!({"type":"response.created","response":{"id":"continued"}}),
        );
        send(
            &mut ws,
            json!({"type":"response.completed","response":measured(call,false)}),
        );
        first
    } else {
        let mut req = f.request("/responses");
        assert_eq!(req.method().as_str(), "POST");
        let first = body(&mut req);
        terminal.wait("esc to interrupt");
        terminal.send(&format!("{NOTE}\r"));
        terminal.wait("take back");
        reply(req, 200, measured(call, true));
        first
    };
    assert_eq!(first["tools"][0]["name"], "bash");
    let blocked = cap == Some(2);
    let mut restored = 0;
    let mut sends = 1;
    if blocked {
        terminal.wait_for("1 back in the input", "take back");
        terminal.wait(&format!("› {NOTE}"));
        restored = terminal.visible().matches(NOTE).count();
        assert_eq!(restored, 1);
        terminal.send("\x15");
        terminal.wait("Ask anything");
    } else {
        let answer = measured(text("all finished"), false);
        let next = if cap.is_none() {
            let (mut ws, next) = open(&server);
            send(
                &mut ws,
                json!({"type":"response.completed","response":answer}),
            );
            next
        } else {
            let mut req = f.request("/responses");
            assert_eq!(req.method().as_str(), "POST");
            let next = body(&mut req);
            reply(req, 200, answer);
            next
        };
        sends += 1;
        assert_eq!(first["prompt_cache_key"], next["prompt_cache_key"]);
        let input = next["input"].to_string();
        assert_eq!(input.matches(LIVE).count(), usize::from(cap.is_none()));
        assert_eq!(input.matches(NOTE).count(), 1);
        assert!(input.find("function_call_output").unwrap() < input.find(NOTE).unwrap());
        if cap.is_none() {
            assert!(input.find(LIVE).unwrap() < input.find("function_call_output").unwrap());
        }
        terminal.wait("all finished");
        terminal.wait_for("shortcuts", "esc to interrupt");
    }
    terminal.finish();
    assert!(f.server.try_recv().unwrap().is_none());
    assert!(
        server
            .accept()
            .is_err_and(|e| e.kind() == io::ErrorKind::WouldBlock)
    );
    let written = fs::read_to_string(home.join("marker")).unwrap();
    assert_eq!(written, "x");
    let dir = session(&f);
    let log = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
    let events: Vec<Value> = log
        .lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect();
    let kind = |name: &str| {
        events
            .iter()
            .filter(|e| e["type"] == name)
            .collect::<Vec<_>>()
    };
    let queued = kind("user")
        .into_iter()
        .filter(|e| e["queued"] == true)
        .collect::<Vec<_>>();
    let live = queued.iter().filter(|e| e["steered"] == true).count();
    let usage = kind("usage");
    for (i, e) in usage.iter().enumerate() {
        assert_eq!(e["cache_measured"], true);
        assert_eq!(e["cached_tokens"], if i == 0 { 8 } else { 0 });
        assert_eq!(e["cache_write_tokens"], 0);
        assert_eq!(e["cost_usd"], if i == 0 { 0.02 } else { 0.01 });
    }
    assert_eq!(usage.len(), sends + usize::from(cap.is_none()));
    assert_eq!(kind("tool_start").len(), 1);
    assert_eq!(kind("tool_end").len(), 1);
    assert_eq!(kind("sigil_graph").len(), usize::from(graph));
    let result = kind("result");
    assert_eq!(result.len(), 1);
    assert_eq!(
        result[0]["status"],
        if blocked { "stopped_max_cost" } else { "done" }
    );
    let transcript = fs::read_to_string(dir.join("transcript.json")).unwrap();
    assert_eq!(transcript.matches(NOTE).count(), usize::from(!blocked));
    assert_eq!(transcript.matches(LIVE).count(), usize::from(cap.is_none()));
    vec![
        cap.unwrap_or(0),
        sends as u64,
        usage.len() as u64,
        live as u64,
        (queued.len() - live) as u64,
        restored as u64,
        written.len() as u64,
        (result[0]["status"] == "stopped_max_cost").into(),
    ]
}

#[test]
fn sigil_budget() {
    let mut rows = Vec::new();
    for cap in [None, Some(2), Some(3)] {
        let native = budget(false, cap);
        let graph = budget(true, cap);
        assert_eq!(graph, native);
        rows.push(graph);
    }
    observe("sigilSteerBudget.json", &rows);
}
