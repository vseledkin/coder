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

#[derive(Clone, Copy, PartialEq)]
enum End {
    Answer,
    Tool,
    Disconnect,
    Split,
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
    let mut terminal = Terminal::sized(&f, &["--allow-bash"], 32, 124);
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
        send(&mut ws, json!({"type":kind}));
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
        terminal.wait("back in the input");
        terminal.send("\r");
        let mut retry = request();
        let req = body(&mut retry);
        let last = req["input"].as_array().unwrap().last().unwrap();
        for line in last["content"][0]["text"].as_str().unwrap().split("\n\n") {
            let original = ["first note", "/inspect second", "last note"];
            restored.extend([original.iter().position(|&p| p == line).unwrap() as u64, 2]);
        }
        assert_eq!(restored, [0, 2, 1, 2, 2, 2]);
        reply(retry, 200, text("recovered"));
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
        assert_eq!(users.len(), 3, "request: {req}");
        for prompt in PROMPTS {
            assert!(users.contains(&prompt), "{users:?}");
        }
        assert!(
            !req["input"]
                .to_string()
                .contains("Changed after submission")
        );
        complete(&mut next, text("next reply"));
    }
    terminal.wait("Worked for");
    terminal.finish();
    let dir = session(&f);
    let meta: Value =
        serde_json::from_slice(&fs::read(dir.join(".state/meta.json")).unwrap()).unwrap();
    let mut row = vec![mask, end as u64, meta["model_calls"].as_u64().unwrap()];
    let mut batch = 0;
    for line in fs::read_to_string(dir.join("log/journal.jsonl"))
        .unwrap()
        .lines()
    {
        let event: Value = serde_json::from_str(line).unwrap();
        if event["kind"] == "assistant" {
            batch += 1;
        }
        if event["kind"] == "user" && event["queued"] == true {
            let id = PROMPTS.iter().position(|s| event["text"] == *s).unwrap() as u64;
            row.extend([id, if event["steered"] == true { batch } else { 0 }]);
        }
    }
    row.extend(restored);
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
    observe("steering.json", &rows);
}
