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
    open_as(server, "initial")
}

fn open_as(server: &TcpListener, id: &str) -> (Socket, Value) {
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
        json!({"type":"response.created","response":{"id":id}}),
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
    let screen = terminal.wait_reclaim_frame(|v| {
        v.contains("3 back in the input")
            && !v.contains("enter queues a message")
            && !v.contains("esc to interrupt")
            && v.contains("independent-marker")
            && TYPED.iter().all(|line| v.contains(*line))
    });
    assert!(screen.contains("independent-marker"), "{screen}");
    for line in TYPED {
        assert_eq!(screen.matches(line).count(), 1, "{screen}");
    }
    assert!(!screen.contains("initial reply") && !screen.contains("temporary fragment"));
}

fn draft(req: &Value) -> Vec<u64> {
    let input = &req["input"];
    for fragment in ["initial reply", "temporary fragment", "independent-marker"] {
        assert!(!input.to_string().contains(fragment), "{input}");
    }
    let last = input.as_array().unwrap().last().unwrap();
    assert!(last["role"] == "user" && last["content"][0]["text"] == TYPED.join("\n\n"));
    for line in TYPED {
        assert_eq!(input.to_string().matches(line).count(), 1);
    }
    last["content"][0]["text"]
        .as_str()
        .unwrap()
        .split("\n\n")
        .flat_map(|line| [TYPED.iter().position(|&p| p == line).unwrap() as u64, 2])
        .collect()
}

fn quoted_reply(socket: &mut Socket, first: bool) {
    let (answer, input, reads, output, cost) = if first {
        ("initial reply", 40, 8, 2, 0.02)
    } else {
        ("recovered", 13, 0, 7, 0.03)
    };
    let mut data = text(answer);
    data["id"] = json!(if first { "initial" } else { "resubmitted" });
    data["usage"] = json!({"input_tokens":input,"output_tokens":output,"cost_usd":cost,
        "input_tokens_details":{"cached_tokens":reads,"cache_write_tokens":0,
        "cache_write_tokens_details":{"ttl_30m_tokens":0,"ttl_12h_tokens":0}}});
    send(socket, json!({"type":"response.completed","response":data}));
}

fn check_recovery(
    f: &Fixture,
    end: End,
    paid: bool,
    journal: &[Value],
    meta: &Value,
    snapshot: &Value,
) {
    let events = |kind: &str| {
        journal
            .iter()
            .filter(|e| e["type"] == kind)
            .collect::<Vec<_>>()
    };
    let results = events("result");
    assert_eq!(results.len(), 2);
    assert!(
        results[0]["status"]
            == if end == End::Cancel {
                "interrupted"
            } else {
                "error"
            }
    );
    assert!(results[1]["status"] == "done");
    assert_eq!(events("model_call").len(), 2);
    let users = events("user");
    assert_eq!(users.len(), 2);
    assert!(users[0]["text"] == "begin" && users[1]["text"] == TYPED.join("\n\n"));
    assert!(
        users
            .iter()
            .all(|e| e["queued"] == false && e["steered"] == false)
    );
    let assistants = events("assistant");
    assert_eq!(assistants.len(), 1);
    assert!(assistants[0]["text"] == "recovered");
    let trace = f
        .home
        .path()
        .join("trace")
        .join(session(f).file_name().unwrap())
        .join("requests.jsonl");
    let records = fs::read_to_string(trace)
        .unwrap()
        .lines()
        .map(|s| serde_json::from_str::<Value>(s).unwrap())
        .collect::<Vec<_>>();
    let attempts = 2 + usize::from(!paid && end == End::Disconnect);
    assert_eq!(records.len(), 2 * attempts);
    for (i, [request, response]) in records.as_chunks::<2>().0.iter().enumerate() {
        assert!(request["kind"] == "request" && request["n"] == i + 1);
        assert!(
            response["kind"] == "response"
                && response["n"] == request["n"]
                && response["ok"] == (i + 1 == attempts)
        );
        if i == 1 && attempts == 3 {
            assert!(response["status"] == 400);
        }
    }
    let charges = events("usage");
    assert_eq!(charges.len(), 1 + usize::from(paid));
    let mut stamps = std::collections::HashSet::new();
    for (i, e) in charges.iter().enumerate() {
        let id = uuid::Uuid::parse_str(e["billing_id"].as_str().unwrap()).unwrap();
        assert!(!id.is_nil() && stamps.insert(id));
        assert!(
            e["turn"] == i + 1 && e["request"] == if i + 1 == charges.len() { attempts } else { 1 }
        );
    }
    assert!(
        meta["billing_receipt"].is_null()
            && meta["last_billing_id"] == charges.last().unwrap()["billing_id"]
    );
    let before = &results[0]["usage"];
    assert!(before["model_calls"] == usize::from(paid) && before["turn"] == usize::from(paid));
    for m in [meta, &results[1]["usage"]] {
        assert!(m["model_calls"] == charges.len() && m["turn"] == charges.len());
    }
    if !paid {
        // HTTP recovery has no usage; the fresh socket reports 12/3.
        // Neither successful request inherits evidence from the failed flight.
        assert!(
            before["input_tokens"] == 0
                && before["output_tokens"] == 0
                && before["cost_usd"] == 0.0
        );
        let measured = end == End::Cancel;
        for m in [charges[0], meta, &results[1]["usage"]] {
            assert!(m["input_tokens"] == if measured { 12 } else { 0 });
            assert!(m["output_tokens"] == if measured { 3 } else { 0 });
            assert!(m["cached_tokens"] == 0 && m["cache_write_tokens"] == 0);
            assert!(m["usage_complete"] == measured);
        }
        if !measured {
            assert!(charges[0]["cost_usd"].is_null() && meta["cost_known"] == false);
        }
    } else {
        let totals = |m: &Value, input: u64, reads: u64, output: u64, cost: f64| {
            assert!(
                m["input_tokens"] == input
                    && m["cached_tokens"] == reads
                    && m["cache_write_tokens"] == 0
                    && m["output_tokens"] == output
            );
            assert!(
                m["usage_complete"] == true && m["cost_known"] == true && m["cost_usd"] == cost
            );
        };
        for e in &charges {
            assert!(e["cache_measured"] == true && e["provider_cost_usd"] == e["cost_usd"]);
        }
        assert!(snapshot["last_billing_id"] == charges[0]["billing_id"]);
        totals(snapshot, 40, 8, 2, 0.02);
        totals(charges[0], 40, 8, 2, 0.02);
        totals(charges[1], 13, 0, 7, 0.03);
        totals(before, 40, 8, 2, 0.02);
        for m in [meta, &results[1]["usage"]] {
            totals(m, 53, 8, 9, 0.05);
            assert!(
                m["economics"]["calls"] == 2
                    && m["economics"]["missing"] == 0
                    && m["cost_limit_extra_usd"] == 0.0
            );
        }
    }
}

fn run(mask: u64, end: End) -> Vec<u64> {
    run_case(mask, end, false)
}

fn run_case(mask: u64, end: End, paid: bool) -> Vec<u64> {
    let aborted = matches!(end, End::Disconnect | End::Cancel);
    assert!(!paid || aborted);
    let f = Fixture::new();
    let server = TcpListener::bind("127.0.0.1:0").unwrap();
    server.set_nonblocking(true).unwrap();
    let home = f.home.path();
    fs::create_dir(home.join("commands")).unwrap();
    fs::write(home.join("commands/inspect.md"), "Inspect $ARGUMENTS").unwrap();
    let mut settings = json!({
        "api_base":format!("http://{}",server.local_addr().unwrap()),
        "mid_turn_steering":true,"session_titles":"off","stream_max_retries":0,
        "request_max_retries":0,"unbounded_connection_retries":false,
        "projects":{(home.canonicalize().unwrap().to_str().unwrap()):"trusted"}
    });
    if paid {
        settings["model"] = json!("unpriced-local");
        settings["auth"] = json!("none");
    }
    fs::write(home.join("config.json"), settings.to_string()).unwrap();
    let mut terminal = Terminal::sized(&f, &["--allow-bash"], 50, 124);
    terminal.wait("Ask anything");
    terminal.send("begin\r");
    let (mut ws, original) = open(&server);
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
            if paid {
                quoted_reply(&mut ws, true);
            } else if aborted {
                // Still supersede a decoded A, but without terminal usage evidence.
                send(
                    &mut ws,
                    json!({"type":"response.completed","response":text("initial reply")}),
                );
            } else {
                complete(&mut ws, text("initial reply"));
            }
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

    let mut snapshot = Value::Null;
    let mut restored = vec![];
    let http = if end == End::Disconnect && !paid {
        server.set_nonblocking(false).unwrap();
        Some(tiny_http::Server::from_listener(server.try_clone().unwrap(), None).unwrap())
    } else {
        None
    };
    if aborted {
        let request = || {
            let req = http
                .as_ref()
                .unwrap()
                .recv_timeout(Duration::from_secs(6))
                .unwrap()
                .unwrap();
            assert!(req.method().as_str() == "POST" && req.url() == "/responses");
            req
        };
        if http.is_some() {
            let mut fallback = request();
            let view = body(&mut fallback);
            assert!(
                view["input"] == original["input"]
                    && !view["input"].to_string().contains("first note")
            );
            reply(fallback, 400, json!({"error":{"message":"test failure"}}));
        }
        recover(&mut terminal);
        // No resend before a distinct user action. The original listener also
        // catches unwanted HTTP POSTs on the socket-only schedules.
        if let Some(http) = &http {
            assert!(http.try_recv().unwrap().is_none());
        } else {
            assert!(
                server
                    .accept()
                    .is_err_and(|e| e.kind() == io::ErrorKind::WouldBlock)
            );
        }
        let dir = session(&f);
        snapshot =
            serde_json::from_slice(&fs::read(dir.join(".state/meta.json")).unwrap()).unwrap();
        assert!(
            snapshot["model_calls"] == usize::from(paid) && snapshot["turn"] == usize::from(paid)
        );
        assert!(snapshot["billing_receipt"].is_null());
        assert_eq!(snapshot["last_billing_id"].is_string(), paid);
        let prompts: Vec<Value> =
            serde_json::from_slice(&fs::read(dir.join("messages.json")).unwrap()).unwrap();
        assert!(prompts.len() == 1 && prompts[0]["text"] == "begin");
        terminal.send("\r");
        if http.is_some() {
            let mut retry = request();
            restored = draft(&body(&mut retry));
            reply(retry, 200, text("recovered"));
        } else {
            let (mut next, req) = if paid {
                open_as(&server, "resubmitted")
            } else {
                open(&server)
            };
            restored = draft(&req);
            if paid {
                quoted_reply(&mut next, false);
            } else {
                complete(&mut next, text("recovered"));
            }
        }
        terminal.wait("recovered");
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
    if let Some(http) = &http {
        assert!(http.try_recv().unwrap().is_none());
    } else if aborted {
        assert!(
            server
                .accept()
                .is_err_and(|e| e.kind() == io::ErrorKind::WouldBlock)
        );
    }
    let dir = session(&f);
    let meta: Value =
        serde_json::from_slice(&fs::read(dir.join(".state/meta.json")).unwrap()).unwrap();
    let mut row = vec![mask, end as u64, meta["model_calls"].as_u64().unwrap()];
    let journal: Vec<Value> = fs::read_to_string(dir.join("log/journal.jsonl"))
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    if aborted {
        check_recovery(&f, end, paid, &journal, &meta, &snapshot);
    }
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
    if aborted {
        assert_eq!(messages.len(), 2);
        assert!(messages[1]["text"] == TYPED.join("\n\n"));
    }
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

#[test]
fn paid_superseded_steers_require_explicit_resubmission() {
    for (mask, end) in [(5, End::Disconnect), (7, End::Cancel)] {
        let row = run_case(mask, end, true);
        assert_eq!(row, [mask, end as u64, 2, 0, 0, 0, 0, 0, 2, 1, 2, 2, 2, 2]);
    }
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

#[derive(Clone, Copy, PartialEq)]
enum Held {
    Enriched,
    Conflict,
    Duplicate,
    Cancelled,
    Rebound,
    WrongId,
    DeltaOnly,
    Disconnect,
    LateAccept,
}

// The CLI is the sole client. Keep the original listener until it exits, even
// on paths with no expected POST. Never submit the restored editor contents.
fn held_steer(cut: Held) -> Vec<u64> {
    use std::sync::mpsc;
    const START: &str = "check parcel";
    const NOTE: &str = "verify violet tag";
    const DELTA: &str = "provisional parcel";
    const FIRST: &str = "provisional parcel sealed";
    const LAST: &str = "inspection finished";
    let released = cut == Held::LateAccept;
    let f = Fixture::new();
    let home = f.home.path().canonicalize().unwrap();
    let server = TcpListener::bind("127.0.0.1:0").unwrap();
    server.set_nonblocking(true).unwrap();
    let settings = json!({"api_base":format!("http://{}",server.local_addr().unwrap()),
        "mid_turn_steering":true,"model":"unpriced-local","auth":"none",
        "session_titles":"off","project_instructions":false,"progress_updates":false,
        "projects":{(home.to_str().unwrap()):"trusted"},"stream_max_retries":0,
        "request_max_retries":0,"unbounded_connection_retries":false});
    fs::write(home.join("config.json"), settings.to_string()).unwrap();
    let mut t = Terminal::sized(&f, &["--context-policy", "full", "--no-bash"], 45, 126);
    t.wait_reclaim_frame(|v| v.contains("Ask anything"));
    t.send(&format!("{START}\r"));
    let (mut ws, create) = open(&server);
    ws.get_ref()
        .set_write_timeout(Some(Duration::from_secs(5)))
        .unwrap();
    let input = create["input"].to_string();
    assert!(input.contains(START) && !input.contains(NOTE));
    t.wait_reclaim_frame(|v| v.contains("esc to interrupt"));
    t.send(&format!("{NOTE}\r"));
    assert!(
        receive(&mut ws)
            == json!({"type":"response.steer","previous_response_id":"initial","input":NOTE})
    );
    send(
        &mut ws,
        json!({"type":"response.output_text.delta","delta":DELTA}),
    );
    t.wait_reclaim_frame(|v| v.contains(DELTA));
    let paid = |id: &str, answer: &str, input: u64, cached: u64, output: u64, cost: f64| {
        let mut r = text(answer);
        r["id"] = json!(id);
        r["usage"] = json!({"input_tokens":input,"output_tokens":output,"cost_usd":cost,
            "input_tokens_details":{"cached_tokens":cached,"cache_write_tokens":0,
                "cache_write_tokens_details":{"ttl_30m_tokens":0,"ttl_12h_tokens":0}}});
        json!({"type":"response.completed","response":r})
    };
    let initial = paid("initial", FIRST, 40, 8, 2, 0.02);
    match cut {
        Held::Enriched | Held::Conflict => {
            let mut bare = initial.clone();
            bare["response"].as_object_mut().unwrap().remove("usage");
            send(&mut ws, bare);
        }
        Held::DeltaOnly | Held::Cancelled | Held::Rebound | Held::WrongId => {}
        _ => send(&mut ws, initial.clone()),
    }
    // A protocol Pong (not a steer acknowledgement) requires another socket
    // read after the previous frame. A server write or seeing DELTA is weaker.
    ws.send(Message::Ping(vec![118].into())).unwrap();
    assert!(matches!(ws.read(), Ok(Message::Pong(p)) if p[..] == [118u8]));

    // The HTTP peer is ready before EOF. A quiet poll cannot end it; wait for
    // the process exit signal, including while clearing the recovered draft.
    server.set_nonblocking(false).unwrap();
    let http = tiny_http::Server::from_listener(server, None).unwrap();
    let (exit, finished) = mpsc::channel();
    let (count, observed) = mpsc::channel();
    let peer = std::thread::spawn(move || {
        let limit = Instant::now() + Duration::from_secs(22);
        let mut posts = 0usize;
        loop {
            assert!(Instant::now() < limit, "fallback observation stalled");
            if let Some(mut req) = http.recv_timeout(Duration::from_millis(20)).unwrap() {
                assert_eq!(posts, 0, "extra fallback");
                assert!(req.method().as_str() == "POST" && req.url() == "/responses");
                assert!(super::header(&req, "authorization").is_none());
                let retry = body(&mut req);
                assert!(retry["input"] == create["input"] && !retry.to_string().contains(NOTE));
                posts += 1;
                reply(req, 400, json!({"error":{"message":"fixture stopped"}}));
            } else if !matches!(finished.try_recv(), Err(mpsc::TryRecvError::Empty)) {
                break;
            }
        }
        assert!(http.try_recv().unwrap().is_none());
        count.send(posts).unwrap();
    });
    // Malformed traffic must not manufacture a new turn. A genuine late
    // usage report can fill an empty slot but cannot replace a prior bill.
    match cut {
        Held::Enriched => send(&mut ws, initial),
        Held::Duplicate => send(&mut ws, paid("initial", FIRST, 13, 0, 7, 0.03)),
        Held::Conflict => send(&mut ws, paid("initial", LAST, 40, 8, 2, 0.02)),
        Held::Cancelled => {
            let mut packet = initial;
            packet["type"] = json!("response.cancelled");
            packet["response"]["status"] = json!("cancelled");
            send(&mut ws, packet);
        }
        Held::Rebound => send(
            &mut ws,
            json!({"type":"response.created","response":{"id":"replacement"}}),
        ),
        Held::WrongId => {
            let mut packet = initial;
            packet["response_id"] = json!("other");
            send(&mut ws, packet);
        }
        _ => {}
    }
    let screen = if released {
        send(&mut ws, json!({"type":"response.steer.accepted"}));
        send(
            &mut ws,
            json!({"type":"response.created","response":{"id":"next"}}),
        );
        send(&mut ws, paid("next", LAST, 13, 0, 7, 0.03));
        let screen = t.wait_reclaim_frame(|v| {
            v.contains(LAST) && v.contains("shortcuts") && !v.contains("esc to interrupt")
        });
        drop(ws);
        screen
    } else {
        drop(ws);
        let screen = t.wait_reclaim_frame(|v| {
            v.contains("1 back in the input")
                && !v.contains("esc to interrupt")
                && !v.contains("enter queues a message")
                && !v.contains(DELTA)
                && v.lines().any(|s| s.trim().strip_prefix("› ") == Some(NOTE))
        });
        assert_eq!(screen.matches(NOTE).count(), 1);
        t.send("\x15");
        t.wait_reclaim_frame(|v| v.contains("Ask anything") && !v.contains(NOTE));
        screen
    };
    // Transcript entries begin with a space. Measure the editor in the same
    // settled frame on both paths, before the restored draft was cleared.
    let editor = screen
        .lines()
        .rev()
        .find_map(|line| line.strip_prefix("› "))
        .expect("missing composer");
    let restored = editor.matches(NOTE).count();
    assert_eq!(restored, usize::from(!released));
    t.finish();
    exit.send(()).unwrap();
    let posts = observed.recv_timeout(Duration::from_secs(3)).unwrap();
    peer.join().unwrap();
    assert!(f.server.try_recv().unwrap().is_none());

    let dir = session(&f);
    let records = |file| {
        fs::read_to_string(file)
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str::<Value>(line).unwrap())
            .collect::<Vec<_>>()
    };
    let trace = records(
        home.join("trace")
            .join(dir.file_name().unwrap())
            .join("requests.jsonl"),
    );
    assert_eq!(trace.len(), 2 * (1 + posts));
    for (i, [request, response]) in trace.as_chunks::<2>().0.iter().enumerate() {
        assert!(request["kind"] == "request" && request["n"] == i + 1);
        assert!(
            response["kind"] == "response"
                && response["n"] == request["n"]
                && response["ok"] == released
        );
        if i > 0 {
            assert!(response["status"] == 400);
        }
    }
    let log = records(dir.join("log/journal.jsonl"));
    let events = |name: &str| log.iter().filter(|e| e["type"] == name).collect::<Vec<_>>();
    let users = events("user");
    assert_eq!(users.len(), 1 + usize::from(released));
    assert!(
        users[0]["text"] == START && users[0]["queued"] == false && users[0]["steered"] == false
    );
    assert_eq!(events("model_call").len(), 1 + usize::from(released));
    let assistants = events("assistant");
    assert_eq!(assistants.len(), 2 * usize::from(released));
    if released {
        assert!(
            users[1]["text"] == NOTE && users[1]["queued"] == true && users[1]["steered"] == true
        );
        assert!(assistants[0]["text"] == FIRST && assistants[1]["text"] == LAST);
    }
    let prompts = fs::read_to_string(dir.join("messages.json")).unwrap();
    assert!(prompts.contains(START) && !prompts.contains(NOTE));
    let history = fs::read_to_string(dir.join("transcript.json")).unwrap();
    for marker in [NOTE, DELTA, LAST] {
        assert_eq!(history.matches(marker).count(), usize::from(released));
    }
    let meta: Value =
        serde_json::from_slice(&fs::read(dir.join(".state/meta.json")).unwrap()).unwrap();
    let result = events("result");
    assert_eq!(result.len(), 1);
    assert!(result[0]["status"] == if released { "done" } else { "error" });
    let usage = events("usage");
    let (calls, input, cached, output, cost) = match cut {
        Held::DeltaOnly => (0usize, 0, 0, 0, 0.0),
        Held::Disconnect | Held::Enriched | Held::Duplicate | Held::Cancelled => {
            (1, 40, 8, 2, 0.02)
        }
        Held::Conflict | Held::WrongId | Held::Rebound => (0, 0, 0, 0, 0.0),
        Held::LateAccept => (2, 53, 8, 9, 0.05),
    };
    assert_eq!(
        (posts, usage.len()),
        (usize::from(cut == Held::DeltaOnly), calls),
        "fallback POSTs and posted charges"
    );
    let totals = |m: &Value, i: u64, c: u64, o: u64, price: f64| {
        assert!(
            m["input_tokens"] == i
                && m["cached_tokens"] == c
                && m["cache_write_tokens"] == 0
                && m["output_tokens"] == o
        );
        assert!(m["usage_complete"] == true && m["cost_known"] == true && m["cost_usd"] == price);
    };
    for m in [&meta, &result[0]["usage"]] {
        totals(m, input, cached, output, cost);
        assert!(m["economics"]["calls"] == calls && m["economics"]["missing"] == 0);
        assert!(
            m["turn"] == calls && m["model_calls"] == calls && m["cost_limit_extra_usd"] == 0.0
        );
    }
    let mut stamps = std::collections::HashSet::new();
    for (i, e) in usage.iter().enumerate() {
        let id = uuid::Uuid::parse_str(e["billing_id"].as_str().unwrap()).unwrap();
        assert!(!id.is_nil() && stamps.insert(id));
        assert!(e["request"] == 1 && e["turn"] == i + 1 && e["cache_measured"] == true);
        assert!(e["cost_usd"] == e["provider_cost_usd"]);
        if i == 0 {
            totals(e, 40, 8, 2, 0.02);
        } else {
            totals(e, 13, 0, 7, 0.03);
        }
    }
    assert!(meta["billing_receipt"].is_null());
    if let Some(last) = usage.last() {
        assert!(meta["last_billing_id"] == last["billing_id"]);
    } else {
        assert!(meta["last_billing_id"].is_null());
    }

    let pairs = trace.as_chunks::<2>().0;
    let micros = |usd: &Value| {
        let value = usd.as_f64().unwrap() * 1_000_000.0;
        assert!(value.is_finite() && value >= 0.0 && value < u64::MAX as f64);
        value.round() as u64
    };
    let mut row = vec![
        restored as u64,
        posts as u64,
        pairs.len() as u64,
        pairs.iter().filter(|pair| pair[1]["ok"] == true).count() as u64,
        users.len() as u64,
        users.iter().filter(|e| e["steered"] == true).count() as u64,
        assistants.len() as u64,
        events("model_call").len() as u64,
        stamps.len() as u64,
        meta["model_calls"].as_u64().unwrap(),
        meta["turn"].as_u64().unwrap(),
        meta["input_tokens"].as_u64().unwrap(),
        meta["cached_tokens"].as_u64().unwrap(),
        meta["output_tokens"].as_u64().unwrap(),
        micros(&meta["cost_usd"]),
        micros(&meta["cost_limit_extra_usd"]),
    ];
    assert!(usage.len() <= 2);
    for i in 0..2 {
        row.extend(match usage.get(i) {
            Some(e) => [
                e["request"].as_u64().unwrap(),
                e["turn"].as_u64().unwrap(),
                micros(&e["cost_usd"]),
            ],
            None => [0; 3],
        });
    }
    row
}

#[test]
fn disconnect_with_outstanding_steer() {
    let rows = [Held::DeltaOnly, Held::LateAccept, Held::Disconnect].map(held_steer);
    observe("socketHeld.json", &rows);
}

#[derive(Clone, Copy, PartialEq)]
enum IdentityCut {
    StaleFailure,
    StaleItem,
    UnpricedRefusal,
}

#[test]
fn stale_failure_after_idless_creation_cannot_charge_the_predecessor_twice() {
    identity_cut(IdentityCut::StaleFailure);
}

#[test]
fn stale_output_item_after_two_paid_responses_aborts_without_publication() {
    identity_cut(IdentityCut::StaleItem);
}

#[test]
fn paid_predecessor_does_not_hide_an_unpriced_continuation_refusal() {
    identity_cut(IdentityCut::UnpricedRefusal);
}

fn identity_cut(cut: IdentityCut) {
    use std::sync::mpsc;
    const START: &str = "sort paint cards";
    const X: &str = "retain crimson";
    const Y: &str = "separate indigo";
    const A: &str = "provisional palette";
    const B: &str = "provisional swatch";
    const PRIVATE: &str = "CobaltDiscardMarker";
    let idless = cut == IdentityCut::StaleFailure;
    let refusal = cut == IdentityCut::UnpricedRefusal;
    let f = Fixture::new();
    let home = f.home.path().canonicalize().unwrap();
    let server = TcpListener::bind("127.0.0.1:0").unwrap();
    server.set_nonblocking(true).unwrap();
    // Longer than the PTY wait: neither an idle timeout nor EOF may stand
    // in for recognizing the offending packet.
    let config = json!({"api_base":format!("http://{}",server.local_addr().unwrap()),
        "auth":"none","model":"unpriced-local","mid_turn_steering":true,
        "session_titles":"off","project_instructions":false,"progress_updates":false,
        "projects":{(home.to_str().unwrap()):"trusted"},"stream_idle_timeout_ms":60000,
        "stream_max_retries":0,"request_max_retries":0,"unbounded_connection_retries":false});
    fs::write(home.join("config.json"), config.to_string()).unwrap();
    let mut t = Terminal::sized(&f, &["--context-policy", "full", "--no-bash"], 45, 126);
    t.wait_reclaim_frame(|v| v.contains("Ask anything"));
    t.send(&format!("{START}\r"));
    let (mut ws, create) = open(&server);
    ws.get_ref()
        .set_write_timeout(Some(Duration::from_secs(5)))
        .unwrap();
    let input = create["input"].to_string();
    assert!(input.contains(START) && !input.contains(X) && !input.contains(Y));
    t.wait_reclaim_frame(|v| v.contains("esc to interrupt"));
    let steer = |t: &mut Terminal, ws: &mut Socket, id: &str, note: &str| {
        t.send(&format!("{note}\r"));
        assert!(
            receive(ws) == json!({"type":"response.steer","previous_response_id":id,"input":note})
        );
    };
    let usage = |i: u64, r: u64, o: u64, cost: f64| {
        json!({"input_tokens":i,"output_tokens":o,"cost_usd":cost,
        "input_tokens_details":{"cached_tokens":r,"cache_write_tokens":0,
            "cache_write_tokens_details":{"ttl_30m_tokens":0,"ttl_12h_tokens":0}}})
    };
    let u = usage(40, 8, 2, 0.02);
    steer(&mut t, &mut ws, "initial", X);
    if idless {
        // Only X is accepted. Keep Y outstanding across both completions.
        steer(&mut t, &mut ws, "initial", Y);
    }
    send(&mut ws, json!({"type":"response.steer.accepted"}));
    let mut first = text(A);
    first["id"] = json!("initial");
    first["usage"] = u.clone();
    send(
        &mut ws,
        json!({"type":"response.completed","response":first}),
    );
    let mut next = json!({"status":"in_progress"});
    if !idless {
        next["id"] = json!("second");
    }
    send(&mut ws, json!({"type":"response.created","response":next}));
    t.wait_reclaim_frame(|v| v.contains(A) && v.contains("esc to interrupt"));
    if !idless {
        steer(&mut t, &mut ws, "second", Y);
        send(&mut ws, json!({"type":"response.steer.accepted"}));
    }
    let mut second = text(B);
    second["id"] = json!("second");
    let third = json!({"type":"response.created","response":{"id":"third"}});
    match cut {
        IdentityCut::StaleFailure => {}
        IdentityCut::StaleItem => second["usage"] = usage(13, 0, 7, 0.03),
        IdentityCut::UnpricedRefusal => {
            second["output"] = json!([{"type":"message","role":"assistant",
            "content":[{"type":"refusal","refusal":PRIVATE}]}])
        }
    }
    send(
        &mut ws,
        json!({"type":"response.completed","response":second}),
    );
    if cut == IdentityCut::StaleItem {
        // B must already be paid evidence when stale content arrives in C.
        send(&mut ws, third.clone());
        t.wait_reclaim_frame(|v| v.contains(B) && v.contains("esc to interrupt"));
    }
    // Prove the client progressed beyond the last valid frame, including
    // the ID-less creation and the refusal held for predecessor decoding.
    ws.send(Message::Ping(vec![130].into())).unwrap();
    assert!(matches!(ws.read(), Ok(Message::Pong(bytes)) if bytes[..] == [130u8]));
    let fault = match cut {
        IdentityCut::StaleFailure => json!({"type":"response.failed","response":{"id":"initial",
            "status":"failed","usage":u,"error":{"code":"server_error","message":PRIVATE}}}),
        IdentityCut::StaleItem => {
            json!({"type":"response.output_item.done","response_id":"initial",
            "output_index":0,"item":text(PRIVATE)["output"][0]})
        }
        IdentityCut::UnpricedRefusal => third,
    };

    // Count and reject any replacement on the same port through child exit.
    server.set_nonblocking(false).unwrap();
    let http = tiny_http::Server::from_listener(server, None).unwrap();
    let (exit, finished) = mpsc::channel();
    let peer = std::thread::spawn(move || {
        let deadline = Instant::now() + Duration::from_secs(22);
        let mut requests = 0usize;
        loop {
            assert!(Instant::now() < deadline, "replacement observer stalled");
            if let Some(req) = http.recv_timeout(Duration::from_millis(20)).unwrap() {
                requests += 1;
                reply(
                    req,
                    400,
                    json!({"error":{"message":"unexpected replacement"}}),
                );
            } else if !matches!(finished.try_recv(), Err(mpsc::TryRecvError::Empty)) {
                break;
            }
        }
        assert!(http.try_recv().unwrap().is_none());
        requests
    });
    send(&mut ws, fault);
    // A shorter redraw can leave ASCII space cells at the right edge.
    // Keep column zero and the exact prompt to exclude transcript rows.
    let first = |line: &str| line.trim_end_matches(' ').strip_prefix("› ") == Some(X);
    let screen = t.wait_reclaim_frame(|v| {
        v.contains("2 back in the input")
            && !v.contains("esc to interrupt")
            && !v.contains("enter queues a message")
            && v.contains("Stopped")
            && v.lines().any(first)
            && v.lines().any(|line| line.trim() == Y)
    });
    drop(ws);
    let mut editor = screen.lines().skip_while(|line| !first(line)).skip(1);
    assert!(editor.next().unwrap().trim().is_empty() && editor.next().unwrap().trim() == Y);
    for note in [X, Y] {
        assert_eq!(screen.matches(note).count(), 1);
    }
    for marker in [A, B, PRIVATE] {
        assert!(!screen.contains(marker));
    }
    // Ctrl-U only cuts one line. Clear the whole draft without resubmission.
    t.send("\x03");
    t.wait_reclaim_frame(|v| v.contains("Cleared") && !v.contains(X) && !v.contains(Y));
    let raw = t.finish();
    exit.send(()).unwrap();
    assert_eq!(peer.join().unwrap(), 0, "unexpected replacement request");
    assert!(f.server.try_recv().unwrap().is_none());
    assert!(!raw.contains(PRIVATE));

    let dir = session(&f);
    let records = |file| {
        fs::read_to_string(file)
            .unwrap()
            .lines()
            .map(|s| serde_json::from_str::<Value>(s).unwrap())
            .collect::<Vec<_>>()
    };
    let trace = records(
        home.join("trace")
            .join(dir.file_name().unwrap())
            .join("requests.jsonl"),
    );
    assert_eq!(trace.len(), 2);
    assert!(trace[0]["kind"] == "request" && trace[0]["n"] == 1);
    assert!(
        trace[1]["kind"] == "response"
            && trace[1]["n"] == 1
            && trace[1]["ok"] == false
            && trace[1]["error"].is_string()
            && trace[1]["status"].is_null()
            && trace[1]["response"].is_null()
    );
    let journal = records(dir.join("log/journal.jsonl"));
    let events = |kind: &str| {
        journal
            .iter()
            .filter(|e| e["type"] == kind)
            .collect::<Vec<_>>()
    };
    let users = events("user");
    assert_eq!(users.len(), 1);
    assert!(
        users[0]["text"] == START && users[0]["steered"] == false && users[0]["queued"] == false
    );
    assert_eq!(events("model_call").len(), 1);
    assert!(events("assistant").is_empty());
    let results = events("result");
    assert_eq!(results.len(), 1);
    assert!(results[0]["status"] == if refusal { "stopped_refusal" } else { "error" });
    let prompts: Vec<Value> =
        serde_json::from_slice(&fs::read(dir.join("messages.json")).unwrap()).unwrap();
    assert!(prompts.len() == 1 && prompts[0]["text"] == START);
    let history = fs::read_to_string(dir.join("transcript.json")).unwrap();
    assert!(history.contains(START));
    let meta: Value =
        serde_json::from_slice(&fs::read(dir.join(".state/meta.json")).unwrap()).unwrap();
    for saved in [
        history,
        serde_json::to_string(&prompts).unwrap(),
        serde_json::to_string(&journal).unwrap(),
        serde_json::to_string(&trace).unwrap(),
        meta.to_string(),
    ] {
        for marker in [X, Y, A, B, PRIVATE] {
            assert!(!saved.contains(marker));
        }
    }
    check_identity_bills(cut, &events("usage"), &meta, &results[0]["usage"]);
}

fn check_identity_bills(cut: IdentityCut, bills: &[&Value], meta: &Value, result: &Value) {
    let refusal = cut == IdentityCut::UnpricedRefusal;
    let (calls, input, output, subtotal) = match cut {
        IdentityCut::StaleFailure => (1usize, 40, 2, 0.02),
        IdentityCut::StaleItem => (2, 53, 9, 0.05),
        IdentityCut::UnpricedRefusal => (2, 40, 2, 0.02),
    };
    assert_eq!(bills.len(), calls);
    let mut ids = std::collections::HashSet::new();
    for (i, bill) in bills.iter().enumerate() {
        let id = uuid::Uuid::parse_str(bill["billing_id"].as_str().unwrap()).unwrap();
        assert!(!id.is_nil() && ids.insert(id));
        assert!(bill["request"] == 1 && bill["turn"] == i + 1 && bill["cache_write_tokens"] == 0);
        let known = i == 0 || !refusal;
        assert!(
            bill["usage_complete"] == known
                && bill["cache_measured"] == known
                && bill["cost_known"] == known
        );
        if known {
            let (total, reads, out, cost) = if i == 0 {
                (40, 8, 2, 0.02)
            } else {
                (13, 0, 7, 0.03)
            };
            assert!(
                bill["input_tokens"] == total
                    && bill["cached_tokens"] == reads
                    && bill["output_tokens"] == out
            );
            assert!(bill["cost_usd"] == cost && bill["provider_cost_usd"] == cost);
        } else {
            assert!(
                bill["input_tokens"] == 0
                    && bill["cached_tokens"] == 0
                    && bill["output_tokens"] == 0
            );
            assert!(
                bill.get("cost_usd") == Some(&Value::Null) && bill["provider_cost_usd"].is_null()
            );
        }
    }
    assert!(
        meta["billing_receipt"].is_null()
            && meta["last_billing_id"] == bills.last().unwrap()["billing_id"]
    );
    for m in [meta, result] {
        assert!(
            m["model_calls"] == calls && m["turn"] == calls && m["economics"]["calls"] == calls
        );
        assert!(
            m["input_tokens"] == input
                && m["cached_tokens"] == 8
                && m["cache_write_tokens"] == 0
                && m["output_tokens"] == output
        );
        assert!(m["usage_complete"] == !refusal && m["cost_known"] == !refusal);
        assert!(m["cost_usd"] == subtotal && m["cost_limit_extra_usd"] == 0.0);
        let ledger = &m["economics"];
        assert!(ledger["input"] == input && ledger["read"] == 8);
        if refusal {
            // Unknown denominator, not a second measured zero-read response.
            assert!(ledger.get("missing") == Some(&Value::Null));
        } else {
            assert!(ledger["missing"] == 0);
        }
    }
}

#[test]
fn late_usage_requires_matching_identity_and_content() {
    for cut in [
        Held::Enriched,
        Held::Conflict,
        Held::Duplicate,
        Held::Cancelled,
        Held::WrongId,
        Held::Rebound,
    ] {
        held_steer(cut);
    }
}
