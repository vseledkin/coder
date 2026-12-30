//! Compare WebSocket steering, refusal recovery, and deferred delivery across CLI controls.
//! The historical and current controls receive keystrokes through a private plain-mode PTY.

// Rust guideline compliant 2026-08-12

use super::{Mode, child, response};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    fs,
    io::Write,
    net::{TcpListener, TcpStream},
    path::{Path, PathBuf},
    process::{Child, Command},
    time::{Duration, Instant},
};
use tokio_tungstenite::tungstenite::{Message, WebSocket, accept};
use wait_timeout::ChildExt;

#[path = "joint.rs"]
mod joint;
#[path = "joint_capture.rs"]
mod joint_capture;
pub(super) use joint::compare as joint;

const NOTES: [&str; 3] = ["fixture note A", "fixture note B", "fixture note A"];
const WAIT: Duration = Duration::from_secs(8);

fn packet(ws: &mut WebSocket<TcpStream>) -> Result<Value> {
    Ok(serde_json::from_str(ws.read()?.to_text()?)?)
}
fn send(ws: &mut WebSocket<TcpStream>, value: Value) -> Result<()> {
    ws.send(Message::text(value.to_string()))?;
    Ok(())
}
fn complete(ws: &mut WebSocket<TcpStream>, text: &str) -> Result<()> {
    let mut data = response(&json!(if text == "declined" {
        "refusal"
    } else {
        "answer"
    }))?;
    data["output"][0]["content"][0]["text"] = json!(text);
    send(ws, json!({"type":"response.completed","response":data}))
}
fn open(server: &TcpListener) -> Result<(WebSocket<TcpStream>, Value)> {
    upgrade(incoming(server)?)
}

fn incoming(server: &TcpListener) -> Result<TcpStream> {
    let start = Instant::now();
    let stream = loop {
        match server.accept() {
            Ok((stream, _)) => break stream,
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock && start.elapsed() < WAIT => {
                std::thread::sleep(Duration::from_millis(5))
            }
            _ => bail!("missing steering socket"),
        }
    };
    Ok(stream)
}

fn upgrade(stream: TcpStream) -> Result<(WebSocket<TcpStream>, Value)> {
    let (ws, request) = create(stream)?;
    ensure!(request["tools"] == json!([]), "unexpected steering tool");
    Ok((ws, request))
}

fn create(stream: TcpStream) -> Result<(WebSocket<TcpStream>, Value)> {
    stream.set_nonblocking(false)?;
    stream.set_read_timeout(Some(WAIT))?;
    stream.set_write_timeout(Some(WAIT))?;
    let mut ws = accept(stream).map_err(|_| anyhow::anyhow!("upgrade failed"))?;
    let request = packet(&mut ws)?;
    ensure!(
        request["type"] == "response.create",
        "unexpected steering request"
    );
    send(
        &mut ws,
        json!({"type":"response.created","response":{"id":"initial"}}),
    )?;
    Ok((ws, request))
}

fn notes(ws: &mut WebSocket<TcpStream>, keys: Option<&mut fs::File>) -> Result<()> {
    if let Some(keys) = keys {
        for note in NOTES {
            writeln!(keys, "{note}")?;
        }
    }
    for note in NOTES {
        ensure!(
            packet(ws)?
                == json!({"type":"response.steer","previous_response_id":"initial","input":note}),
            "out-of-order steer"
        );
    }
    Ok(())
}

fn exchange(
    server: &TcpListener,
    keys: Option<&mut fs::File>,
    split: bool,
    resume: bool,
) -> Result<Value> {
    let (mut ws, request) = open(server)?;
    if resume {
        complete(&mut ws, "answer")?;
        return Ok(request);
    }
    notes(&mut ws, keys)?;
    let ack = json!({"type":"response.steer.accepted"});
    send(&mut ws, ack.clone())?;
    send(&mut ws, ack.clone())?;
    complete(&mut ws, "first reply")?;
    if split {
        send(
            &mut ws,
            json!({"type":"response.created","response":{"id":"middle"}}),
        )?;
        complete(&mut ws, "middle reply")?;
    }
    send(&mut ws, ack)?;
    send(
        &mut ws,
        json!({"type":"response.created","response":{"id":"final"}}),
    )?;
    complete(&mut ws, "declined")?;
    Ok(request)
}

fn journal(dir: &Path) -> Result<Vec<Value>> {
    fs::read_to_string(dir.join("log/journal.jsonl"))?
        .lines()
        .map(|line| Ok(serde_json::from_str(line)?))
        .collect()
}

fn messages(input: &Value) -> Result<Vec<u64>> {
    input
        .as_array()
        .context("missing steering history")?
        .iter()
        .map(|item| {
            let (code, role) = match item["content"][0]["text"].as_str() {
                Some("begin") => (1, "user"),
                Some("first reply") => (2, "assistant"),
                Some("fixture note A") => (3, "user"),
                Some("fixture note B") => (4, "user"),
                Some("middle reply") => (5, "assistant"),
                Some("follow-up") => (6, "user"),
                _ => bail!("unexpected continuation text"),
            };
            ensure!(item["role"] == role, "wrong continuation role");
            Ok(code)
        })
        .collect()
}

#[derive(PartialEq)]
struct Capture {
    row: Vec<u64>,
    history: Value,
    events: Vec<Value>,
}

fn command(
    bin: &Path,
    root: &Path,
    mode: Mode<'_>,
    port: u16,
    resume: bool,
) -> Result<(Command, Option<fs::File>)> {
    let message = if resume { "follow-up" } else { "begin" };
    let mut cmd = child(bin, root);
    if let Mode::Graph(program) = mode {
        cmd.arg("--program").arg(program).args([
            "--entry",
            "Coder",
            "-p",
            message,
            "--loopback-task",
            "task",
            "--loopback-port",
            &port.to_string(),
        ]);
        if !resume {
            cmd.arg("--loopback-steering");
        }
        Ok((cmd, None))
    } else {
        let config = json!({
            "provider": "openai-responses", "api_base": format!("http://127.0.0.1:{port}"),
            "model": "local", "auth": "none", "mid_turn_steering": true, "session_titles": "off",
            "reasoning_summary": null, "request_max_retries": 0, "stream_max_retries": 0,
            "unbounded_connection_retries": false
        });
        fs::write(root.join("config.json"), config.to_string())?;
        let pair = nix::pty::openpty(None, None)?;
        let master = fs::File::from(pair.master);
        nix::fcntl::fcntl(
            &master,
            nix::fcntl::FcntlArg::F_SETFD(nix::fcntl::FdFlag::FD_CLOEXEC),
        )?;
        cmd.env("CODER_HOME", root)
            .arg("--plain")
            .stdin(fs::File::from(pair.slave));
        if resume {
            cmd.arg("-c");
        }
        if matches!(mode, Mode::Full) {
            cmd.args(["--context-policy", "full"]);
        }
        Ok((cmd, Some(master)))
    }
}

fn session_dir(root: &Path, graph: bool) -> Result<PathBuf> {
    if graph {
        Ok(root.join("task"))
    } else {
        Ok(fs::read_dir(root.join("sessions"))?
            .next()
            .context("no session")??
            .path())
    }
}

fn wait_result(dir: &Path, resume: bool) -> Result<Vec<Value>> {
    let start = Instant::now();
    loop {
        if let Ok(events) = journal(dir)
            && events.iter().filter(|e| e["type"] == "result").count() > usize::from(resume)
        {
            return Ok(events);
        }
        ensure!(start.elapsed() < WAIT, "missing steering result");
        std::thread::sleep(Duration::from_millis(5));
    }
}

// A timeout on accept alone cannot interrupt a stalled HTTP body. Closing
// the child also closes its socket. The outer error path always reaps it.
fn with_deadline<T>(child: &mut Child, serve: impl FnOnce() -> Result<T>) -> Result<T> {
    std::thread::scope(|scope| {
        let (done, wait) = std::sync::mpsc::channel();
        let timer = scope.spawn(move || {
            if matches!(
                wait.recv_timeout(WAIT),
                Err(std::sync::mpsc::RecvTimeoutError::Timeout)
            ) {
                let _ = child.kill();
                return true;
            }
            false
        });
        let result = serve();
        let _ = done.send(());
        ensure!(
            !timer
                .join()
                .map_err(|_| anyhow::anyhow!("HTTP timer failed"))?,
            "HTTP exchange timeout"
        );
        result
    })
}

fn run(bin: &Path, mode: Mode<'_>, split: bool) -> Result<Capture> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let graph = matches!(mode, Mode::Graph(_));
    let server = TcpListener::bind("127.0.0.1:0")?;
    server.set_nonblocking(true)?;
    let port = server.local_addr()?.port();
    let mut before = 0;
    let mut key = None;
    for resume in [false, true] {
        let message = if resume { "follow-up" } else { "begin" };
        let (mut cmd, mut keys) = command(bin, root, mode, port, resume)?;
        let log = root.join("stdout");
        let mut process = cmd.stdout(fs::File::create(&log)?).spawn()?;
        let captured = (|| -> Result<(Value, PathBuf)> {
            if let Some(k) = keys.as_mut() {
                writeln!(k, "{message}")?;
            }
            let body = if graph && resume {
                with_deadline(&mut process, || {
                    let listener = server.try_clone()?;
                    listener.set_nonblocking(false)?;
                    let http = tiny_http::Server::from_listener(listener, None)
                        .map_err(|_| anyhow::anyhow!("no resume server"))?;
                    let mut req = http.recv_timeout(WAIT)?.context("no resume request")?;
                    ensure!(req.url() == "/responses", "resume route");
                    let body = serde_json::from_reader(req.as_reader())?;
                    req.respond(
                        tiny_http::Response::from_string(response(&json!("answer"))?.to_string())
                            .with_header(
                                tiny_http::Header::from_bytes("Content-Type", "application/json")
                                    .map_err(|_| anyhow::anyhow!("header"))?,
                            ),
                    )?;
                    Ok(body)
                })?
            } else {
                exchange(&server, keys.as_mut(), split, resume)?
            };
            let dir = session_dir(root, graph)?;
            if let Some(k) = keys.as_mut() {
                wait_result(&dir, resume)?;
                writeln!(k, "/quit")?;
            }
            ensure!(
                process
                    .wait_timeout(WAIT)?
                    .context("process timeout")?
                    .success(),
                "steering fixture exit"
            );
            Ok((body, dir))
        })();
        if captured.is_err() {
            let _ = process.kill();
            let _ = process.wait();
        }
        let (body, dir) = captured?;
        let id = body["prompt_cache_key"]
            .as_str()
            .context("missing cache identity")?;
        ensure!(
            key.get_or_insert_with(|| id.to_owned()) == id,
            "rotated cache key"
        );
        let events = journal(&dir)?;
        let result = events
            .iter()
            .rev()
            .find(|e| e["type"] == "result")
            .context("session result")?;
        if !resume {
            ensure!(
                result["status"] == "stopped_refusal" && messages(&body["input"])? == [1],
                "missing refusal"
            );
            before = result["usage"]["model_calls"]
                .as_u64()
                .context("pre-resume receipts")?;
            if graph {
                let output: Value = serde_json::from_slice(&fs::read(&log)?)?;
                ensure!(
                    output["graph"]["visits"]
                        .as_array()
                        .context("missing graph")?
                        .iter()
                        .filter(|v| v["site"] == "prior" && v["outcome"] == "drained")
                        .count()
                        == 1,
                    "continuation not drained"
                );
            }
            continue;
        }
        ensure!(result["summary"] == "answer", "resume failed");
        let mut receipts = std::collections::HashSet::new();
        let mut observed = vec![];
        let mut refusals = 0;
        for e in events {
            match e["type"].as_str() {
                Some("usage") => {
                    ensure!(
                        receipts
                            .insert(e["billing_id"].as_str().context("no receipt")?.to_string()),
                        "repeated receipt"
                    );
                    observed.push(json!([
                        "usage",
                        e["input_tokens"],
                        e["cached_tokens"],
                        e["output_tokens"],
                        e["cost_known"]
                    ]));
                }
                Some("user") if e["queued"] == true => {
                    observed.push(json!(["queued", e["text"], e["steered"]]))
                }
                Some("assistant") => observed.push(json!(["assistant", e["text"]])),
                Some("refusal") => refusals += 1,
                _ => {}
            }
        }
        let mut row = vec![before, receipts.len() as u64, refusals];
        row.extend(messages(&body["input"])?);
        let history = serde_json::from_slice(&fs::read(dir.join("transcript.json"))?)?;
        return Ok(Capture {
            row,
            history,
            events: observed,
        });
    }
    bail!("missing resumed steering evidence")
}

pub(super) fn compare(bin: &Path, program: &Path, master: Option<&Path>) -> Result<Vec<Vec<u64>>> {
    let mut rows = vec![];
    for split in [false, true] {
        let full = run(bin, Mode::Full, split).context("native steering")?;
        for (path, mode) in [(bin, Mode::Default), (bin, Mode::Graph(program))]
            .into_iter()
            .chain(master.map(|m| (m, Mode::Default)))
        {
            let captured = run(path, mode, split).context("steering comparison")?;
            ensure!(full.row == captured.row, "steering row mismatch");
            ensure!(
                full.history == captured.history,
                "steering history mismatch"
            );
            ensure!(full.events == captured.events, "steering events mismatch");
        }
        rows.push(full.row);
    }
    eprintln!("Full: 2 acknowledged WebSocket continuation and resume cases matched");
    Ok(rows)
}

#[derive(Clone, Copy, Debug)]
enum QueueCase {
    Completed,
    Cutoff,
    Capped,
    Disconnected,
    DisconnectedCutoff,
}

impl QueueCase {
    fn interrupted(self) -> bool {
        matches!(self, Self::Disconnected | Self::DisconnectedCutoff)
    }

    fn cutoff(self) -> bool {
        matches!(self, Self::Cutoff | Self::DisconnectedCutoff)
    }
}

// A reported predecessor changes the failure policy only. Exercise the old
// queue oracle for both unreported fallbacks, not a relaxed success-or-stop.
fn supersede(
    server: &TcpListener,
    keys: Option<&mut fs::File>,
    predecessor: Value,
) -> Result<(WebSocket<TcpStream>, Value)> {
    let (mut ws, request) = open(server)?;
    notes(&mut ws, keys)?;
    send(&mut ws, json!({"type":"response.steer.accepted"}))?;
    send(&mut ws, json!({"type":"response.steer.failed"}))?;
    send(&mut ws, json!({"type":"response.steer.accepted"}))?;
    send(
        &mut ws,
        json!({"type":"response.completed","response":predecessor}),
    )?;
    send(
        &mut ws,
        json!({"type":"response.created","response":{"id":"middle"}}),
    )?;
    Ok((ws, request))
}

fn abandon(server: &TcpListener, keys: Option<&mut fs::File>, predecessor: Value) -> Result<Value> {
    let (mut ws, request) = supersede(server, keys, predecessor)?;
    // The fragment depends on the uncommitted steer. Neither answer can
    // enter history, even if the first answer's usage must be settled.
    send(
        &mut ws,
        json!({"type":"response.output_text.delta","delta":"abandoned fragment"}),
    )?;
    // Fence the client's serial decoder before close; this is not a steer ack.
    ws.send(Message::Ping(vec![121].into()))?;
    ensure!(
        matches!(ws.read()?,Message::Pong(bytes) if bytes[..]==[121u8]),
        "missing fragment fence"
    );
    ws.close(None)?;
    Ok(request)
}

fn first_request(
    server: &TcpListener,
    keys: Option<&mut fs::File>,
    case: QueueCase,
) -> Result<Value> {
    if case.interrupted() {
        let bare = response(&json!("bare-predecessor"))?;
        ensure!(bare.get("usage").is_none(), "reported fallback predecessor");
        return abandon(server, keys, bare);
    }
    let (mut ws, request) = supersede(server, keys, response(&json!("predecessor"))?)?;
    if case.cutoff() {
        let data = response(&json!("cutoff"))?;
        send(
            &mut ws,
            json!({"type":"response.incomplete","response":data}),
        )?;
    } else {
        complete(&mut ws, "middle reply")?;
    }
    Ok(request)
}

// A failed exchange falls back on the same port, without a new outer
// turn. Preserve both physical requests for the differential comparison.
fn fallback(
    server: &TcpListener,
    requests: &mut Vec<Value>,
    case: QueueCase,
) -> Result<tiny_http::Server> {
    let listener = server.try_clone()?;
    listener.set_nonblocking(false)?;
    let http = tiny_http::Server::from_listener(listener, None)
        .map_err(|_| anyhow::anyhow!("no fallback server"))?;
    for first in [true, false] {
        let mut req = http
            .recv_timeout(WAIT)?
            .context("missing fallback request")?;
        ensure!(
            req.method() == &tiny_http::Method::Post && req.url() == "/responses",
            "unexpected fallback transport"
        );
        let body: Value = serde_json::from_reader(req.as_reader())?;
        ensure!(body["stream"] == true, "expected streaming fallback");
        if first {
            let mut create = body.clone();
            let fields = create.as_object_mut().context("fallback body")?;
            fields.remove("stream");
            fields.remove("background");
            create["type"] = json!("response.create");
            ensure!(
                create == requests[0],
                "HTTP retry changed the original view"
            );
        }
        requests.push(body);
        let mut data = response(&json!(if first && case.cutoff() {
            "cutoff"
        } else {
            "answer"
        }))?;
        if first && !case.cutoff() {
            data["output"][0]["content"][0]["text"] = json!("middle reply");
        }
        let kind = if first && case.cutoff() {
            "response.incomplete"
        } else {
            "response.completed"
        };
        let event = json!({"type":kind,"response":data});
        req.respond(
            tiny_http::Response::from_string(format!("data: {event}\n\n")).with_header(
                tiny_http::Header::from_bytes("Content-Type", "text/event-stream")
                    .map_err(|_| anyhow::anyhow!("header"))?,
            ),
        )?;
    }
    Ok(http)
}

// Observe connections until the task finishes rather than assuming another turn.
fn serve_queue(server: &TcpListener, dir: &Path, requests: &mut Vec<Value>) -> Result<()> {
    let start = Instant::now();
    loop {
        if journal(dir).is_ok_and(|events| events.iter().any(|e| e["type"] == "result")) {
            return Ok(());
        }
        ensure!(start.elapsed() < WAIT, "missing queue result");
        match server.accept() {
            Ok((stream, _)) => {
                ensure!(requests.len() == 1, "unexpected queue retry");
                let (mut ws, request) = upgrade(stream)?;
                requests.push(request);
                complete(&mut ws, "answer")?;
            }
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                std::thread::sleep(Duration::from_millis(5));
            }
            Err(e) => return Err(e.into()),
        }
    }
}

fn check_history(
    history: &mut Value,
    requests: &mut [Value],
    expected: &[(&str, &str)],
    capped: bool,
    graph: bool,
) -> Result<()> {
    let items = history["items"]
        .as_array_mut()
        .context("queue transcript")?;
    // Plain mode can already have opened the next editor task after logging the result.
    if capped && !graph {
        let extra = items.pop().context("missing editor input")?;
        ensure!(
            extra["role"] == "user" && extra["content"][0]["text"] == NOTES[1],
            "unexpected editor input"
        );
    }
    ensure!(items.len() == expected.len(), "queue transcript length");
    for (item, &(role, text)) in items.iter_mut().zip(expected) {
        ensure!(
            item["role"] == role
                && item["content"][0]["text"] == text
                && item["content"]
                    .as_array()
                    .is_some_and(|parts| parts.len() == 1),
            "queue transcript role or content"
        );
        // Local message IDs are not part of the next response.create input.
        item.as_object_mut().context("queue item")?.remove("id");
    }
    ensure!(
        requests.len() == if capped { 1 } else { 2 },
        "queue connections"
    );
    let key = requests[0]["prompt_cache_key"].clone();
    ensure!(
        key.as_str().is_some_and(|id| !id.is_empty()),
        "queue cache key"
    );
    for (index, body) in requests.iter_mut().enumerate() {
        let end = if index == 0 { 1 } else { items.len() - 1 };
        ensure!(
            body["input"] == json!(&items[..end]),
            "wrong queue request history"
        );
        ensure!(body["prompt_cache_key"] == key, "rotated queue cache key");
        body["prompt_cache_key"] = json!("SESSION");
    }

    Ok(())
}

fn queue_capture(
    case: QueueCase,
    graph: bool,
    mut requests: Vec<Value>,
    mut history: Value,
    events: &[Value],
) -> Result<Capture> {
    let capped = matches!(case, QueueCase::Capped);
    let result = events
        .iter()
        .find(|e| e["type"] == "result")
        .context("no queue result")?;
    let answer = if capped { "middle reply" } else { "answer" };
    ensure!(
        result["status"] == (if graph { "replied" } else { "done" }) && result["summary"] == answer,
        "wrong queue result"
    );
    let mut expected = vec![("user", "begin")];
    if !case.interrupted() {
        expected.extend([
            ("assistant", "first reply"),
            ("user", NOTES[0]),
            ("user", NOTES[2]),
        ]);
    }
    if case.cutoff() {
        expected.push(("assistant", "partial"));
        expected.push((
            "developer",
            r#"[harness] the model response was cut off: {"reason": "max_output_tokens"}"#,
        ));
    } else {
        expected.push(("assistant", "middle reply"));
    }
    if !capped {
        if case.interrupted() {
            expected.extend(NOTES.map(|note| ("user", note)));
        } else {
            expected.push(("user", NOTES[1]));
        }
        expected.push(("assistant", answer));
    }
    let start = usize::from(case.interrupted());
    check_history(
        &mut history,
        &mut requests[start..],
        &expected,
        capped,
        graph,
    )?;
    if case.interrupted() {
        requests[0]["prompt_cache_key"] = json!("SESSION");
    }

    let mut receipts = std::collections::HashSet::new();
    let mut messages = Vec::new();
    let mut observed = Vec::new();
    let (mut steered, mut queued, mut calls) = (0, 0, 0);
    for e in events {
        match e["type"].as_str() {
            Some(role @ ("user" | "assistant")) => {
                let text = e["text"].as_str().context("queue event text")?;
                messages.push((role, text));
                let delivery = if e["steered"] == true {
                    ensure!(
                        role == "user" && e["queued"] == true && text == NOTES[0],
                        "unexpected steer"
                    );
                    steered += 1;
                    "steered"
                } else if e["queued"] == true {
                    ensure!(
                        role == "user" && NOTES.contains(&text),
                        "unexpected queued input"
                    );
                    queued += 1;
                    "queued"
                } else {
                    ensure!(role != "user" || text == "begin", "unmarked queue delivery");
                    role
                };
                observed.push(json!([delivery, text]));
            }
            Some("model_call") => {
                calls += 1;
                observed.push(json!(["model_call", e["steered"] == true]));
            }
            Some("usage") => {
                let id = e["billing_id"].as_str().context("missing queue receipt")?;
                ensure!(
                    !id.is_empty() && receipts.insert(id),
                    "duplicate queue receipt"
                );
                observed.push(json!([
                    "usage",
                    e["input_tokens"],
                    e["cache_measured"],
                    e["cached_tokens"],
                    e["cache_write_tokens"],
                    e["output_tokens"],
                    e["cost_known"],
                    e["cost_usd"]
                ]));
            }
            Some("refusal" | "tool_start") => bail!("unexpected queue effect"),
            _ => {}
        }
    }
    expected.retain(|(role, _)| *role != "developer");
    ensure!(messages == expected, "queue journal role or content");
    ensure!(
        calls == receipts.len()
            && calls == requests.len() - start + usize::from(!case.interrupted())
            && result["usage"]["model_calls"] == calls,
        "queue receipt accounting"
    );
    let sockets = requests
        .iter()
        .filter(|r| r["type"] == "response.create")
        .count();
    let mut row = vec![sockets as u64];
    if case.interrupted() {
        row.push((requests.len() - sockets) as u64);
    }
    row.extend([receipts.len() as u64, steered, queued]);
    Ok(Capture {
        row,
        history: json!([requests, history]),
        events: observed,
    })
}

fn queue_run(bin: &Path, mode: Mode<'_>, case: QueueCase) -> Result<(Capture, Vec<u64>)> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let graph = matches!(mode, Mode::Graph(_));
    let server = TcpListener::bind("127.0.0.1:0")?;
    server.set_nonblocking(true)?;
    let (mut cmd, mut keys) = command(bin, root, mode, server.local_addr()?.port(), false)?;
    let capped = matches!(case, QueueCase::Capped);
    cmd.arg(if graph {
        "--loopback-turns"
    } else {
        "--max-turns"
    })
    .arg(if capped { "1" } else { "2" });
    let log = root.join("stdout");
    let mut process = cmd.stdout(fs::File::create(&log)?).spawn()?;
    let captured = (|| -> Result<_> {
        if let Some(k) = keys.as_mut() {
            writeln!(k, "begin")?;
        }
        let mut requests = vec![first_request(&server, keys.as_mut(), case)?];
        let dir = session_dir(root, graph)?;
        if capped && !graph {
            // Observe the next task separately: B must be reoffered, not lost.
            let mut events = wait_result(&dir, false)?;
            let end = events
                .iter()
                .position(|e| e["type"] == "result")
                .context("first result")?;
            events.truncate(end + 1);
            let (_socket, next) = open(&server)?;
            ensure!(
                messages(&next["input"])? == [1, 2, 3, 3, 5, 4],
                "editor dropped or reordered deferred input"
            );
            process.kill()?;
            process.wait()?;
            return Ok((dir, requests, events));
        }
        let http = if case.interrupted() {
            Some(with_deadline(&mut process, || {
                fallback(&server, &mut requests, case)
            })?)
        } else {
            serve_queue(&server, &dir, &mut requests)?;
            None
        };
        if let Some(k) = keys.as_mut() {
            writeln!(k, "/quit")?;
        }
        ensure!(
            process
                .wait_timeout(WAIT)?
                .context("queue timeout")?
                .success(),
            "queue exit"
        );
        if let Some(http) = http {
            ensure!(http.try_recv()?.is_none(), "extra HTTP request");
        } else {
            ensure!(
                server
                    .accept()
                    .is_err_and(|e| e.kind() == std::io::ErrorKind::WouldBlock),
                "extra queue connection"
            );
        }
        let events = journal(&dir)?;
        ensure!(
            events.iter().filter(|e| e["type"] == "result").count() == 1,
            "extra task result"
        );
        Ok((dir, requests, events))
    })();
    if captured.is_err() {
        let _ = process.kill();
        let _ = process.wait();
    }
    let (dir, requests, events) = captured?;
    // Full and loopback have current trace ordinals. Keep the historical
    // default comparison on the common journal fields in queue_capture.
    if case.interrupted() && !matches!(mode, Mode::Default) {
        let mut charges = events.iter().filter(|e| e["type"] == "usage");
        for turn in [1, 2] {
            reported_debit(
                charges.next().context("missing HTTP debit")?,
                turn + 1,
                turn,
                [40, 8, 0, 2],
                None,
            )?;
        }
        ensure!(charges.next().is_none(), "abandoned bare socket charged");
    }
    let history = serde_json::from_slice(&fs::read(dir.join("transcript.json"))?)?;
    let mut counts = vec![];
    if graph {
        let output: Value = serde_json::from_slice(&fs::read(log)?)?;
        let report = &output["graph"];
        let outer = requests.len() - usize::from(case.interrupted());
        let result = events.last().context("queue result")?;
        ensure!(
            report["exit"] == "success"
                && report["calls"] == outer
                && report["output"]["answer"] == result["summary"]
                && output["summary"] == result["summary"],
            "queue graph result"
        );
        let visits = report["visits"].as_array().context("queue graph visits")?;
        let count = |site: &str, outcome: &str| {
            visits
                .iter()
                .filter(|v| v["agent"] == "Coder" && v["site"] == site && v["outcome"] == outcome)
                .count() as u64
        };
        ensure!(
            count("ask", "returned") == outer as u64 && count("queue", "done") == 1,
            "unexpected queue graph path"
        );
        counts.extend([count("queue", "delivered"), count("drain", "ready")]);
        for line in output["pending_notes"]
            .as_array()
            .context("pending steering notes")?
        {
            counts.push(match line.as_str() {
                Some("fixture note A") => 3,
                Some("fixture note B") => 4,
                _ => bail!("unknown pending note"),
            });
        }
        if case.interrupted() {
            ensure!(
                output["pending_notes"] == json!([]),
                "notes remain after fallback"
            );
            let input = requests.last().context("no second HTTP request")?["input"]
                .as_array()
                .context("fallback input")?;
            counts.extend(messages(&json!(
                &input[input.len().saturating_sub(NOTES.len())..]
            ))?);
        }
    }
    Ok((
        queue_capture(case, graph, requests, history, &events)?,
        counts,
    ))
}

/// Compare deferred steering delivery across native controls and the loopback graph.
///
/// # Errors
/// Returns an error on fixture failure or inconsistent wire, journal, or transcript evidence.
fn compare_queue(
    bin: &Path,
    program: &Path,
    master: Option<&Path>,
    cases: &[QueueCase],
) -> Result<Vec<Vec<u64>>> {
    let mut rows = vec![];
    for &case in cases {
        let (full, _) =
            queue_run(bin, Mode::Full, case).with_context(|| format!("native queue {case:?}"))?;
        for path in [Some(bin), master].into_iter().flatten() {
            let (native, _) = queue_run(path, Mode::Default, case)
                .with_context(|| format!("default queue {case:?}"))?;
            ensure!(native == full, "native queue mismatch: {case:?}");
        }
        let (graph, visits) = queue_run(bin, Mode::Graph(program), case)
            .with_context(|| format!("graph queue {case:?}"))?;
        ensure!(graph == full, "graph queue mismatch: {case:?}");
        let mut row = graph.row;
        row.extend(visits);
        rows.push(row);
    }
    eprintln!(
        "Full: {} WebSocket queue cases matched: {cases:?}",
        cases.len()
    );
    Ok(rows)
}

pub(super) fn queue(bin: &Path, program: &Path, master: Option<&Path>) -> Result<Vec<Vec<u64>>> {
    compare_queue(
        bin,
        program,
        master,
        &[QueueCase::Completed, QueueCase::Cutoff, QueueCase::Capped],
    )
}

// A failed SendAttempt has no returned graph call, but the physical
// exchange still owns one reported receipt. No synthetic retry is allowed.
fn paid_graph(output: &Value, result: &Value) -> Result<[u64; 2]> {
    let report = &output["graph"];
    let visits = report["visits"]
        .as_array()
        .context("missing paid graph visits")?;
    let failures = visits.iter().filter(|v| v["outcome"] == "failed").count();
    let calls = report["calls"].as_u64().context("graph calls")?;
    ensure!(
        report["exit"] == "LoopbackFailure"
            && calls == 0
            && report.get("output").is_none()
            && failures == 1
            && visits.last().is_some_and(|v| v["agent"] == "Coder"
                && v["site"] == "ask"
                && v["outcome"] == "failed"),
        "wrong paid stop site"
    );
    ensure!(
        !visits.iter().any(|v| v["agent"] == "Coder"
            && matches!(
                v["site"].as_str(),
                Some("queue" | "prior" | "finish" | "final")
            )),
        "released failed continuation"
    );
    for k in ["type", "status", "summary", "usage"] {
        ensure!(output[k] == result[k], "graph result mismatch: {k}");
    }
    Ok([failures as u64, calls])
}

fn paid_trace(root: &Path, dir: &Path, graph: bool) -> Result<Vec<Value>> {
    let trace = if graph {
        root.join(".task.trace")
    } else {
        root.join("trace")
            .join(dir.file_name().context("session name")?)
    };
    fs::read_to_string(trace.join("requests.jsonl"))?
        .lines()
        .map(|s| Ok(serde_json::from_str(s)?))
        .collect()
}

const REPORTED_COUNTERS: [&str; 4] = [
    "input_tokens",
    "cached_tokens",
    "cache_write_tokens",
    "output_tokens",
];

fn event_order(events: &[Value], order: &str) -> bool {
    events
        .iter()
        .map(|e| e["type"].as_str().unwrap_or_default())
        .eq(order.split_ascii_whitespace())
}

fn reported_debit(
    e: &Value,
    request: u64,
    turn: u64,
    counts: [u64; 4],
    cents: Option<u64>,
) -> Result<u64> {
    ensure!(
        e["type"] == "usage"
            && e["request"] == request
            && e["turn"] == turn
            && e["request_model"] == "local"
            && e["model"] == "local"
            && e["purpose"].is_null()
            && e["ts"].is_number()
            && e["billing_id"].as_str().is_some_and(|s| !s.is_empty()),
        "wrong reported receipt identity"
    );
    ensure!(
        e["cache_measured"] == true
            && e["usage_complete"] == true
            && e["cost_known"] == cents.is_some(),
        "wrong reported evidence flags"
    );
    for (k, n) in REPORTED_COUNTERS.into_iter().zip(counts) {
        ensure!(e[k] == n, "wrong reported receipt: {k}");
    }
    if let Some(cents) = cents {
        let cost = e["cost_usd"].as_f64().context("missing charge")?;
        ensure!(
            cost == cents as f64 / 100. && e["provider_cost_usd"] == e["cost_usd"],
            "lost quoted charge"
        );
        Ok((cost * 1e6).round() as u64)
    } else {
        ensure!(
            e.get("cost_usd") == Some(&Value::Null) && e.get("provider_cost_usd").is_none(),
            "invented price"
        );
        Ok(0)
    }
}

fn paid_ledger(
    dir: &Path,
    result: &Value,
    last: &Value,
    quoted: bool,
    recovered: bool,
) -> Result<Value> {
    let m: Value = serde_json::from_slice(&fs::read(dir.join(".state/meta.json"))?)?;
    let u = &result["usage"];
    let calls = if recovered { 3 } else { 1 };
    let cents = (if recovered { 7 } else { 0 }) + if quoted { 2 } else { 0 };
    ensure!(
        u["turn"] == calls
            && u["model_calls"] == calls
            && u["economics"]["calls"] == calls
            && u["economics"]["summary_calls"] == 0
            && u["usage_complete"] == true
            && u["cost_known"] == quoted
            && u["cost_usd"] == f64::from(cents) / 100.
            && u["cost_limit_extra_usd"]
                .as_f64()
                .is_some_and(|v| v.abs() < 1e-10),
        "wrong cumulative paid usage"
    );
    let counts = if recovered {
        [75, 18, 4, 12]
    } else {
        [40, 8, 0, 2]
    };
    for (k, n) in REPORTED_COUNTERS.into_iter().zip(counts) {
        ensure!(u[k] == n && m[k] == n, "wrong paid totals: {k}");
    }
    for k in [
        "turn",
        "model_calls",
        "economics",
        "usage_complete",
        "cost_usd",
        "cost_known",
        "cost_limit_extra_usd",
    ] {
        ensure!(m[k] == u[k], "wrong saved ledger: {k}");
    }
    ensure!(
        m["billing_receipt"].is_null()
            && m["last_billing_id"] == last["billing_id"]
            && !dir.join(".state/pending.json").try_exists()?,
        "stale paid receipt"
    );
    Ok(m)
}

// Plain input immediately starts another task with the first restored A.
// Hold it until B and the duplicate A are seen in order on this new socket.
fn reoffer(
    server: &TcpListener,
    original: &Value,
) -> Result<(WebSocket<TcpStream>, Value, Vec<Value>)> {
    let (mut ws, next) = open(server)?;
    ensure!(
        messages(&next["input"])? == [1, 3]
            && next["input"][0] == original["input"][0]
            && next["input"][1]
                == json!({"type":"message","role":"user","content":[{"type":"input_text","text":NOTES[0]}]})
            && next["prompt_cache_key"] == original["prompt_cache_key"],
        "unexpected retry instead of editor task"
    );
    let mut restored = vec![next["input"][1]["content"][0]["text"].clone()];
    for text in &NOTES[1..] {
        let steer = packet(&mut ws)?;
        ensure!(
            steer == json!({"type":"response.steer","previous_response_id":"initial","input":text}),
            "wrong restored steer"
        );
        restored.push(steer["input"].clone());
    }
    Ok((ws, next, restored))
}

// Successful steering on the second socket must not repost A from the first.
fn recover_paid(ws: &mut WebSocket<TcpStream>) -> Result<()> {
    for _ in 0..2 {
        send(ws, json!({"type":"response.steer.accepted"}))?;
    }
    for (text, input, read, write, output, quote) in [
        ("middle reply", 13, 0, 3, 4, 0.03),
        ("answer", 22, 10, 1, 6, 0.04),
    ] {
        if text == "answer" {
            send(
                ws,
                json!({"type":"response.created","response":{"id":"recovered"}}),
            )?;
        }
        let mut data = response(&json!("answer"))?;
        data["output"][0]["content"][0]["text"] = json!(text);
        data["usage"] = json!({"input_tokens":input,"input_tokens_details":{"cached_tokens":read,"cache_write_tokens":write},"output_tokens":output,"cost_usd":quote});
        send(ws, json!({"type":"response.completed","response":data}))?;
    }
    Ok(())
}

fn paid_recovery(
    root: &Path,
    dir: &Path,
    start: &[Value],
    quoted: bool,
    prior: &[Value],
) -> Result<Value> {
    let events = journal(dir)?;
    let tail = events
        .strip_prefix(start)
        .context("paid journal prefix changed")?;
    ensure!(
        event_order(
            tail,
            "user model_call assistant usage user user model_call assistant usage result"
        ),
        "bad recovery order"
    );
    ensure!(
        tail[0]["text"] == NOTES[0]
            && tail[0]["queued"] == false
            && tail[0]["steered"] == false
            && tail[1]["turn"] == 2
            && tail[1]["steered"] != true
            && tail[2]["text"] == "middle reply"
            && tail[6]["steered"] == true
            && tail[7]["text"] == "answer"
            && tail[9]["status"] == "done"
            && tail[9]["summary"] == "answer",
        "bad editor recovery"
    );
    for (e, text) in tail[4..6].iter().zip(&NOTES[1..]) {
        ensure!(
            e["text"] == *text && e["queued"] == true && e["steered"] == true,
            "wrong recovered batch"
        );
    }
    reported_debit(&tail[3], 2, 2, [13, 0, 3, 4], Some(3))?;
    reported_debit(&tail[8], 2, 3, [22, 10, 1, 6], Some(4))?;
    let mut stamps = std::collections::HashSet::new();
    for e in events.iter().filter(|e| e["type"] == "usage") {
        ensure!(
            stamps.insert(e["billing_id"].as_str().context("no stamp")?),
            "reposted receipt"
        );
    }
    paid_ledger(dir, &tail[9], &tail[8], quoted, true)?;
    let history: Value = serde_json::from_slice(&fs::read(dir.join("transcript.json"))?)?;
    let mut items = history["items"]
        .as_array()
        .context("recovery items")?
        .clone();
    let answer = items.pop().context("missing recovery answer")?;
    ensure!(
        answer["role"] == "assistant"
            && answer["content"]
                .as_array()
                .is_some_and(|parts| parts.len() == 1)
            && items.iter().all(|i| i["content"]
                .as_array()
                .is_some_and(|parts| parts.len() == 1))
            && answer["content"][0]["text"] == "answer"
            && messages(&json!(items))? == [1, 3, 5, 4, 3],
        "wrong recovered history"
    );
    let prompts: Vec<Value> = serde_json::from_slice(&fs::read(dir.join("messages.json"))?)?;
    ensure!(
        prompts.len() == 2
            && prompts[0]["text"] == "begin"
            && prompts[1]["items"] == 1
            && prompts[1]["text"] == NOTES[0],
        "restored new task boundary"
    );
    let trace = paid_trace(root, dir, false)?;
    ensure!(
        trace.len() == 4
            && trace.starts_with(prior)
            && trace[2]["kind"] == "request"
            && trace[2]["n"] == 2
            && trace[2]["turn"] == 2
            && trace[2]["keep"] == 1
            && trace[2]["items"] == 2
            && trace[3]["kind"] == "response"
            && trace[3]["n"] == 2
            && trace[3]["ok"] == true
            && trace[3]["usage"]["cost_usd"] == tail[8]["cost_usd"],
        "unexpected recovery trace"
    );
    Ok(history)
}

// Observe the journal after graph exit or while the native recovery request is
// held. Only plain mode adds an editor head and a request start after result.
fn paid_stop(
    dir: &Path,
    graph: bool,
    quoted: bool,
    mut first: Value,
    events: &[Value],
    trace: &[Value],
) -> Result<Capture> {
    let kinds = if graph {
        "session user model_call usage result"
    } else {
        "session user model_call usage result user model_call"
    };
    ensure!(event_order(events, kinds), "wrong paid stop event sequence");
    let stop = &events[..5];
    let result = &stop[4];
    let debit = &stop[3];
    let diagnostic = if graph {
        "Loopback text task failed"
    } else {
        "Model stream stopped with reported usage"
    };
    ensure!(
        result["status"] == "error" && result["summary"] == diagnostic,
        "wrong reported failure"
    );
    ensure!(
        stop[1]["text"] == "begin"
            && stop[1]["queued"] != true
            && stop[1]["steered"] != true
            && stop[2]["turn"] == 1
            && stop[2]["steered"] != true,
        "bad paid task prefix"
    );
    let price = reported_debit(debit, 1, 1, [40, 8, 0, 2], quoted.then_some(2))?;
    let meta = paid_ledger(dir, result, debit, quoted, false)?;
    ensure!(
        first["prompt_cache_key"] == meta["session_id"]
            && first["input"][0]
                == json!({"type":"message","role":"user","content":[{"type":"input_text","text":"begin"}]})
            && first["prompt_cache_key"]
                .as_str()
                .is_some_and(|s| !s.is_empty())
            && messages(&first["input"])? == [1],
        "paid cache identity"
    );
    ensure!(
        trace.len() == 2 + usize::from(!graph)
            && trace[0]["kind"] == "request"
            && trace[0]["n"] == 1
            && trace[0]["turn"] == 1
            && trace[0]["items"] == 1
            && trace[1]["kind"] == "response"
            && trace[1]["n"] == 1
            && trace[1]["ok"] == false
            && trace[1]["status"].is_null()
            && trace[1].get("usage").is_none(),
        "wrong failed exchange trace"
    );
    let mut history: Value = serde_json::from_slice(&fs::read(dir.join("transcript.json"))?)?;
    let items = history["items"]
        .as_array_mut()
        .context("missing paid history")?;
    if graph {
        ensure!(
            meta["status"] == "error" && meta["finish_summary"] == diagnostic,
            "wrong graph metadata"
        );
    } else {
        let head = items.pop().context("missing editor head")?;
        ensure!(
            head == json!({"type":"message","role":"user","content":[{"type":"input_text","text":NOTES[0]}]})
                && events[5]["text"] == NOTES[0]
                && events[6]["turn"] == 2
                && trace[2]["n"] == 2,
            "wrong reoffer boundary"
        );
    }
    ensure!(
        json!(items) == first["input"],
        "persisted abandoned text or notes"
    );
    let sockets = u64::from(first["type"] == "response.create");
    let attempts = trace[..2].iter().filter(|v| v["kind"] == "request").count() as u64;
    let receipts = stop.iter().filter(|e| e["type"] == "usage").count() as u64;
    let users = |steered: bool| {
        stop.iter()
            .filter(|e| e["type"] == "user" && e["queued"] == true && e["steered"] == steered)
            .count() as u64
    };
    // Every connection is checked above or rejected at the listener. Only
    // the failed trace pair belongs to this task, not a native reoffer.
    let mut row = vec![
        sockets,
        attempts.checked_sub(sockets).context("untraced socket")?,
        receipts,
        users(true),
        users(false),
        items.len() as u64,
    ];
    for k in ["request", "turn"].into_iter().chain(REPORTED_COUNTERS) {
        row.push(debit[k].as_u64().context("paid counts")?);
    }
    for k in ["cache_measured", "usage_complete", "cost_known"] {
        row.push(debit[k].as_bool().context("paid flags")?.into());
    }
    row.push(price);
    first["prompt_cache_key"] = json!("SESSION");
    Ok(Capture {
        row,
        history: json!([first, history]),
        events: vec![json!([
            stop[1]["text"],
            stop[2]["turn"],
            debit["request_model"],
            debit["cost_usd"],
            result["status"]
        ])],
    })
}

fn paid_exit(server: &TcpListener, process: &mut Child, code: i32) -> Result<()> {
    let start = Instant::now();
    loop {
        let status = process.try_wait()?;
        ensure!(
            server
                .accept()
                .is_err_and(|e| e.kind() == std::io::ErrorKind::WouldBlock),
            "unexpected paid replay"
        );
        if let Some(status) = status {
            ensure!(status.code() == Some(code), "paid process exit");
            return Ok(());
        }
        ensure!(start.elapsed() < WAIT, "paid process timeout");
        std::thread::sleep(Duration::from_millis(5));
    }
}

// The second tuple slot belongs only to the graph. The third retains
// the successful native recovery request and history for default vs Full.
fn paid_run(
    bin: &Path,
    mode: Mode<'_>,
    quoted: bool,
) -> Result<(Capture, Option<[u64; 2]>, Value)> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let graph = matches!(mode, Mode::Graph(_));
    let server = TcpListener::bind("127.0.0.1:0")?;
    server.set_nonblocking(true)?;
    let (mut cmd, mut keys) = command(bin, root, mode, server.local_addr()?.port(), false)?;
    cmd.arg(if graph {
        "--loopback-turns"
    } else {
        "--max-turns"
    })
    .arg("2");
    let log = root.join("stdout");
    let mut process = cmd.stdout(fs::File::create(&log)?).spawn()?;
    let captured = (|| -> Result<_> {
        if let Some(k) = keys.as_mut() {
            writeln!(k, "begin")?;
        }
        let mut data = response(&json!("predecessor"))?;
        ensure!(
            data["usage"]["input_tokens"] == 40 && data["usage"].get("cost_usd").is_none(),
            "missing predecessor counters"
        );
        if quoted {
            data["usage"]["cost_usd"] = json!(0.02);
        }
        let first = abandon(&server, keys.as_mut(), data)?;
        let dir = session_dir(root, graph)?;
        // The graph has no editor. Plain mode automatically reoffers the
        // restored head. An HTTP POST or another create for `begin` fails.
        let recovery = if graph {
            paid_exit(&server, &mut process, 1)?;
            None
        } else {
            Some(reoffer(&server, &first)?)
        };
        let events = journal(&dir)?;
        let trace = paid_trace(root, &dir, graph)?;
        let mut common = paid_stop(&dir, graph, quoted, first, &events, &trace)?;
        let (restored, visits, extra) = if let Some((mut ws, mut next, notes)) = recovery {
            recover_paid(&mut ws)?;
            wait_result(&dir, true)?;
            writeln!(keys.as_mut().context("missing editor")?, "/quit")?;
            paid_exit(&server, &mut process, 0)?;
            next["prompt_cache_key"] = json!("SESSION");
            let saved = paid_recovery(root, &dir, &events[..5], quoted, &trace)?;
            (notes, None, json!([next, saved]))
        } else {
            let output: Value = serde_json::from_slice(&fs::read(&log)?)?;
            let notes = output["pending_notes"]
                .as_array()
                .context("missing graph notes")?
                .clone();
            (notes, Some(paid_graph(&output, &events[4])?), Value::Null)
        };
        ensure!(
            json!(restored) == json!(NOTES),
            "paid input lost or reordered"
        );
        common.row.extend(
            restored
                .iter()
                .map(|v| if v.as_str() == Some(NOTES[0]) { 3 } else { 4 }),
        );
        Ok((common, visits, extra))
    })();
    if captured.is_err() {
        let _ = process.kill();
        let _ = process.wait();
    }
    captured
}

pub(super) fn disconnect(
    bin: &Path,
    program: &Path,
    master: Option<&Path>,
) -> Result<Vec<Vec<u64>>> {
    let mut rows = compare_queue(
        bin,
        program,
        master,
        &[QueueCase::Disconnected, QueueCase::DisconnectedCutoff],
    )?;
    // Frozen master predates the no-replay policy. Keep it on both unchanged
    // fallback schedules above, not as an oracle for this new stop.
    for quoted in [false, true] {
        let (full, _, recovery) = paid_run(bin, Mode::Full, quoted).context("paid native Full")?;
        let (native, _, again) = paid_run(bin, Mode::Default, quoted).context("paid default")?;
        ensure!(
            native == full && again == recovery,
            "native paid recovery mismatch"
        );
        let (graph, visits, _) =
            paid_run(bin, Mode::Graph(program), quoted).context("paid graph")?;
        ensure!(graph == full, "paid stop or restored notes mismatch");
        let mut row = graph.row;
        row.splice(5..5, visits.context("paid stop visits")?);
        ensure!(row.len() == 21, "wrong paid observation width");
        rows.push(row);
    }
    eprintln!("Full: 2 reported predecessor stops and restored note orders matched");
    Ok(rows)
}
