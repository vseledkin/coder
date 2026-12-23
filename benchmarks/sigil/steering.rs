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

fn first_request(
    server: &TcpListener,
    keys: Option<&mut fs::File>,
    case: QueueCase,
) -> Result<Value> {
    let (mut ws, request) = open(server)?;
    notes(&mut ws, keys)?;
    send(&mut ws, json!({"type":"response.steer.accepted"}))?;
    send(&mut ws, json!({"type":"response.steer.failed"}))?;
    send(&mut ws, json!({"type":"response.steer.accepted"}))?;
    complete(&mut ws, "first reply")?;
    send(
        &mut ws,
        json!({"type":"response.created","response":{"id":"middle"}}),
    )?;
    if case.interrupted() {
        // This fragment depends on the uncommitted steer. Neither it nor
        // the first reply may appear in the HTTP retry or the journal.
        send(
            &mut ws,
            json!({"type":"response.output_text.delta","delta":"abandoned fragment"}),
        )?;
        ws.close(None)?;
    } else if case.cutoff() {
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

pub(super) fn disconnect(
    bin: &Path,
    program: &Path,
    master: Option<&Path>,
) -> Result<Vec<Vec<u64>>> {
    compare_queue(
        bin,
        program,
        master,
        &[QueueCase::Disconnected, QueueCase::DisconnectedCutoff],
    )
}
