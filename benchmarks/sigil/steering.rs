//! One real WebSocket exchange ending in a completed refusal. The historical
//! and current controls receive keystrokes through a private plain-mode PTY.

// Rust guideline compliant 2026-08-12

use super::{Mode, child, response};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    fs,
    io::Write,
    net::{TcpListener, TcpStream},
    path::Path,
    time::{Duration, Instant},
};
use tokio_tungstenite::tungstenite::{Message, WebSocket, accept};
use wait_timeout::ChildExt;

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
fn exchange(
    server: &TcpListener,
    keys: Option<&mut fs::File>,
    split: bool,
    resume: bool,
) -> Result<Value> {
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
    stream.set_nonblocking(false)?;
    stream.set_read_timeout(Some(WAIT))?;
    stream.set_write_timeout(Some(WAIT))?;
    let mut ws = accept(stream).map_err(|_| anyhow::anyhow!("upgrade failed"))?;
    let request = packet(&mut ws)?;
    ensure!(
        request["type"] == "response.create" && request["tools"] == json!([]),
        "unexpected steering request"
    );
    send(
        &mut ws,
        json!({"type":"response.created","response":{"id":"initial"}}),
    )?;
    if resume {
        complete(&mut ws, "answer")?;
        return Ok(request);
    }
    if let Some(keys) = keys {
        for note in NOTES {
            writeln!(keys, "{note}")?;
        }
    }
    for note in NOTES {
        ensure!(
            packet(&mut ws)?
                == json!({"type":"response.steer","previous_response_id":"initial","input":note}),
            "out-of-order steer"
        );
    }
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
fn run(bin: &Path, mode: Mode<'_>, split: bool) -> Result<Capture> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let graph = matches!(mode, Mode::Graph(_));
    let server = TcpListener::bind("127.0.0.1:0")?;
    server.set_nonblocking(true)?;
    let port = server.local_addr()?.port();
    let task = root.join("task");
    let mut before = 0;
    let mut key = None;
    for resume in [false, true] {
        let mut cmd = child(bin, root);
        let message = if resume { "follow-up" } else { "begin" };
        let mut keys = None;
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
        } else {
            fs::write(root.join("config.json"),json!({"provider":"openai-responses","api_base":format!("http://127.0.0.1:{port}"),"model":"local","auth":"none","mid_turn_steering":true,"session_titles":"off","reasoning_summary":null,"request_max_retries":0,"stream_max_retries":0,"unbounded_connection_retries":false}).to_string())?;
            let pair = nix::pty::openpty(None, None)?;
            let master = fs::File::from(pair.master);
            nix::fcntl::fcntl(
                &master,
                nix::fcntl::FcntlArg::F_SETFD(nix::fcntl::FdFlag::FD_CLOEXEC),
            )?;
            cmd.env("CODER_HOME", root)
                .arg("--plain")
                .stdin(fs::File::from(pair.slave));
            keys = Some(master);
            if resume {
                cmd.arg("-c");
            }
            if matches!(mode, Mode::Full) {
                cmd.args(["--context-policy", "full"]);
            }
        }
        let log = root.join("stdout");
        let mut process = cmd.stdout(fs::File::create(&log)?).spawn()?;
        let captured = (|| -> Result<(Value, std::path::PathBuf)> {
            if let Some(k) = keys.as_mut() {
                writeln!(k, "{message}")?;
            }
            let body = if graph && resume {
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
                body
            } else {
                exchange(&server, keys.as_mut(), split, resume)?
            };
            let dir = if graph {
                task.clone()
            } else {
                fs::read_dir(root.join("sessions"))?
                    .next()
                    .context("no session")??
                    .path()
            };
            if let Some(k) = keys.as_mut() {
                let start = Instant::now();
                while !journal(&dir).is_ok_and(|events| {
                    events.iter().filter(|e| e["type"] == "result").count() > usize::from(resume)
                }) {
                    ensure!(start.elapsed() < WAIT, "missing steering result");
                    std::thread::sleep(Duration::from_millis(5));
                }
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
