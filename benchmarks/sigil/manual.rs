//! D15: the original automatic submission is ambiguous. Only a trusted
//! manual entry can retry the same prompt; admission still applies.

// Rust guideline compliant 2026-08-12

use super::{Mode, child, response};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    fs,
    io::Write,
    path::Path,
    process::Stdio,
    time::{Duration, Instant},
};
use tiny_http::{Header, Response, Server};

#[derive(PartialEq)]
struct Capture {
    bodies: Vec<Value>,
    history: Value,
    events: Vec<Value>,
    archives: Vec<Value>,
    row: Vec<u64>,
}

fn run(bin: &Path, mode: Mode<'_>, cap: bool) -> Result<Capture> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let server = Server::http("127.0.0.1:0").map_err(|_| anyhow::anyhow!("fixture unavailable"))?;
    let port = server
        .server_addr()
        .to_ip()
        .context("loopback port")?
        .port();
    let mut task = root.join("task");
    let mut cfg = json!({"context_window":20000,"compaction":{"enabled":true,"threshold_tokens":1000,"keep_recent_tokens":1,"reserve_tokens":0}});
    let mut bodies = Vec::new();
    let mut key = None;
    let mut summaries = 0;
    let mut before = None;
    let mut pending = Value::Null;
    let graph = matches!(mode, Mode::Graph(_));
    for step in 0..3 {
        let mut cmd = child(bin, root);
        let manual = step == 2;
        let message = if step == 0 { "begin" } else { "test" };
        let log = root.join("stdout");
        if let Mode::Graph(program) = mode {
            if manual && cap {
                cfg["max_cost_usd"] = json!(1);
            }
            fs::write(root.join("policy"), cfg.to_string())?;
            cmd.arg("--program").arg(program).args([
                "--loopback-port",
                &port.to_string(),
                "--loopback-policy",
                "policy",
                "--loopback-task",
                "task",
                "--entry",
            ]);
            if manual {
                cmd.args(["CompactContext", "--loopback-compact"]);
            } else {
                cmd.args(["Coder", "-p", message]);
            }
        } else {
            let mut config = cfg.clone();
            config.as_object_mut().context("settings")?.extend(serde_json::from_value::<serde_json::Map<String,Value>>(json!({"provider":"openai-responses","api_base":format!("http://127.0.0.1:{port}"),"model":"local","auth":"none","mid_turn_steering":false,"stream":false,"session_titles":"off","reasoning_summary":null,"request_max_retries":0,"stream_max_retries":0,"unbounded_connection_retries":false}))?);
            fs::write(root.join("config.json"), config.to_string())?;
            cmd.env("CODER_HOME", root)
                .arg("--plain")
                .stdin(Stdio::piped());
            if matches!(mode, Mode::Full) {
                cmd.args(["--context-policy", "full"]);
            }
            if step > 0 {
                cmd.arg("-c");
            }
            if manual && cap {
                cmd.args(["--max-cost-usd", "1"]);
            }
        }
        let mut process = cmd.stdout(fs::File::create(&log)?).spawn()?;
        let start = Instant::now();
        let captured = (|| -> Result<()> {
            if !graph {
                writeln!(
                    process.stdin.take().context("native stdin")?,
                    "{}\n/quit",
                    if manual { "/compact" } else { message }
                )?;
            }
            loop {
                if let Some(status) = process.try_wait()? {
                    ensure!(
                        status.code() == Some(i32::from(manual && graph && cap)),
                        "unexpected manual exit at step {step}"
                    );
                    return Ok(());
                }
                ensure!(start.elapsed() < Duration::from_secs(15), "manual timeout");
                let Some(mut req) = server.recv_timeout(Duration::from_millis(5))? else {
                    continue;
                };
                ensure!(
                    req.url() == "/responses"
                        && !req.headers().iter().any(|h| h.field.equiv("Authorization")),
                    "unexpected route"
                );
                let mut body: Value = serde_json::from_reader(req.as_reader())?;
                ensure!(
                    body["tools"] == json!([]) && bodies.len() < 4,
                    "unexpected manual request"
                );
                let cache = body["prompt_cache_key"].as_str().context("cache key")?;
                ensure!(
                    key.get_or_insert_with(|| cache.to_string()) == cache,
                    "cache key rotated"
                );
                body["prompt_cache_key"] = json!("SESSION");
                let summary = body["instructions"]
                    .as_str()
                    .is_some_and(|s| s.starts_with("You are a context summarization assistant"));
                let mut data = response(&json!("answer"))?;
                let mut code = 200;
                if summary {
                    summaries += 1;
                    if !manual {
                        ensure!(step == 1 && summaries == 1, "automatic retry");
                        code = 504;
                        data = json!({"error":{"message":"gateway timeout"}});
                    } else {
                        ensure!(
                            !cap && summaries == 2 && bodies.get(1) == Some(&body),
                            "manual retry changed or unauthorized"
                        );
                        data["output"][0]["content"][0]["text"] = json!("checkpoint");
                    }
                } else if step == 0 {
                    data["output"][0]["content"][0]["text"] = json!("x".repeat(8200));
                } else {
                    ensure!(!manual, "manual batch sent main request");
                    data = response(&json!("refusal"))?;
                }
                bodies.push(body);
                req.respond(
                    Response::from_string(data.to_string())
                        .with_status_code(code)
                        .with_header(
                            Header::from_bytes("Content-Type", "application/json")
                                .map_err(|_| anyhow::anyhow!("header"))?,
                        ),
                )?;
            }
        })();
        if captured.is_err() {
            let _ = process.kill();
            let _ = process.wait();
        }
        captured?;
        if !graph && step == 0 {
            task = fs::read_dir(root.join("sessions"))?
                .next()
                .context("missing session")??
                .path();
        }
        if step == 1 {
            before = Some(serde_json::from_slice::<Value>(&fs::read(
                task.join("transcript.json"),
            )?)?);
            ensure!(
                summaries == 1 && bodies.len() == 3,
                "missing ambiguous automatic attempt"
            );
            let state: Value = serde_json::from_slice(&fs::read(task.join(".state/meta.json"))?)?;
            let prompt = bodies[1]["input"][0]["content"][0]["text"]
                .as_str()
                .context("summary prompt")?;
            let hash = Sha256::digest(prompt.as_bytes())
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect::<String>();
            pending = state["uncertain_summaries"].clone();
            ensure!(
                pending[hash].is_string(),
                "ambiguous prompt missing from ledger"
            );
        }
        if manual && graph {
            let output: Value = serde_json::from_slice(&fs::read(log)?)?;
            ensure!(
                output["status"] == if cap { "error" } else { "compacted" }
                    && output["graph"]["calls"] == 0
                    && output["graph"]["visits"].as_array().is_some_and(
                        |v| !v.is_empty() && v.iter().all(|e| e["agent"] == "CompactContext")
                    ),
                "not a manual child-only execution"
            );
        }
    }
    let mut events = vec![];
    let mut reported = 0;
    let mut lost = 0;
    let mut denied = false;
    let mut mains = 0;
    let mut ids = std::collections::HashSet::new();
    for line in fs::read_to_string(task.join("log/journal.jsonl"))?.lines() {
        let e: Value = serde_json::from_str(line)?;
        match e["type"].as_str() {
            Some("usage") => {
                ensure!(
                    ids.insert(
                        e["billing_id"]
                            .as_str()
                            .context("no billing ID")?
                            .to_owned()
                    ),
                    "duplicate usage"
                );
                if e["purpose"] == "compaction" {
                    if e["usage_complete"] == true {
                        reported += 1;
                    } else {
                        ensure!(
                            pending
                                .as_object()
                                .is_some_and(|m| m.values().any(|v| *v == e["billing_id"])),
                            "wrong unresolved billing identity"
                        );
                        lost += 1;
                    }
                } else {
                    mains += 1;
                }
                events.push(json!([
                    "usage",
                    e["purpose"],
                    e["input_tokens"],
                    e["cached_tokens"],
                    e["output_tokens"],
                    e["cost_known"]
                ]));
            }
            Some("compaction_start" | "compaction_failed" | "compaction" | "refusal") => {
                denied |= e["type"] == "compaction_failed"
                    && e["error"] == "Cannot enforce a cost limit without pricing and usage";
                events.push(json!([e["type"], e["reason"]]))
            }
            _ => {}
        }
    }
    let meta: Value = serde_json::from_slice(&fs::read(task.join(".state/meta.json"))?)?;
    ensure!(
        denied == cap
            && meta["uncertain_summaries"] == pending
            && meta["cost_known"] == false
            && meta["uncertain_summaries"]
                .as_object()
                .is_some_and(|o| o.len() == 1),
        "lost billing uncertainty"
    );
    let history: Value = serde_json::from_slice(&fs::read(task.join("transcript.json"))?)?;
    let mut archives = vec![];
    for path in fs::read_dir(task.join("log/outputs"))? {
        archives.push(serde_json::from_slice::<Value>(&fs::read(path?.path())?)?);
    }
    let before = before.context("no automatic history")?;
    ensure!(
        if cap {
            archives.is_empty() && history == before && summaries == 1
        } else {
            archives == [before] && history.to_string().contains("checkpoint") && summaries == 2
        },
        "wrong manual replacement"
    );
    let row = vec![summaries, reported, lost, mains, archives.len() as u64];
    Ok(Capture {
        bodies,
        history,
        events,
        archives,
        row,
    })
}

pub(super) fn compare(bin: &Path, program: &Path, master: Option<&Path>) -> Result<Vec<Vec<u64>>> {
    let mut rows = vec![];
    for cap in [false, true] {
        let full = run(bin, Mode::Full, cap).context("native manual")?;
        for (path, mode) in [(bin, Mode::Default), (bin, Mode::Graph(program))]
            .into_iter()
            .chain(master.map(|m| (m, Mode::Default)))
        {
            let candidate = run(path, mode, cap).context("manual comparison")?;
            for (i, (x, y)) in full.bodies.iter().zip(&candidate.bodies).enumerate() {
                for k in x
                    .as_object()
                    .context("fixture shape")?
                    .keys()
                    .chain(y.as_object().context("fixture shape")?.keys())
                {
                    ensure!(
                        x.get(k) == y.get(k),
                        "manual field {k} request {i} differs (graph={}, cap={cap}, sizes {} vs {})",
                        matches!(mode, Mode::Graph(_)),
                        x[k].to_string().len(),
                        y[k].to_string().len()
                    );
                }
            }
            ensure!(full.bodies == candidate.bodies, "manual request mismatch");
            ensure!(full == candidate, "manual receipt or archive mismatch");
        }
        rows.push(full.row);
    }
    eprintln!("Full: 2 manual retry and admission comparisons matched");
    Ok(rows)
}
