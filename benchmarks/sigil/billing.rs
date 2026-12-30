//! Exercise summary billing recovery across two fresh CLI processes per interruption.

// Rust guideline compliant 2026-08-12

use super::{Mode, compact, compact::read};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    collections::HashSet,
    fs,
    io::Write,
    path::Path,
    process::{Child, ExitStatus},
    time::{Duration, Instant},
};
use tiny_http::{Header, Request, Response, Server};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Stage {
    Intent,
    Outbox,
    Appended,
}

#[derive(Default, PartialEq)]
struct Capture {
    summaries: u64,
    mains: u64,
    bodies: Vec<Value>,
    histories: Vec<Value>,
    receipts: Vec<Value>,
    ledgers: Vec<Value>,
    rows: Vec<Vec<u64>>,
}

// Reap even if a request or on-disk assertion fails while the CLI is blocked.
struct Process(Child);

impl Drop for Process {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

impl Process {
    fn request(&mut self, server: &Server) -> Result<Request> {
        let start = Instant::now();
        loop {
            ensure!(self.0.try_wait()?.is_none(), "CLI exited before submitting");
            ensure!(start.elapsed() < Duration::from_secs(20), "request timeout");
            if let Some(req) = server.recv_timeout(Duration::from_millis(10))? {
                return Ok(req);
            }
        }
    }

    fn finish(&mut self, server: &Server) -> Result<ExitStatus> {
        let start = Instant::now();
        loop {
            if let Some(status) = self.0.try_wait()? {
                ensure!(server.try_recv()?.is_none(), "extra queued request");
                return Ok(status);
            }
            ensure!(start.elapsed() < Duration::from_secs(20), "exit timeout");
            ensure!(
                server.recv_timeout(Duration::from_millis(10))?.is_none(),
                "unexpected retry or extra request"
            );
        }
    }
}

fn respond(req: Request, summary: bool) -> Result<()> {
    let (status, data) = compact::reply("auto", summary, false, 1);
    req.respond(
        Response::from_string(data.to_string())
            .with_status_code(status)
            .with_header(
                Header::from_bytes("Content-Type", "application/json")
                    .map_err(|_| anyhow::anyhow!("fixture header"))?,
            ),
    )?;
    Ok(())
}

fn usage(log: &str) -> Result<Vec<Value>> {
    let mut events = Vec::new();
    let mut starts = 0;
    for line in log.lines() {
        let event: Value = serde_json::from_str(line)?;
        match event["type"].as_str().context("journal event type")? {
            "compaction_start" => starts += 1,
            "compaction" => anyhow::bail!("unexpected compaction commit"),
            "usage" => events.push(event),
            _ => {}
        }
    }
    ensure!(starts == 1, "missing or repeated compaction attempt");
    Ok(events)
}

// Check raw event identity before projecting away run-specific stamps and timing.
fn receipt(event: &Value, turn: usize, complete: bool) -> Result<Value> {
    let summary = turn == 0;
    ensure!(
        event["type"] == "usage"
            && event["turn"] == turn
            && event["request_model"] == "local"
            && event["model"] == "local"
            && event["ts"].is_number()
            && event["billing_id"]
                .as_str()
                .is_some_and(|id| !id.is_empty())
            && if summary {
                event["purpose"] == "compaction"
            } else {
                event["purpose"].is_null()
            },
        "invalid usage identity at turn {turn}"
    );
    ensure!(
        event["usage_complete"] == complete
            && event["cache_measured"] == complete
            && event["cached_tokens"] == if complete && summary { 8 } else { 0 }
            && event["input_tokens"] == if complete { 40 } else { 0 }
            && event["cache_write_tokens"] == if complete { 5 } else { 0 }
            && event["output_tokens"] == if complete { 2 } else { 0 }
            && event["cost_known"] == complete
            && if complete {
                event["cost_usd"].is_number()
            } else {
                event.get("cost_usd") == Some(&Value::Null)
            },
        "wrong usage or cache evidence at turn {turn}"
    );
    Ok(json!([
        event["turn"],
        event["purpose"],
        event["usage_complete"],
        event["input_tokens"],
        event["cache_measured"],
        event["cached_tokens"],
        event["cache_write_tokens"],
        event["output_tokens"],
        event["cost_known"],
        event["cost_usd"]
    ]))
}

fn ledger(meta: &Value) -> Result<Value> {
    let mut fields = json!({});
    for key in [
        "turn",
        "model_calls",
        "economics",
        "usage_complete",
        "input_tokens",
        "cached_tokens",
        "cache_write_tokens",
        "output_tokens",
        "cost_known",
        "cost_usd",
    ] {
        fields[key] = meta
            .get(key)
            .with_context(|| format!("missing {key}"))?
            .clone();
    }
    Ok(fields)
}

fn interrupt(
    stage: Stage,
    process: &mut Process,
    server: &Server,
    req: Request,
    journal: &Path,
) -> Result<()> {
    if stage == Stage::Intent {
        process.0.kill()?;
        ensure!(
            process.finish(server)?.code().is_none(),
            "expected killed CLI"
        );
        drop(req);
    } else {
        let saved = journal.with_extension("saved");
        fs::rename(journal, &saved)?;
        fs::create_dir(journal)?;
        respond(req, true)?;
        ensure!(
            process.finish(server)?.code() == Some(1),
            "expected journal I/O failure"
        );
        fs::remove_dir(journal)?;
        fs::rename(&saved, journal)?;
    }
    Ok(())
}

fn outbox(
    stage: Stage,
    meta: &Value,
    intent: &Value,
    journal: &Path,
    prefix: &mut String,
) -> Result<Value> {
    let mut event = meta["billing_receipt"].clone();
    receipt(&event, 0, true)?;
    ensure!(
        event["billing_id"] == intent["id"]
            && event["ts"] == intent["ts"]
            && meta["last_billing_id"] == intent["id"]
            && meta["summary_submission"].is_null()
            && meta["model_calls"] == 1
            && meta["economics"]["summary_calls"] == 1,
        "outbox did not settle original submission"
    );
    // Session::log adds only this envelope to the pending usage event.
    event["kind"] = json!("model_call");
    event["time"] = json!(event["ts"].as_f64().context("receipt timestamp")? as i64);
    if stage == Stage::Appended {
        writeln!(
            fs::OpenOptions::new().append(true).open(journal)?,
            "{event}"
        )?;
        prefix.push_str(&format!("{event}\n"));
    }
    Ok(event)
}

impl Capture {
    fn observe(
        &mut self,
        meta: &Value,
        intent: &Value,
        pending: Option<&Value>,
        events: &[Value],
        intact: bool,
    ) -> Result<()> {
        let mains = self.mains;
        let summaries = self.summaries;
        let step = mains as usize;
        ensure!(events.len() == step + 1, "missing or duplicate receipt");
        let mut ids = HashSet::new();
        let known = pending.is_some();
        for (turn, event) in events.iter().enumerate() {
            self.receipts
                .push(receipt(event, turn, turn != 0 || known)?);
            ensure!(
                ids.insert(event["billing_id"].as_str().context("billing ID")?),
                "duplicate billing ID"
            );
        }
        let first = &events[0];
        let matching = events
            .iter()
            .filter(|e| e["billing_id"] == intent["id"])
            .count();
        ensure!(
            first["billing_id"] == intent["id"]
                && first["ts"] == intent["ts"]
                && pending.is_none_or(|event| event == first)
                && meta["last_billing_id"] == events[step]["billing_id"],
            "receipt identity changed across restart"
        );
        let unresolved = &meta["uncertain_summaries"];
        let hash = intent["prompt_hash"].as_str().context("prompt hash")?;
        let uncertain = unresolved[hash] == intent["id"];
        let submitting = !meta["summary_submission"].is_null();
        let queued = !meta["billing_receipt"].is_null();
        let calls = meta["model_calls"].as_u64().context("call count")?;
        let billed = meta["economics"]["summary_calls"]
            .as_u64()
            .context("summary count")?;
        let measured = mains + u64::from(known);
        ensure!(
            !submitting
                && !queued
                && uncertain != known
                && unresolved.as_object().map_or(0, |m| m.len()) == usize::from(!known)
                && meta["summary_receipt"].is_null(),
            "unresolved submission or receipt after {mains} mains"
        );
        ensure!(
            calls == mains + summaries
                && billed == summaries
                && meta["turn"] == mains
                && meta["economics"]["calls"] == calls
                && meta["economics"]["compacted"] == 0
                && meta["economics"]["read"] == meta["cached_tokens"]
                && meta["economics"]["input"] == meta["input_tokens"]
                && meta["input_tokens"] == 40 * measured
                && meta["output_tokens"] == 2 * measured
                && meta["cache_write_tokens"] == 5 * measured
                && meta["cached_tokens"] == 8 * u64::from(known)
                && meta["cost_known"] == known,
            "incorrect recovery ledger after {mains} mains"
        );
        self.rows.push(vec![
            summaries,
            mains,
            matching as u64,
            events.len() as u64,
            calls,
            billed,
            u64::from(uncertain),
            u64::from(submitting),
            u64::from(queued),
            u64::from(intact),
            u64::from(
                first["usage_complete"]
                    .as_bool()
                    .context("summary completeness")?,
            ),
        ]);
        Ok(())
    }
}

fn run(bin: &Path, mode: Mode<'_>, stage: Stage) -> Result<Capture> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let task = root.join("task");
    let mut items = compact::seed(&task, mode)?;
    let transcript = task.join("transcript.json");
    let state = task.join(".state/meta.json");
    let journal = task.join("log/journal.jsonl");
    let server =
        Server::http("127.0.0.1:0").map_err(|_| anyhow::anyhow!("loopback unavailable"))?;
    let port = server
        .server_addr()
        .to_ip()
        .context("loopback port")?
        .port();
    let mut capture = Capture::default();
    let mut cache = None;
    let mut intent = Value::Null;
    let mut original = Vec::new();
    let mut prefix = String::new();
    let mut pending = None;
    for (step, prompt) in ["test", "again", "last"].into_iter().enumerate() {
        let mut cmd = compact::restart(bin, mode, root, port, prompt, step == 0)?;
        let mut process = Process(cmd.stdout(fs::File::create(root.join("stdout"))?).spawn()?);
        let mut req = process.request(&server)?;
        ensure!(
            req.url() == "/responses"
                && !req.headers().iter().any(|h| h.field.equiv("Authorization")),
            "unexpected endpoint or auth"
        );
        let mut body: Value = serde_json::from_reader(req.as_reader())?;
        let key = body["prompt_cache_key"]
            .as_str()
            .context("cache identity")?;
        ensure!(
            !key.is_empty() && cache.get_or_insert_with(|| key.to_owned()) == key,
            "cache identity changed on restart"
        );
        body["prompt_cache_key"] = json!("SESSION");
        let summary = body["instructions"]
            .as_str()
            .context("instructions")?
            .starts_with("You are a context summarization assistant");
        ensure!(
            summary == (step == 0) && body["tools"] == json!([]),
            "wrong request at {prompt}"
        );
        items.push(
            json!({"type":"message","role":"user","content":[{"type":"input_text","text":prompt}]}),
        );
        ensure!(
            read(&transcript)?["items"] == json!(items),
            "wrong history before {prompt}"
        );
        let before = read(&state)?;
        if summary {
            capture.summaries += 1;
            original = items.clone();
            let text = body["input"][0]["content"][0]["text"]
                .as_str()
                .context("summary prompt")?;
            let hash = Sha256::digest(text.as_bytes())
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect::<String>();
            ensure!(
                text.contains("old request")
                    && text.contains(&"x".repeat(8200))
                    && body["max_output_tokens"].as_u64().is_some_and(|n| n >= 256),
                "wrong summary input"
            );
            intent = before["summary_submission"].clone();
            ensure!(
                intent["id"].as_str().is_some_and(|s| !s.is_empty())
                    && intent["prompt_hash"] == hash
                    && intent["ts"].is_number()
                    && intent["model"] == "local"
                    && before["billing_receipt"].is_null()
                    && before["last_billing_id"].is_null()
                    && before["uncertain_summaries"].is_null()
                    && before["model_calls"] == 0
                    && before["economics"]["summary_calls"] == 0,
                "missing or invalid write-ahead intent"
            );
            prefix = fs::read_to_string(&journal)?;
            ensure!(usage(&prefix)?.is_empty(), "charge before summary reply");
            interrupt(stage, &mut process, &server, req, &journal)?;
        } else {
            capture.mains += 1;
            // Local replay keeps assistant IDs; store=false requests omit them.
            let mut wire = items.clone();
            for item in &mut wire {
                if item["type"] == "message" {
                    item.as_object_mut().context("message")?.remove("id");
                }
            }
            ensure!(
                body["input"].as_array() == Some(&wire) && body["max_output_tokens"].is_null(),
                "main did not use original history"
            );
            let recovered = fs::read_to_string(&journal)?;
            let charges = usage(&recovered)?;
            ensure!(
                recovered.starts_with(&prefix)
                    && charges.len() == step
                    && charges[0]["billing_id"] == intent["id"]
                    && before["last_billing_id"] == charges[step - 1]["billing_id"]
                    && before["summary_submission"].is_null()
                    && before["billing_receipt"].is_null(),
                "main before recovery"
            );
            prefix = recovered;
            respond(req, false)?;
            ensure!(
                process.finish(&server)?.success(),
                "resume failed at {prompt}"
            );
        }
        capture.bodies.push(body);
        let history = read(&transcript)?;
        let meta = read(&state)?;
        let log = fs::read_to_string(&journal)?;
        ensure!(
            log.starts_with(&prefix) && (!summary || log == prefix),
            "journal prefix changed on restart"
        );
        prefix = log;
        for entry in fs::read_dir(task.join("log/outputs"))? {
            ensure!(
                !entry?
                    .file_name()
                    .to_string_lossy()
                    .starts_with("compaction-"),
                "unexpected archive"
            );
        }
        let current = history["items"].as_array().context("transcript items")?;
        let intact = current.starts_with(&original);
        ensure!(intact, "original transcript lost");
        capture.histories.push(history.clone());
        capture.ledgers.push(ledger(&meta)?);
        if summary {
            ensure!(
                current == &original && usage(&prefix)?.is_empty(),
                "failure changed history or journaled usage"
            );
            if stage == Stage::Intent {
                ensure!(meta == before, "intent changed while request held");
            } else {
                pending = Some(outbox(stage, &meta, &intent, &journal, &mut prefix)?);
            }
            continue;
        }
        let result: Value = serde_json::from_str(
            fs::read_to_string(root.join("stdout"))?
                .lines()
                .last()
                .context("missing result")?,
        )?;
        ensure!(
            result["status"] == "replied"
                && result["summary"] == "answer"
                && ledger(&result["usage"])? == ledger(&meta)?,
            "wrong resume result or ledger"
        );
        ensure!(
            current.len() == items.len() + 1
                && current.starts_with(&items)
                && current[items.len()]["role"] == "assistant"
                && current[items.len()]["content"][0]["text"] == "answer",
            "wrong resumed transcript"
        );
        items = current.clone();
        capture.observe(&meta, &intent, pending.as_ref(), &usage(&prefix)?, intact)?;
    }
    Ok(capture)
}

/// Compare each interruption and both subsequent recoveries against explicit Full.
///
/// # Errors
/// Returns an error on fixture failure or divergent requests, history, or billing.
pub(super) fn compare(bin: &Path, program: &Path, master: Option<&Path>) -> Result<Vec<Vec<u64>>> {
    let mut rows = Vec::new();
    for stage in [Stage::Intent, Stage::Outbox, Stage::Appended] {
        let full =
            run(bin, Mode::Full, stage).with_context(|| format!("Full billing {stage:?}"))?;
        for (label, path, mode) in [
            ("default", bin, Mode::Default),
            ("graph", bin, Mode::Graph(program)),
        ]
        .into_iter()
        .chain(master.map(|old| ("master", old, Mode::Default)))
        {
            let other =
                run(path, mode, stage).with_context(|| format!("{label} billing {stage:?}"))?;
            ensure!(
                full.bodies == other.bodies,
                "{label} billing HTTP mismatch at {stage:?}"
            );
            ensure!(
                full.histories == other.histories,
                "{label} billing transcript mismatch at {stage:?}"
            );
            ensure!(full == other, "{label} billing mismatch at {stage:?}");
            if matches!(mode, Mode::Graph(_)) {
                rows.extend(other.rows);
            }
        }
    }
    eprintln!("Full: 3 summary billing interruptions matched across two resumes each");
    Ok(rows)
}
