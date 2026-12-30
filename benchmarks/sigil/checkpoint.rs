//! Interrupt a forced compaction after transcript replacement, then resume twice.

// Rust guideline compliant 2026-08-12

use super::{Mode, compact, compact::read};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, ExitStatus},
    time::{Duration, Instant},
};
use tiny_http::{Header, Response, Server};

const GOOD: &str = ".state/transcript.last_good.json";
const CHECKPOINT: &str = ".state/checkpoint.json";

fn user(text: &str) -> Value {
    json!({"type":"message","role":"user","content":[{"type":"input_text","text":text}]})
}

#[derive(Default)]
struct Wire {
    key: Option<String>,
    intent: String,
    bodies: Vec<Value>,
    summaries: u64,
    mains: u64,
}

impl Wire {
    fn launch(
        &mut self,
        mut cmd: Command,
        server: &Server,
        root: &Path,
        first: bool,
        input: &[Value],
    ) -> Result<(ExitStatus, Value)> {
        let task = root.join("task");
        let log = root.join("events");
        let mut process = cmd.stdout(fs::File::create(&log)?).spawn()?;
        let start = Instant::now();
        let prior = self.bodies.len();
        let capture = (|| -> Result<_> {
            loop {
                if let Some(code) = process.try_wait()? {
                    return Ok(code);
                }
                ensure!(
                    start.elapsed() < Duration::from_secs(20),
                    "checkpoint timeout"
                );
                let Some(mut req) = server.recv_timeout(Duration::from_millis(10))? else {
                    continue;
                };
                ensure!(
                    req.url() == "/responses"
                        && !req.headers().iter().any(|h| h.field.equiv("Authorization")),
                    "unexpected route or authentication"
                );
                let mut body: Value = serde_json::from_reader(req.as_reader())?;
                let key = body["prompt_cache_key"].as_str().context("no cache key")?;
                ensure!(
                    !key.is_empty() && self.key.get_or_insert_with(|| key.to_owned()) == key,
                    "cache identity changed"
                );
                body["prompt_cache_key"] = json!("SESSION");
                let summary = body["instructions"]
                    .as_str()
                    .is_some_and(|s| s.starts_with("You are a context summarization assistant"));
                ensure!(body["tools"] == json!([]), "unexpected tools");
                if summary {
                    ensure!(
                        first && self.mains == 1 && self.summaries == 0,
                        "unexpected summary or retry"
                    );
                    self.summaries += 1;
                    let meta = read(&task.join(".state/meta.json"))?;
                    self.intent = meta["summary_submission"]["id"]
                        .as_str()
                        .filter(|id| !id.is_empty())
                        .context("missing durable summary intent")?
                        .to_owned();
                    ensure!(
                        meta["model_calls"] == 0
                            && read(&task.join("transcript.json"))?["items"] == json!(input)
                            && !task.join(CHECKPOINT).try_exists()?,
                        "unexpected history or charges before settlement"
                    );
                    // The CLI cannot commit until it receives this reply.
                    let good = task.join(GOOD);
                    if good.try_exists()? {
                        fs::rename(&good, root.join("saved-good"))?;
                    }
                    fs::create_dir(good)?;
                } else {
                    ensure!(self.bodies.len() == prior, "unexpected main retry");
                    self.mains += 1;
                    ensure!(body["input"] == json!(input), "wrong main history");
                }
                self.bodies.push(body);
                let (status, data) = compact::reply("auto", summary, first && !summary, 1);
                req.respond(
                    Response::from_string(data.to_string())
                        .with_status_code(status)
                        .with_header(
                            Header::from_bytes("Content-Type", "application/json")
                                .map_err(|_| anyhow::anyhow!("fixture header"))?,
                        ),
                )?;
            }
        })();
        if capture.is_err() {
            let _ = process.kill();
            let _ = process.wait();
        }
        let code = capture?;
        ensure!(
            self.bodies.len() == prior + 1 + usize::from(first),
            "missing checkpoint request"
        );
        let events = fs::read_to_string(log)?;
        let result: Value = serde_json::from_str(events.lines().last().context("no result")?)?;
        ensure!(result["type"] == "result", "missing terminal event");
        Ok((code, result))
    }
}

fn failure(
    mode: Mode<'_>,
    legacy: bool,
    code: ExitStatus,
    result: &Value,
    error: &str,
) -> Result<()> {
    ensure!(
        error.contains(&std::io::Error::from_raw_os_error(nix::libc::EISDIR).to_string()),
        "not a last-good persistence failure"
    );
    if legacy {
        // The frozen CLI did not recognize tempfile::PersistError on overflow.
        ensure!(
            code.success()
                && result["status"] == "context_full"
                && result["summary"]
                    .as_str()
                    .is_some_and(|s| s.starts_with("The conversation exceeds the context window")),
            "historical checkpoint outcome changed"
        );
    } else {
        ensure!(
            code.code() == Some(1) && result["status"] == "error",
            "checkpoint failure was masked"
        );
        if matches!(mode, Mode::Graph(_)) {
            let visits = result["graph"]["visits"]
                .as_array()
                .context("missing graph trace")?;
            ensure!(
                result["graph"]["exit"] == "CompactionError"
                    && result["summary"] == "Loopback text task failed"
                    && visits
                        .iter()
                        .any(|v| v["site"] == "commit" && v["outcome"] == "failed")
                    && visits
                        .iter()
                        .any(|v| v["site"] == "failed" && v["outcome"] == "propagate"),
                "graph did not propagate the commit failure"
            );
        } else {
            ensure!(result["summary"] == error, "native storage error hidden");
        }
    }
    Ok(())
}

#[derive(Default)]
struct Journal {
    receipts: Vec<Value>,
    error: String,
}

impl Journal {
    fn load(task: &Path, intent: &str, prior: &[Value]) -> Result<Self> {
        let mut journal = Self::default();
        let mut started = false;
        for line in fs::read_to_string(task.join("log/journal.jsonl"))?.lines() {
            let e: Value = serde_json::from_str(line)?;
            match e["type"].as_str() {
                Some("compaction_start") => {
                    ensure!(
                        !started && e["reason"] == "overflow",
                        "wrong compaction trigger"
                    );
                    started = true;
                }
                Some("compaction") => anyhow::bail!("unexpected successful commit"),
                Some("compaction_failed") => {
                    ensure!(
                        journal.receipts.len() == 1 && journal.error.is_empty(),
                        "expected one failure after summary settlement"
                    );
                    journal.error = e["error"].as_str().context("no storage error")?.to_owned();
                }
                Some("usage") => {
                    let index = journal.receipts.len();
                    let summary = e["purpose"] == "compaction";
                    let id = e["billing_id"].as_str().context("missing billing ID")?;
                    ensure!(
                        started
                            && !id.is_empty()
                            && summary == (index == 0)
                            && summary == (id == intent)
                            && !journal.receipts.iter().any(|r| r["billing_id"] == id),
                        "duplicate or unrelated receipt"
                    );
                    ensure!(
                        e["turn"] == index
                            && e["usage_complete"] == true
                            && e["input_tokens"] == 40
                            && e["output_tokens"] == 2
                            && e["cache_measured"] == true
                            && e["cached_tokens"] == if summary { 8 } else { 0 }
                            && e["cache_write_tokens"] == 5
                            && e["cost_known"] == true
                            && e["cost_usd"].is_number(),
                        "incorrect cache or billing receipt"
                    );
                    journal.receipts.push(e);
                }
                _ => {}
            }
        }
        ensure!(
            !journal.error.is_empty()
                && journal.receipts.len() == prior.len() + 1
                && journal.receipts.starts_with(prior),
            "missing, changed or replayed receipt"
        );
        Ok(journal)
    }
}

fn ledger(meta: &Value, usage: &Value, receipts: &[Value]) -> Result<Value> {
    let calls = receipts.len();
    let latest = receipts.last().context("missing receipt")?;
    let mut totals = json!({});
    for key in [
        "turn",
        "model_calls",
        "input_tokens",
        "cached_tokens",
        "cache_write_tokens",
        "output_tokens",
        "usage_complete",
        "cost_known",
        "cost_usd",
        "economics",
    ] {
        ensure!(meta[key] == usage[key], "result disagrees with saved {key}");
        totals[key] = meta[key].clone();
    }
    // No seeded charges. Imported history lacks token totals, so complete
    // individual receipts do not make lifetime usage complete.
    let mut paid = 0.0;
    for r in receipts {
        paid += r["cost_usd"].as_f64().context("missing charge")?;
    }
    ensure!(
        meta["model_calls"] == calls
            && meta["turn"] == calls - 1
            && meta["input_tokens"] == 40 * calls
            && meta["output_tokens"] == 2 * calls
            && meta["cached_tokens"] == 8
            && meta["cache_write_tokens"] == 5 * calls
            && meta["usage_complete"] == false
            && meta["cost_known"] == true
            && (meta["cost_usd"].as_f64().context("no ledger total")? - paid).abs() < 1e-12
            && meta["economics"]["summary_calls"] == 1
            && meta["economics"]["calls"] == calls
            && meta["economics"]["attempts"] == 1
            && meta["last_billing_id"] == latest["billing_id"]
            && meta["summary_submission"].is_null()
            && meta["billing_receipt"].is_null()
            && meta["summary_receipt"].is_null()
            && meta["uncertain_summaries"].is_null(),
        "unsettled or duplicated checkpoint charges"
    );
    Ok(totals)
}

fn archives(task: &Path) -> Result<Vec<PathBuf>> {
    let mut paths = vec![];
    for entry in fs::read_dir(task.join("log/outputs"))? {
        let entry = entry?;
        if entry
            .file_name()
            .to_string_lossy()
            .starts_with("compaction-")
        {
            ensure!(entry.file_type()?.is_file(), "not an archive file");
            paths.push(entry.path());
        }
    }
    Ok(paths)
}

#[derive(PartialEq)]
struct Effects {
    bodies: Vec<Value>,
    histories: Vec<Value>,
    receipts: Vec<Value>,
    ledgers: Vec<Value>,
    rows: Vec<Vec<u64>>,
}

fn run(bin: &Path, mode: Mode<'_>, legacy: bool) -> Result<Effects> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let task = root.join("task");
    let mut input = compact::seed(&task, mode)?;
    let server =
        Server::http("127.0.0.1:0").map_err(|_| anyhow::anyhow!("loopback unavailable"))?;
    let port = server
        .server_addr()
        .to_ip()
        .context("loopback address")?
        .port();
    let mut wire = Wire::default();
    input.push(user("test"));
    let cmd = compact::restart(bin, mode, root, port, "test", false)?;
    let (code, result) = wire.launch(cmd, &server, root, true, &input)?;
    let journal = Journal::load(&task, &wire.intent, &[])?;
    failure(mode, legacy, code, &result, &journal.error)?;
    let mut receipts = journal.receipts;
    let meta = read(&task.join(".state/meta.json"))?;
    let mut ledgers = vec![ledger(&meta, &result["usage"], &receipts)?];
    let original = json!({"items":input});
    let paths = archives(&task)?;
    ensure!(
        paths.len() == 1 && read(&paths[0])? == original,
        "missing original archive"
    );
    let history = read(&task.join("transcript.json"))?;
    let prefix = history["items"]
        .as_array()
        .context("missing compacted history")?
        .clone();
    let state = read(&task.join(CHECKPOINT))?;
    ensure!(
        state["items"] == history["items"]
            && state["rollback"] == original["items"]
            && state["meta"]["last_billing_id"] == wire.intent
            && ledger(&state["meta"], &result["usage"], &receipts)? == ledgers[0]
            && prefix.len() == 2
            && prefix[1] == user("test")
            && prefix[0]["role"] == "user"
            && prefix[0]["content"][0]["text"]
                .as_str()
                .is_some_and(|text| text.ends_with("<summary>\ncheckpoint 1\n</summary>")
                    && text.matches("checkpoint 1").count() == 1),
        "checkpoint does not contain the compacted history and original rollback"
    );
    fs::remove_dir(task.join(GOOD))?;
    let saved = root.join("saved-good");
    if saved.try_exists()? {
        fs::rename(saved, task.join(GOOD))?;
    }

    let mut histories = vec![history];
    let mut rows = vec![];
    input.clone_from(&prefix);
    for prompt in ["again", "last"] {
        input.push(user(prompt));
        let cmd = compact::restart(bin, mode, root, port, prompt, false)?;
        let (code, result) = wire.launch(cmd, &server, root, false, &input)?;
        ensure!(
            code.success() && result["status"] == "replied" && result["summary"] == "answer",
            "resume did not answer {prompt}"
        );
        let meta = read(&task.join(".state/meta.json"))?;
        receipts = Journal::load(&task, &wire.intent, &receipts)?.receipts;
        ledgers.push(ledger(&meta, &result["usage"], &receipts)?);
        let pending = task.join(CHECKPOINT).try_exists()?;
        let history = read(&task.join("transcript.json"))?;
        let items = history["items"].as_array().context("missing history")?;
        input.push(json!({"type":"message","role":"assistant","content":[{"type":"output_text","text":"answer"}]}));
        // Responses stores a null message ID locally but omits it on the wire.
        let mut expected = input.clone();
        for item in expected
            .iter_mut()
            .filter(|item| item["role"] == "assistant")
        {
            item["id"] = Value::Null;
        }
        ensure!(
            *items == expected && !pending,
            "incorrect resumed transcript or checkpoint"
        );
        let current = archives(&task)?;
        let intact = current == paths && read(&paths[0])? == original;
        ensure!(intact, "original archive lost or changed");
        let postings = receipts
            .iter()
            .filter(|r| r["billing_id"] == wire.intent)
            .count();
        rows.push(vec![
            wire.summaries,
            wire.mains,
            postings as u64,
            receipts.len() as u64,
            meta["model_calls"]
                .as_u64()
                .context("missing model calls")?,
            current.len() as u64,
            u64::from(pending),
            u64::from(items.starts_with(&prefix)),
            u64::from(intact),
            u64::from(receipts[0]["usage_complete"] == true),
        ]);
        histories.push(history);
    }
    // Compare nondeterministic IDs within a task, not between isolated tasks.
    let receipts = receipts
        .iter()
        .map(|r| {
            json!([
                r["purpose"],
                r["turn"],
                r["input_tokens"],
                r["cache_measured"],
                r["cached_tokens"],
                r["cache_write_tokens"],
                r["output_tokens"],
                r["cost_known"],
                r["cost_usd"],
                r["usage_complete"]
            ])
        })
        .collect();
    Ok(Effects {
        bodies: wire.bodies,
        histories,
        receipts,
        ledgers,
        rows,
    })
}

/// Compare forced checkpoint recovery across two fresh CLI resumes.
///
/// # Errors
/// Returns an error on fixture failure or inconsistent requests, recovery, or accounting.
pub(super) fn compare(bin: &Path, program: &Path, master: Option<&Path>) -> Result<Vec<Vec<u64>>> {
    let full = run(bin, Mode::Full, false).context("Full checkpoint")?;
    let default = run(bin, Mode::Default, false).context("default checkpoint")?;
    let graph = run(bin, Mode::Graph(program), false).context("graph checkpoint")?;
    ensure!(full == default, "default checkpoint effects differ");
    ensure!(full == graph, "graph checkpoint effects differ");
    if let Some(old) = master {
        let legacy = run(old, Mode::Default, true).context("historical checkpoint")?;
        ensure!(full == legacy, "historical checkpoint effects differ");
        eprintln!(
            "Historical master: checkpoint effects matched but status differs (context_full vs error)"
        );
    }
    eprintln!("Current Full: forced replacement checkpoint matched across two resumes");
    Ok(graph.rows)
}
