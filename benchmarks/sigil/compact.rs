//! Differential Full compaction with isolated seeded fixture sessions.
//! Only the server sees the response schedule. The candidate sees ordinary
//! session data and an allowlisted numerical policy, never expected outcomes.

// Rust guideline compliant 2026-08-12

use super::{Mode, child};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    fs,
    path::Path,
    time::{Duration, Instant},
};
use tiny_http::{Header, Response, Server};

const CASES: [&str; 20] = [
    "auto",
    "invalid",
    "larger",
    "edited",
    "lost",
    "pending",
    "cap",
    "split",
    "split-cap",
    "no-cut",
    "overflow",
    "repeat",
    "limit",
    "forced-invalid",
    "rejected",
    "reported",
    "three",
    "rearmed",
    "restart",
    "no-space",
];

struct Capture {
    bodies: Vec<Value>,
    checkpoint: Value,
    receipts: Vec<Value>,
    history: Value,
    archives: Vec<Value>,
    result: Value,
    row: Vec<u64>,
}
impl Capture {
    fn compare(&self, other: &Self) -> Result<()> {
        ensure!(self.bodies == other.bodies, "request body mismatch");
        ensure!(
            self.receipts == other.receipts,
            "summary or main billing mismatch"
        );
        ensure!(
            self.history == other.history,
            "persisted transcript mismatch"
        );
        ensure!(self.archives == other.archives, "archive mismatch");
        ensure!(self.result == other.result, "result or ledger mismatch");
        Ok(())
    }
}

fn policy(case: &str, forced: bool) -> Value {
    let mut v = json!({"context_window":20000,"compaction":{"enabled":true,"keep_recent_tokens":1,"reserve_tokens":0},
      "pricing_per_token":{"input":0.000002,"cached_input":0.000001,"cache_write":0.000003,"cache_write_12h":0.000005,"output":0.000004}});
    if matches!(
        case,
        "split" | "split-cap" | "pending" | "three" | "restart"
    ) {
        v["pricing_per_token"]["long_above"] = json!(4800);
        v["pricing_per_token"]["long"] = json!({"per_million":[4,2,6,8]});
    } else {
        v["compaction"]["threshold_tokens"] = json!(if forced { 16000 } else { 1000 });
    }
    if case == "no-space" {
        v["max_output_tokens"] = json!(200);
    }
    if matches!(case, "cap" | "split-cap") {
        v["max_cost_usd"] = json!(0.00005);
    }
    v
}

pub(super) fn reply(case: &str, summary: bool, overflow: bool, index: usize) -> (u16, Value) {
    if overflow {
        return (400, json!({"error":{"message":"prompt is too long"}}));
    }
    let usage = json!({"input_tokens":40,"output_tokens":2,"input_tokens_details":{"cached_tokens":if summary{8}else{0},"cache_write_tokens":5,"cache_write_tokens_details":{"ttl_30m_tokens":3,"ttl_12h_tokens":2}}});
    let text = if summary {
        match case {
            "lost" => return (504, json!({"error":{"message":"gateway timeout"}})),
            "rejected" => return (400, json!({"error":{"message":"bad summary request"}})),
            "reported" => {
                return (
                    400,
                    json!({"error":{"message":"reported failure"},"usage":usage}),
                );
            }
            "invalid" | "forced-invalid" => String::new(),
            "larger" => "z".repeat(11000),
            _ => format!("checkpoint {index}"),
        }
    } else {
        "answer".into()
    };
    (
        200,
        json!({"status":"completed","output":[{"type":"message","role":"assistant","content":[{"type":"output_text","text":text}]}],"usage":usage}),
    )
}

fn command(
    bin: &Path,
    mode: Mode<'_>,
    root: &Path,
    port: u16,
    prompt: &str,
    turns: u32,
    cfg: &mut Value,
) -> Result<std::process::Command> {
    let mut cmd = child(bin, root);
    if let Mode::Graph(program) = mode {
        fs::write(root.join("policy.json"), cfg.to_string())?;
        cmd.arg("--program").arg(program).args([
            "--entry",
            "Coder",
            "-p",
            prompt,
            "--loopback-task",
            "task",
            "--loopback-port",
            &port.to_string(),
            "--loopback-policy",
            "policy.json",
            "--loopback-turns",
            &turns.to_string(),
        ]);
    } else {
        cfg.as_object_mut().context("policy")?.extend(serde_json::from_value::<serde_json::Map<String,Value>>(json!({"provider":"openai-responses","api_base":format!("http://127.0.0.1:{port}"),"auth":"none","model":"local","stream":false,"workdir":".","mid_turn_steering":false,"max_turns":turns,"request_max_retries":0,"stream_max_retries":0,"unbounded_connection_retries":false}))?);
        fs::write(root.join("task/config.json"), cfg.to_string())?;
        if matches!(mode, Mode::Full) {
            cmd.args(["--context-policy", "full"]);
        }
        cmd.args([
            "--timeout-s",
            "15",
            "run-session",
            "task",
            "--message",
            prompt,
            "--json",
        ]);
    }
    Ok(cmd)
}

// All recovery cases start with the same uncharged synthetic history.
pub(super) fn seed(task: &Path, mode: Mode<'_>) -> Result<Vec<Value>> {
    fs::create_dir_all(task.join(".state"))?;
    if matches!(mode, Mode::Graph(_)) {
        fs::write(task.join(".sigil-loopback-v1"), "")?;
    }
    let items = vec![
        json!({"role":"user","content":"old request"}),
        json!({"role":"assistant","content":"x".repeat(8200)}),
    ];
    fs::write(
        task.join("transcript.json"),
        json!({"items":items}).to_string(),
    )?;
    fs::write(
        task.join(".state/meta.json"),
        json!({"turn":0,"model_calls":0,"cost_usd":0.0,"cost_known":true}).to_string(),
    )?;
    Ok(items)
}

pub(super) fn restart(
    bin: &Path,
    mode: Mode<'_>,
    root: &Path,
    port: u16,
    prompt: &str,
    automatic: bool,
) -> Result<std::process::Command> {
    let mut cmd = command(
        bin,
        mode,
        root,
        port,
        prompt,
        3,
        &mut policy("auto", !automatic),
    )?;
    // A killed graph cannot clean up its temporary store.
    cmd.env("TMPDIR", root);
    Ok(cmd)
}

pub(super) fn read(path: &Path) -> Result<Value> {
    Ok(serde_json::from_slice(&fs::read(path)?)?)
}

fn run(bin: &Path, mode: Mode<'_>, case: &str, pending: &str) -> Result<Capture> {
    exercise(bin, mode, case, pending, None)
}

fn exercise(
    bin: &Path,
    mode: Mode<'_>,
    case: &str,
    pending: &str,
    prior: Option<&Capture>,
) -> Result<Capture> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let task = root.join("task");
    fs::create_dir_all(task.join(".state"))?;
    let server =
        Server::http("127.0.0.1:0").map_err(|_| anyhow::anyhow!("loopback unavailable"))?;
    let port = server
        .server_addr()
        .to_ip()
        .context("no local address")?
        .port();
    let legacy_storage = case == "legacy-forced-storage";
    let forced_storage = case == "forced-storage" || legacy_storage;
    let storage = case == "storage" || forced_storage;
    let forced = forced_storage
        || matches!(
            case,
            "overflow" | "repeat" | "limit" | "no-cut" | "forced-invalid" | "rearmed"
        );
    let outputs = task.join("log/outputs");
    let saved = root.join("saved-outputs");
    let turns = if case == "limit" { 1 } else { 3 };
    let mut cfg = policy(case, forced || case == "measure");
    let length = if cfg["pricing_per_token"]["long"].is_object() {
        // The 11,008-byte chunk limit includes role labels and separators.
        // 22,000 bytes plus these labels just crosses the second boundary.
        if case == "three" { 22000 } else { 21000 }
    } else {
        8200
    };
    let seed = if let Some(capture) = prior {
        let mut items = capture.history["items"].clone();
        if case == "stale-prefix" {
            // The same length and shape cannot identify the same history.
            items[0]["content"] = json!("new request");
        }
        items
    } else if case == "no-cut" {
        json!([])
    } else {
        json!([{"role":"user","content":"old request"},{"role":"assistant","content":"x".repeat(length)}])
    };
    fs::write(
        task.join("transcript.json"),
        json!({"items":seed}).to_string(),
    )?;
    let mut meta = json!({"turn":0,"model_calls":0,"cost_usd":0.0,"cost_known":true});
    if let Some(capture) = prior {
        let mut checkpoint = capture.checkpoint.clone();
        if case == "stale-request" {
            checkpoint["request"] = json!("0".repeat(64));
        } else if case == "zero" {
            checkpoint["tokens"] = json!(0);
        }
        meta["compaction_usage"] = checkpoint;
    }
    if case == "restart" {
        // A prior process persisted its intent but did not record an outcome.
        meta["summary_submission"] =
            json!({"prompt_hash":pending,"id":"interrupted-fixture","ts":1.0,"model":"local"});
    }
    if case == "pending" {
        meta["uncertain_summaries"][pending] = json!("prior-uncertain");
    }
    fs::write(task.join(".state/meta.json"), meta.to_string())?;
    if matches!(mode, Mode::Graph(_)) {
        fs::write(task.join(".sigil-loopback-v1"), "")?;
    }
    let mut cmd = command(bin, mode, root, port, "test", turns, &mut cfg)?;
    let log = root.join("events");
    let mut child = cmd.stdout(fs::File::create(&log)?).spawn()?;
    let mut bodies = vec![];
    let (mut mains, mut summaries) = (0u64, 0usize);
    let mut cache = None;
    let mut before = None;
    let start = Instant::now();
    let capture = (|| -> Result<_> {
        loop {
            if let Some(code) = child.try_wait()? {
                return Ok(code);
            }
            ensure!(start.elapsed() < Duration::from_secs(20), "fixture timeout");
            let Some(mut req) = server.recv_timeout(Duration::from_millis(10))? else {
                continue;
            };
            ensure!(
                req.url() == "/responses"
                    && !req.headers().iter().any(|h| h.field.equiv("Authorization")),
                "unexpected endpoint or auth"
            );
            let mut body: Value = serde_json::from_reader(req.as_reader())?;
            ensure!(
                body["tools"] == json!([]) && bodies.len() < 6,
                "unexpected tools or extra requests"
            );
            let key = body["prompt_cache_key"]
                .as_str()
                .context("missing cache key")?;
            ensure!(
                cache.get_or_insert_with(|| key.to_owned()) == key,
                "cache identity changed"
            );
            body["prompt_cache_key"] = json!("SESSION");
            let summary = body["instructions"]
                .as_str()
                .is_some_and(|s| s.starts_with("You are a context summarization assistant"));
            if summary {
                summaries += 1;
                ensure!(
                    body["max_output_tokens"].as_u64().is_some_and(|n| n >= 256),
                    "missing summary cap"
                );
                let mut transcript: Value =
                    serde_json::from_slice(&fs::read(task.join("transcript.json"))?)?;
                before.get_or_insert_with(|| transcript.clone());
                if storage {
                    // The CLI has opened the session but cannot commit until we reply.
                    ensure!(
                        summaries == 1 && mains == u64::from(forced),
                        "unexpected storage retry or trigger"
                    );
                    fs::rename(&outputs, &saved)?;
                    fs::File::create_new(&outputs)?;
                }
                if case == "edited" {
                    transcript["items"][0]["content"] = json!("changed by fixture");
                    fs::write(task.join("transcript.json"), transcript.to_string())?;
                }
            } else {
                mains += 1;
                if storage {
                    ensure!(
                        mains == 1 && summaries == usize::from(!forced),
                        "unexpected storage main request"
                    );
                }
                ensure!(
                    body["max_output_tokens"] == cfg["max_output_tokens"],
                    "summary cap leaked to main"
                );
            }
            bodies.push(body);
            let (status, mut data) = reply(
                case,
                summary,
                !summary && forced && (mains == 1 || case == "repeat"),
                summaries,
            );
            if case == "rearmed" && !summary && mains == 2 {
                data["status"] = json!("incomplete");
                data["incomplete_details"] = json!({"reason":"max_output_tokens"});
            }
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
        let _ = child.kill();
        let _ = child.wait();
    }
    let code = capture?;
    let result: Value = serde_json::from_str(
        fs::read_to_string(log)?
            .lines()
            .last()
            .context("missing compaction result")?,
    )?;
    let status = match result["status"].as_str() {
        Some("replied") => 0,
        Some("context_full") => 1,
        Some("stopped_max_turns") => 2,
        Some("stopped_max_cost") => 3,
        Some("error") if forced_storage => 4,
        _ => bail!(
            "unexpected status {} graph {} after {mains} main and {summaries} summaries",
            result["status"],
            result["graph"]["exit"]
        ),
    };
    ensure!(
        code.code() == Some(i32::from(result["status"] == "error")),
        "unexpected process status"
    );
    let history: Value = serde_json::from_slice(&fs::read(task.join("transcript.json"))?)?;
    let meta: Value = serde_json::from_slice(&fs::read(task.join(".state/meta.json"))?)?;
    let mut archives = vec![];
    if storage {
        ensure!(
            outputs.symlink_metadata()?.is_file(),
            "archive obstruction removed"
        );
    }
    for entry in fs::read_dir(if storage { &saved } else { &outputs })? {
        let path = entry?.path();
        if path
            .file_name()
            .is_some_and(|n| n.to_string_lossy().starts_with("compaction-"))
        {
            let archive: Value = serde_json::from_slice(&fs::read(path)?)?;
            ensure!(
                Some(&archive) == before.as_ref(),
                "archive not original history"
            );
            archives.push(archive);
        }
    }
    let mut receipts = vec![];
    let mut reported = 0;
    let (mut ordinary, mut failed, mut committed) = (0, 0, 0);
    for line in fs::read_to_string(task.join("log/journal.jsonl"))?.lines() {
        let e: Value = serde_json::from_str(line)?;
        if e["type"] == "usage" {
            let summary = e["purpose"] == "compaction";
            if summary {
                reported += u64::from(e["usage_complete"] == true);
            } else {
                ordinary += 1;
            }
            if storage {
                ensure!(
                    e["usage_complete"] == true
                        && e["input_tokens"] == 40
                        && e["output_tokens"] == 2
                        && e["cache_measured"] == true
                        && e["cached_tokens"] == if summary { 8 } else { 0 }
                        && e["cache_write_tokens"] == 5
                        && e["cost_known"] == true
                        && e["cost_usd"].is_number(),
                    "incomplete storage usage receipt"
                );
            }
            receipts.push(json!([
                e["purpose"],
                e["turn"],
                e["input_tokens"],
                e["cached_tokens"],
                e["cache_measured"],
                e["cache_write_tokens"],
                e["output_tokens"],
                e["cost_known"],
                e["cost_usd"],
                e["usage_complete"]
            ]));
        } else if storage {
            match e["type"].as_str() {
                Some("compaction_failed") => {
                    let error = e["error"].as_str().context("missing archive error")?;
                    ensure!(
                        reported == 1
                            && ordinary == 0
                            && error.contains(
                                &std::io::Error::from_raw_os_error(nix::libc::ENOTDIR).to_string()
                            ),
                        "expected archive I/O failure after summary settlement"
                    );
                    if forced && result["status"] == "error" && !matches!(mode, Mode::Graph(_)) {
                        ensure!(result["summary"] == error, "native storage error hidden");
                    }
                    failed += 1;
                }
                Some("compaction") => committed += 1,
                Some("model_call") => {
                    ensure!(failed == u64::from(!forced), "wrong main call order")
                }
                _ => {}
            }
        }
    }
    let uncertain = meta["uncertain_summaries"]
        .as_object()
        .map_or(0, |o| o.len());
    ensure!(
        uncertain == usize::from(matches!(case, "lost" | "pending" | "restart"))
            && meta["summary_submission"].is_null(),
        "unresolved billing mismatch"
    );
    if case == "restart" {
        ensure!(
            meta["uncertain_summaries"][pending] == "interrupted-fixture"
                && receipts.len() == 2
                && receipts[0][0] == "compaction"
                && receipts[0][7] == false,
            "interrupted intent not recovered exactly once"
        );
    }
    let usage = &result["usage"];
    let mut row = vec![
        status,
        mains,
        summaries as u64,
        reported,
        archives.len() as u64,
        usage["turn"].as_u64().context("missing turn")?,
    ];
    if matches!(mode, Mode::Graph(_)) {
        let graph = &result["graph"];
        ensure!(
            graph["summary"]
                == json!({"sent":summaries,"reported":reported,"archives":archives.len()}),
            "summary counts disagree with HTTP, journal or archives"
        );
        let visits = graph["visits"].as_array().context("missing trace")?;
        if storage {
            ensure!(
                visits
                    .iter()
                    .any(|v| v["site"] == "commit" && v["outcome"] == "failed")
                    && visits.iter().any(|v| v["site"] == "failed"
                        && v["outcome"] == if forced { "propagate" } else { "unchanged" }),
                "wrong graph archive failure path"
            );
            if forced {
                ensure!(
                    graph["exit"] == "CompactionError"
                        && result["summary"] == "Loopback text task failed",
                    "unexpected graph storage error"
                );
            }
        }
        row.push(
            visits
                .iter()
                .filter(|v| v["site"] == "gate" && v["outcome"] == "skip")
                .count() as u64,
        );
        row.push(visits.iter().filter(|v| v["site"] == "recheck").count() as u64);
        for v in visits.iter().filter(|v| v["agent"] == "CompactContext") {
            let id = [
                "measure", "plan", "check", "chunk", "admit", "send", "settle", "append",
                "validate", "commit", "failed",
            ]
            .iter()
            .position(|site| v["site"] == *site)
            .context("unknown summary node")?;
            row.push(1 + id as u64);
        }
    }
    let known = usage["cost_known"]
        .as_bool()
        .context("missing price evidence")?;
    row.push(u64::from(known));
    if known {
        let units = usage["cost_usd"].as_f64().context("missing price")? * 1_000_000.0;
        ensure!(
            (units - units.round()).abs() < 1e-6,
            "nonintegral fixture microdollars"
        );
        row.push(units.round() as u64);
    }
    if storage {
        let original = before.as_ref().context("no summary request")?["items"]
            .as_array()
            .context("missing original transcript")?;
        let intact = history["items"]
            .as_array()
            .context("missing final transcript")?
            .starts_with(original);
        ensure!(
            original.len() == 3
                && original.starts_with(seed.as_array().context("missing seed")?)
                && mains == 1
                && summaries == 1
                && bodies[usize::from(!forced)]["input"].as_array() == Some(original),
            "main request did not use the original messages"
        );
        ensure!(
            intact
                && archives.is_empty()
                && failed == 1
                && committed == 0
                && reported == 1
                && ordinary == u64::from(!forced)
                && known
                // The seed has history but no prior token totals. Complete
                // receipts cannot retroactively fill that gap.
                && usage["usage_complete"] == false
                && usage["cost_usd"].is_number()
                && usage["model_calls"] == reported + ordinary
                && usage["turn"] == ordinary,
            "archive failure lost usage or changed history"
        );
        if forced {
            ensure!(
                result["status"]
                    == if legacy_storage {
                        "context_full"
                    } else {
                        "error"
                    },
                "overflow masked the archive error"
            );
        } else {
            ensure!(
                result["status"] == "replied" && result["summary"] == "answer",
                "automatic storage failure stopped main"
            );
        }
        row = vec![
            u64::from(!code.success()),
            mains,
            summaries as u64,
            reported,
            ordinary,
            archives.len() as u64,
            failed,
            committed,
            u64::from(intact),
        ];
    }
    // Native exposes the archive error, while loopback redacts host faults.
    // Compare their exit flags separately from the common billing record.
    let terminal = (!forced_storage).then_some((&result["status"], &result["summary"]));
    let result = json!([
        terminal,
        usage["model_calls"],
        usage["turn"],
        usage["input_tokens"],
        usage["cached_tokens"],
        usage["cache_write_tokens"],
        usage["output_tokens"],
        usage["cost_known"],
        usage["cost_usd"],
        usage["usage_complete"],
        meta["economics"]["summary_calls"],
        uncertain
    ]);
    Ok(Capture {
        checkpoint: meta["compaction_usage"].clone(),
        bodies,
        receipts,
        history,
        archives,
        result,
        row,
    })
}

pub(super) fn compare(bin: &Path, program: &Path, master: Option<&Path>) -> Result<Vec<Vec<u64>>> {
    // Derive the blocked second prompt from an independent native request.
    let split = run(bin, Mode::Full, "split", "")?;
    ensure!(
        split.row[2] == 2,
        "expected exactly two native summary sends"
    );
    let prompt =
        split.bodies.get(1).context("second chunk missing")?["input"][0]["content"][0]["text"]
            .as_str()
            .context("summary text missing")?;
    let pending = Sha256::digest(prompt.as_bytes())
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect::<String>();
    let mut rows = vec![];
    for case in CASES {
        let full =
            run(bin, Mode::Full, case, &pending).with_context(|| format!("native {case}"))?;
        full.compare(&run(bin, Mode::Default, case, &pending)?)
            .with_context(|| format!("default compaction {case}"))?;
        let graph = run(bin, Mode::Graph(program), case, &pending)
            .with_context(|| format!("graph {case}"))?;
        full.compare(&graph)
            .with_context(|| format!("compaction case {case}"))?;
        if let Some(old) = master {
            full.compare(&run(old, Mode::Default, case, &pending)?)
                .with_context(|| format!("master compaction {case}"))?;
        }
        rows.push(graph.row);
    }
    eprintln!("Full: {} HTTP compaction cases matched", rows.len());
    Ok(rows)
}

/// Compare automatic and overflow-forced archive failures after summary settlement.
///
/// # Errors
/// Returns an error on fixture failure or a mismatched request, receipt, or outcome.
pub(super) fn storage(bin: &Path, program: &Path, master: Option<&Path>) -> Result<Vec<Vec<u64>>> {
    let mut rows = vec![];
    for case in ["storage", "forced-storage"] {
        let full = run(bin, Mode::Full, case, "").with_context(|| format!("native {case}"))?;
        let graph =
            run(bin, Mode::Graph(program), case, "").with_context(|| format!("graph {case}"))?;
        let default =
            run(bin, Mode::Default, case, "").with_context(|| format!("default {case}"))?;
        for other in [&default, &graph] {
            full.compare(other)
                .with_context(|| format!("compaction {case}"))?;
            ensure!(full.row == other.row, "storage outcome mismatch for {case}");
        }
        if let Some(old) = master {
            // Preserve the historical misclassification as an explicit negative
            // control. Requests, charges, transcript and journal must still match.
            let forced = case == "forced-storage";
            let legacy = run(
                old,
                Mode::Default,
                if forced {
                    "legacy-forced-storage"
                } else {
                    case
                },
                "",
            )?;
            full.compare(&legacy)
                .with_context(|| format!("master {case}"))?;
            ensure!(
                legacy.row[0] == 0 && full.row[1..] == legacy.row[1..],
                "master storage effects differ"
            );
        }
        rows.push(graph.row);
    }
    eprintln!("Current Full: 2 archive failure cases matched");
    if master.is_some() {
        eprintln!(
            "Historical master: automatic archive failure matched; forced storage effects matched but status differs (context_full vs error)"
        );
    }
    Ok(rows)
}

/// Copy only a native usage checkpoint and synthetic history, not the meter
/// or any outstanding debit. Compare the following activation's effects.
pub(super) fn checkpoints(
    bin: &Path,
    program: &Path,
    master: Option<&Path>,
) -> Result<Vec<Vec<u64>>> {
    let seed = run(bin, Mode::Full, "measure", "")?;
    ensure!(
        seed.bodies.len() == 1
            && seed.checkpoint["count"] == 3
            && seed.checkpoint["tokens"] == 40
            && seed.history["items"][0]["content"] == "old request",
        "missing native measurement"
    );
    let mut rows = vec![];
    for case in ["same", "stale-prefix", "stale-request", "zero"] {
        let full = exercise(bin, Mode::Full, case, "", Some(&seed))?;
        let graph = exercise(bin, Mode::Graph(program), case, "", Some(&seed))?;
        full.compare(&graph)
            .with_context(|| format!("checkpoint {case}"))?;
        for path in std::iter::once(bin).chain(master) {
            full.compare(&exercise(path, Mode::Default, case, "", Some(&seed))?)?;
        }
        let expected = usize::from(case != "same");
        ensure!(
            graph.bodies.len() == expected + 1 && graph.archives.len() == expected,
            "wrong checkpoint decision for {case}"
        );
        // The regular compaction trace ends with the known flag and price.
        ensure!(
            graph.row.len() >= 11 && graph.row[graph.row.len() - 2] == 1,
            "missing priced checkpoint receipt"
        );
        let mut row = graph.row[2..5].to_vec();
        row.extend_from_slice(&graph.row[8..graph.row.len() - 2]);
        rows.push(row);
    }
    eprintln!("Full: 4 persisted measurement identity cases matched");
    Ok(rows)
}
