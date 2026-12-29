//! Compare a supplied Sigil program with unprojected Coder using local processes.
//!
//! The immutable master CLI predates --context-policy. Compare its default
//! wire traffic to current default, explicit Full and the loopback graph.
//! Keep the offline scripted projection as a separate comparison.

// Rust guideline compliant 2026-08-12

#[path = "sigil/billing.rs"]
mod billing;
#[path = "sigil/checkpoint.rs"]
mod checkpoint;
#[path = "sigil/compact.rs"]
mod compact;
mod fixture_pool;
#[path = "sigil/lease.rs"]
mod lease;
#[path = "sigil/manual.rs"]
mod manual;
#[path = "sigil/overhead.rs"]
mod overhead;
#[path = "sigil/progress.rs"]
mod progress;
#[path = "sigil/projection.rs"]
mod projection;
#[path = "sigil/sampling.rs"]
mod sampling;
#[path = "sigil/steering.rs"]
mod steering;
#[path = "sigil/tools.rs"]
mod tools;

use anyhow::{Context, Result, bail, ensure};
use clap::Parser;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::{Duration, Instant},
};
use tiny_http::{Header, Response, Server};

#[derive(Parser)]
struct Args {
    #[arg(long)]
    coder: PathBuf,
    #[arg(long)]
    program: PathBuf,
    /// Optional frozen CLI, built by build-master.sh outside the working tree.
    #[arg(long)]
    master: Option<PathBuf>,
    #[arg(long)]
    loopback_observations: Option<PathBuf>,
    #[arg(long)]
    recovery_observations: Option<PathBuf>,
    #[arg(long)]
    tool_observations: Option<PathBuf>,
    #[arg(long)]
    repair_observations: Option<PathBuf>,
    #[arg(long)]
    projection_observations: Option<PathBuf>,
    #[arg(long)]
    steering_observations: Option<PathBuf>,
    #[arg(long)]
    manual_observations: Option<PathBuf>,
    #[arg(long)]
    checkpoint_observations: Option<PathBuf>,
    #[arg(long)]
    queue_observations: Option<PathBuf>,
    /// Two unreported fallback rows, then unpriced and quoted predecessor stops.
    #[arg(long)]
    disconnect_observations: Option<PathBuf>,
    #[arg(long)]
    storage_observations: Option<PathBuf>,
    #[arg(long)]
    billing_observations: Option<PathBuf>,
    #[arg(long)]
    replacement_observations: Option<PathBuf>,
    #[arg(long)]
    progress_observations: Option<PathBuf>,
    #[arg(long)]
    joint_observations: Option<PathBuf>,
    /// Write deterministic workload evidence, excluding all noisy clocks.
    #[arg(long)]
    overhead_observations: Option<PathBuf>,
    #[arg(long)]
    lease_observations: Option<PathBuf>,
    /// After agreement, collect paired CLI and in-process scripted samples.
    #[arg(long)]
    overhead_report: Option<PathBuf>,
    /// Run independent verification fixtures concurrently, never timed samples.
    #[arg(long, conflicts_with_all = ["overhead_report", "scripted_batch"])]
    parallel_comparisons: bool,
    #[arg(long, hide = true)]
    scripted_batch: Option<usize>,
}

#[derive(PartialEq)]
struct Observation {
    contention: Option<[u64; 4]>,
    requests: Vec<Value>,
    usage: Value,
    transcript: Value,
    resumed: Option<Box<Observation>>,
    status: u64,
    summary: String,
}
impl Observation {
    fn row(&self) -> Result<Vec<u64>> {
        let mut row = vec![
            self.status,
            self.requests.len() as u64,
            self.usage["model_calls"]
                .as_u64()
                .context("Missing call count")?,
        ];
        for request in &self.requests {
            row.push(request["input"].as_array().context("Missing input")?.len() as u64);
        }
        row.push(
            self.transcript["items"]
                .as_array()
                .context("Missing history")?
                .len() as u64,
        );
        Ok(row)
    }

    fn compare(&self, other: &Self) -> Result<()> {
        ensure!(
            self.requests == other.requests,
            "Full request bodies differ"
        );
        ensure!(
            self.transcript == other.transcript,
            "Full transcript differs"
        );
        ensure!(self.usage == other.usage, "Full accounting differs");
        ensure!(
            self.status == other.status && self.summary == other.summary,
            "Full result differs"
        );
        ensure!(self.resumed == other.resumed, "Full resumed state differs");
        Ok(())
    }
}

fn child(bin: &Path, root: &Path) -> Command {
    let mut c = Command::new(bin);
    c.current_dir(root)
        .env_clear()
        .env("HOME", root)
        .env("PATH", "")
        .stdin(Stdio::null())
        .stderr(Stdio::null());
    c
}

// Invalid launch combinations must fail before touching the task or server.
fn boundaries(bin: &Path, program: &Path) -> Result<()> {
    let root = tempfile::tempdir()?;
    // Native-only surfaces must reject an explicit program before dispatch.
    // Empty stdin and an isolated home prevent accidental editor interaction.
    for flags in [
        &["acp"][..],
        &["run-session", "task"],
        &["--plain"],
        &["--resume", "missing"],
        &["--continue"],
    ] {
        let output = child(bin, root.path())
            .arg("--program")
            .arg(program)
            .args(["--entry", "Coder"])
            .args(flags)
            .stderr(Stdio::piped())
            .output()?;
        let (exit, reason) = if flags[0].starts_with("--") {
            (2, "cannot be used with")
        } else {
            (1, "Use --program separately from subcommands")
        };
        ensure!(
            output.status.code() == Some(exit)
                && output.stdout.is_empty()
                && String::from_utf8_lossy(&output.stderr).contains(reason)
                && fs::read_dir(root.path())?.next().is_none(),
            "unsupported host path did not reject --program: {flags:?}"
        );
    }
    let task = root.path().join("ordinary");
    fs::create_dir(&task)?;
    let listener = std::net::TcpListener::bind("127.0.0.1:0")?;
    listener.set_nonblocking(true)?;
    let port = listener.local_addr()?.port().to_string();
    fs::write(
        root.path().join("unsafe.json"),
        br#"{"api_base":"http://127.0.0.1"}"#,
    )?;
    fs::write(
        root.path().join("invalid.json"),
        br#"{"context_policy":"invented"}"#,
    )?;
    fs::write(
        root.path().join("progress.json"),
        br#"{"progress_updates":true}"#,
    )?;
    fs::write(
        root.path().join("bad-progress.json"),
        br#"{"progress_updates":"yes"}"#,
    )?;
    let missing = root.path().join("missing.sgl");
    fs::write(
        &missing,
        include_str!("sigil/coder.sgl").replace(", workspace.shell?", ""),
    )?;
    for extra in [
        vec![],
        vec!["--allow-bash"],
        vec!["--api-base", "http://127.0.0.1"],
        vec!["--script", "-"],
        vec!["--loopback-turns", "65"],
        vec!["--loopback-policy", "unsafe.json"],
        vec!["--loopback-policy", "progress.json"],
        vec!["--loopback-policy", "bad-progress.json", "--loopback-tools"],
        vec!["--loopback-policy", "invalid.json"],
        vec!["--loopback-tools"],
        vec!["--loopback-compact"],
        vec!["--loopback-tools", "--loopback-steering"],
        vec!["--loopback-steering", "--loopback-tools", "--allow-bash"],
        vec![
            "--loopback-steering",
            "--loopback-tools",
            "--loopback-policy",
            "progress.json",
        ],
        vec!["--loopback-steering", "--loopback-policy", "invalid.json"],
    ] {
        let ordinary = extra.is_empty();
        let missing_declaration = extra.first() == Some(&"--loopback-tools");
        let runtime_denial = ordinary || extra.first() == Some(&"--loopback-policy");
        let output = child(bin, root.path())
            .arg("--program")
            .arg(if missing_declaration {
                &missing
            } else {
                program
            })
            .args([
                "--entry",
                "Coder",
                "-p",
                "test",
                "--loopback-port",
                &port,
                "--loopback-task",
                if ordinary { "ordinary" } else { "new" },
            ])
            .args(extra)
            .stdout(Stdio::null())
            .stderr(Stdio::piped())
            .output()?;
        let status = output.status;
        if missing_declaration {
            let diagnostic: Value = serde_json::from_slice(&output.stderr)?;
            ensure!(
                diagnostic["code"] == "SG301"
                    && diagnostic["message"] == "shell effect not declared",
                "wrong missing effect diagnostic"
            );
        }
        ensure!(
            status.code() == Some(if runtime_denial { 1 } else { 2 }),
            "wrong denial code for invalid loopback launch: {status}"
        );
    }
    for (entry, flags) in [
        ("CompactContext", vec!["-p", "/compact"]),
        ("Coder", vec!["--loopback-compact"]),
        ("CompactContext", vec!["--loopback-compact"]),
    ] {
        let status = child(bin, root.path())
            .arg("--program")
            .arg(program)
            .args([
                "--entry",
                entry,
                "--loopback-port",
                &port,
                "--loopback-task",
                "new",
            ])
            .args(flags)
            .stdout(Stdio::null())
            .status()?;
        ensure!(status.code() == Some(1), "manual entry denial failed");
    }
    ensure!(
        fs::read_dir(task)?.next().is_none()
            && !root.path().join("new").try_exists()?
            && listener
                .accept()
                .is_err_and(|e| e.kind() == std::io::ErrorKind::WouldBlock),
        "denied launch performed an effect"
    );
    Ok(())
}

fn response(reply: &Value) -> Result<Value> {
    let text = match reply.as_str() {
        Some("answer") => "answer",
        Some("followup") => "second response",
        Some("predecessor" | "bare-predecessor") => "first reply",
        Some("refusal" | "invalid" | "tool" | "abort" | "interrupted" | "unreported") => {
            "discarded"
        }
        Some("empty") => "",
        Some("cutoff") => "partial",
        _ => bail!("unknown script response"),
    };
    let mut data = json!({"status":"completed","output":[{"type":"message","role":"assistant","content":[{"type":"output_text","text":text}]}],
        "usage":{"input_tokens":40,"input_tokens_details":{"cached_tokens":8},"output_tokens":2}});
    if reply == "cutoff" {
        data["status"] = json!("incomplete");
        data["incomplete_details"] = json!({"reason":"max_output_tokens"});
    }
    match reply.as_str() {
        Some("refusal") => data["refusal"] = json!({"category":"fixture"}),
        Some("invalid") => data["output"][0]["content"] = Value::Null,
        // Unlike the HTTP decoder-failure control below, A must decode to
        // real text before a dependent response can supersede it.
        Some("bare-predecessor") => {
            data.as_object_mut()
                .context("missing predecessor")?
                .remove("usage");
        }
        Some("interrupted" | "unreported") => {
            data["output"] = Value::Null;
            if reply == "unreported" {
                data.as_object_mut().unwrap().remove("usage");
            }
        }
        Some("followup") => data["usage"]["input_tokens_details"]["cached_tokens"] = json!(0),
        Some("tool") => {
            data["output"] = json!([{"type":"function_call","name":"bash","call_id":"unexpected","arguments":"{}"}])
        }
        _ => {}
    }
    Ok(data)
}

#[derive(Clone, Copy)]
enum Mode<'a> {
    Default,
    Full,
    Graph(&'a Path),
}

fn exercise(bin: &Path, mode: Mode<'_>, script: &Value) -> Result<Observation> {
    exercise_with(bin, mode, script, None)
}

fn exercise_with(
    bin: &Path,
    mode: Mode<'_>,
    script: &Value,
    sample: Option<&mut sampling::Sample>,
) -> Result<Observation> {
    let tmp = tempfile::tempdir()?;
    let task = tmp.path().join("task");

    let server =
        Server::http("127.0.0.1:0").map_err(|_| anyhow::anyhow!("loopback unavailable"))?;
    let cfg = json!({"provider":"openai-responses","api_base":format!("http://{}",server.server_addr()),"auth":"none","model":"local","stream":false,"workdir":".","mid_turn_steering":false,"max_turns":script["turn_limit"],"request_max_retries":0,"stream_max_retries":0,"unbounded_connection_retries":false});
    if !matches!(mode, Mode::Graph(_)) {
        fs::create_dir(&task)?;
        fs::write(task.join("config.json"), serde_json::to_vec(&cfg)?)?;
    }
    // Resume the direct-answer case in a new CLI process for every path.
    let timed = sample.is_some();
    let mut key = None;
    let mut result = submit(bin, mode, tmp.path(), &server, script, &mut key, sample)?;
    if timed {
        return Ok(result);
    }
    if script["turn_limit"] == 1 && script["replies"][0] == "answer" {
        let next = submit(bin, mode, tmp.path(), &server, script, &mut key, None)?;
        let history = next.requests[0]["input"]
            .as_array()
            .context("missing resumed input")?;
        ensure!(
            history.len() == 3
                && history[0]["role"] == "user"
                && history[1]["role"] == "assistant"
                && history[1].to_string().contains("answer")
                && history[2].to_string().contains("follow-up"),
            "Full did not retain the previous exchange"
        );
        result.resumed = Some(Box::new(next));
    }
    Ok(result)
}

fn submit(
    bin: &Path,
    mode: Mode<'_>,
    root: &Path,
    server: &Server,
    script: &Value,
    cache_key: &mut Option<Option<Value>>,
    mut sample: Option<&mut sampling::Sample>,
) -> Result<Observation> {
    let resumed = cache_key.is_some();
    let task = root.join("task");
    let mut cmd = child(bin, root);
    let message = if resumed { "follow-up" } else { "test" };
    if let Mode::Graph(program) = mode {
        let port = server
            .server_addr()
            .to_ip()
            .context("Missing loopback address")?
            .port();
        cmd.arg("--program").arg(program).args([
            "--entry",
            "Coder",
            "-p",
            message,
            "--loopback-task",
            "task",
            "--loopback-port",
            &port.to_string(),
            "--loopback-turns",
            &script["turn_limit"].to_string(),
        ]);
    } else {
        if matches!(mode, Mode::Full) {
            cmd.args(["--context-policy", "full"]);
        }
        cmd.args([
            "--timeout-s",
            "15",
            "run-session",
            "task",
            "--message",
            message,
            "--json",
        ]);
    }
    let log = root.join("events");
    cmd.stdout(fs::File::create(&log)?);
    let timer = sample
        .as_deref_mut()
        .map(sampling::Sample::start)
        .transpose()?;
    let mut process = cmd.spawn()?;
    let mut contention = None;
    let mut requests = vec![];

    let start = Instant::now();
    let capture = (|| -> Result<_> {
        loop {
            if let Some(status) = process.try_wait()? {
                break Ok(status);
            }
            ensure!(
                start.elapsed() < Duration::from_secs(20),
                "legacy fixture timeout"
            );
            let Some(mut req) = server.recv_timeout(Duration::from_millis(10))? else {
                continue;
            };
            let received = Instant::now();
            ensure!(req.url() == "/responses", "unexpected endpoint");
            ensure!(
                !req.headers().iter().any(|h| h.field.equiv("Authorization")),
                "unexpected authentication"
            );
            let mut body: Value = serde_json::from_reader(req.as_reader())?;
            ensure!(
                body["tools"] == json!([]) && body["input"].to_string().contains("test"),
                "unexpected task or tools"
            );
            // Replace only the per-session random ID. Detect loss, addition or
            // rotation inside a run before comparing the remaining request.
            let key = body.get("prompt_cache_key").cloned();
            ensure!(
                key.as_ref().is_some_and(Value::is_string),
                "missing cache identity"
            );
            ensure!(
                cache_key.get_or_insert_with(|| key.clone()) == &key,
                "cache key rotated"
            );
            if key.is_some() {
                body["prompt_cache_key"] = json!("SESSION");
            }
            if sample.is_none()
                && !resumed
                && requests.is_empty()
                && script["turn_limit"] == 1
                && script["replies"][0] == "answer"
            {
                contention = Some(lease::contend(&mut cmd, &task, server)?);
            }
            let reply = if resumed {
                response(&json!("followup"))?
            } else {
                response(&script["replies"][requests.len()])?
            };
            requests.push(body);
            req.respond(
                Response::from_string(reply.to_string()).with_header(
                    Header::from_bytes("Content-Type", "application/json")
                        .map_err(|_| anyhow::anyhow!("invalid fixture header"))?,
                ),
            )?;
            if let Some(sample) = sample.as_deref_mut() {
                sample.service += received.elapsed();
                if requests.len() == sample.expected {
                    use wait_timeout::ChildExt;
                    let remaining = Duration::from_secs(20).saturating_sub(start.elapsed());
                    break process
                        .wait_timeout(remaining)?
                        .context("timed CLI did not exit");
                }
            }
        }
    })();
    if capture.is_err() {
        let _ = process.kill();
        let _ = process.wait();
    }
    let code = capture?;
    if let (Some(sample), Some(timer)) = (sample, timer) {
        sample.finish(timer)?;
    }
    let events = fs::read_to_string(log)?;
    let result: Value = serde_json::from_str(events.lines().last().context("missing result")?)?;
    ensure!(result["type"] == "result", "missing terminal event");
    let summary = result["summary"]
        .as_str()
        .context("missing summary")?
        .to_owned();
    let status = match result["status"].as_str() {
        Some("replied") if summary == if resumed { "second response" } else { "answer" } => 0,
        Some("error") if summary.contains("3 consecutive responses") => 1,
        Some("stopped_max_turns") => 2,
        Some("stopped_refusal") => 3,
        Some("error")
            if matches!(
                script["replies"][0].as_str(),
                Some("interrupted" | "unreported")
            ) =>
        {
            5
        }
        Some("error")
            if matches!(
                script["replies"][0].as_str(),
                Some("invalid" | "tool" | "abort")
            ) =>
        {
            4
        }
        _ => bail!(
            "unexpected fixture exit after {} requests ({})",
            requests.len(),
            result["graph"]["exit"]
        ),
    };
    ensure!(
        code.code() == Some(i32::from(matches!(status, 1 | 4 | 5))),
        "unexpected legacy process status"
    );
    if matches!(mode, Mode::Graph(_)) {
        let r = &result["graph"];
        let exit = match status {
            0 => "success",
            1 => "EmptyReply",
            2 => "TurnLimit",
            3 => "Refused",
            5 => "LoopbackFailure",
            4 if script["replies"][0] == "abort" => "Abort",
            _ => "InvalidReply",
        };
        ensure!(
            r["exit"] == exit && r["calls"] == if status == 5 { 0 } else { requests.len() },
            "unexpected host exit or calls"
        );
        if status == 0 {
            ensure!(
                r["output"] == json!({"answer":summary}),
                "graph answer mismatch"
            );
        }
        if status == 5 {
            ensure!(
                r["visits"]
                    .as_array()
                    .and_then(|v| v.last())
                    .is_some_and(|v| v["site"] == "ask" && v["outcome"] == "failed"),
                "missing failed request"
            );
        } else {
            trace(r, status)?;
        }
    }
    let mut usage = json!({});
    for key in [
        "turn",
        "model_calls",
        "input_tokens",
        "output_tokens",
        "cached_tokens",
        "cache_write_tokens",
        "cost_known",
        "cost_usd",
        "usage_complete",
    ] {
        usage[key] = result["usage"]
            .get(key)
            .context("missing accounting field")?
            .clone();
    }
    // Both broken envelopes fail before a graph return. Only one
    // lacks a terminal report and therefore has no accounting entry.
    let n = if script["replies"][0] == "unreported" {
        0
    } else {
        requests.len() + usize::from(resumed)
    };
    ensure!(
        usage["model_calls"] == n && !requests.is_empty() && (status != 5 || requests.len() == 1),
        "call accounting mismatch"
    );

    ensure!(
        usage["input_tokens"] == 40 * n
            && usage["output_tokens"] == 2 * n
            && usage["cached_tokens"] == 8 * (n - usize::from(resumed))
            && (n == 0 || usage["cost_known"] == false),
        "fixture usage mismatch"
    );
    if matches!(mode, Mode::Graph(_)) {
        let journal = fs::read_to_string(task.join("log/journal.jsonl"))?;
        let entries = journal
            .lines()
            .map(serde_json::from_str::<Value>)
            .collect::<Result<Vec<_>, _>>()?;
        let receipts = entries
            .iter()
            .filter(|e| e["type"] == "usage")
            .collect::<Vec<_>>();
        ensure!(
            receipts.len() == n
                && receipts
                    .iter()
                    .enumerate()
                    .all(|(i, e)| e["cache_measured"] == true
                        && e["cached_tokens"] == if resumed && i == 1 { 0 } else { 8 }
                        && e["cost_known"] == false),
            "incorrect durable receipts"
        );
        ensure!(
            !journal.contains("discarded\"")
                && !journal.contains("unexpected")
                && !entries.iter().any(|e| e["type"] == "tool_start"),
            "untrusted output persisted or executed"
        );
    }
    let transcript = serde_json::from_slice(&fs::read(task.join("transcript.json"))?)?;
    Ok(Observation {
        contention,
        requests,
        status,
        usage,
        summary,
        transcript,
        resumed: None,
    })
}

fn graph(bin: &Path, program: &Path, script: &Value) -> Result<[u64; 4]> {
    let tmp = tempfile::tempdir()?;
    fs::write(tmp.path().join("script.json"), serde_json::to_vec(script)?)?;
    let out = child(bin, tmp.path())
        .arg("--program")
        .arg(program)
        .args(["--entry", "Coder", "-p", "test", "--script", "script.json"])
        .output()?;
    let r: Value = serde_json::from_slice(&out.stdout).context("no valid program report")?;
    let exit = match r["exit"].as_str() {
        Some("success") if r["output"] == json!({"answer":"answer"}) => 0,
        Some("EmptyReply") => 1,
        Some("TurnLimit") => 2,
        _ => bail!("unexpected graph exit"),
    };
    ensure!(
        out.status.code() == Some(i32::from(exit != 0)),
        "wrong graph process exit"
    );
    trace(&r, exit)
}

fn trace(r: &Value, exit: u64) -> Result<[u64; 4]> {
    let visits = r["visits"].as_array().context("missing frame trace")?;
    let count = |agent: &str, site: &str, outcome: &str| {
        visits
            .iter()
            .filter(|v| v["agent"] == agent && v["site"] == site && v["outcome"] == outcome)
            .count() as u64
    };
    let calls = count("Coder", "ask", "returned");
    let measures = count("CompactContext", "measure", "fits");
    let checks = count("Coder", "recheck", "allowed");
    ensure!(
        r["calls"] == calls && calls == measures && calls == checks && r["summary"]["sent"] == 0,
        "missing Full probe or request"
    );
    ensure!(
        count("Coder", "final", "ready") == u64::from(exit == 0)
            && count("Coder", "queue", "done") == u64::from(exit == 0),
        "finalization mismatch"
    );
    Ok([exit, calls, measures, checks])
}
// Every comparison gets its own temporary sessions and loopback servers. Only
// the parent writes receipts. It joins all workers before any timed sampling.
fn comparisons(args: &Args, bin: &Path, program: &Path, master: Option<&Path>) -> Result<()> {
    type Compare = fn(&Path, &Path, Option<&Path>) -> Result<Vec<Vec<u64>>>;
    let checks: [(&Option<PathBuf>, Compare); 14] = [
        (&args.joint_observations, steering::joint),
        (&args.progress_observations, progress::compare),
        (&args.billing_observations, billing::compare),
        (&args.replacement_observations, checkpoint::compare),
        (&args.tool_observations, |b, p, m| {
            tools::compare(b, p, m, false)
        }),
        (&args.storage_observations, compact::storage),
        (&args.queue_observations, steering::queue),
        (&args.disconnect_observations, steering::disconnect),
        (&args.checkpoint_observations, compact::checkpoints),
        (&args.steering_observations, steering::compare),
        (&args.manual_observations, manual::compare),
        (&args.repair_observations, |b, p, m| {
            tools::compare(b, p, m, true)
        }),
        (&args.projection_observations, |b, p, _| {
            projection::compare(b, p)
        }),
        (&args.recovery_observations, compact::compare),
    ];
    let workers = if args.parallel_comparisons { 4 } else { 1 };
    let rows = fixture_pool::collect(&checks, workers, |(_, check)| check(bin, program, master))?;
    ensure!(rows.len() == checks.len(), "missing Sigil comparison");
    for ((path, _), rows) in checks.into_iter().zip(rows) {
        if let Some(path) = path {
            fs::write(path, serde_json::to_vec(&rows)?)?;
        }
    }
    Ok(())
}

fn main() -> Result<()> {
    let args = Args::parse();
    let bin = args.coder.canonicalize()?;
    // Freeze the caller's input once across all processes, including
    // when the original file changes while a benchmark is running.
    let snapshot = tempfile::tempdir()?;
    let program = snapshot.path().join("candidate.sgl");
    ensure!(
        args.program.metadata()?.len() <= 256 * 1024,
        "oversize graph"
    );
    let bytes = fs::read(&args.program)?;
    fs::write(&program, &bytes)?;
    let digest = Sha256::digest(&bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect::<String>();
    eprintln!("Candidate SHA-256: {digest}");

    let master = args.master.as_ref().map(fs::canonicalize).transpose()?;
    ensure!(
        master.as_ref() != Some(&bin),
        "master must be a separate binary"
    );
    let cases: Value = serde_json::from_str(include_str!("sigil/cases.json"))?;
    let mut scenarios = vec![json!({"turn_limit":1,"replies":["answer"]})];
    scenarios.extend(
        cases["execute"]
            .as_array()
            .context("missing inventory")?
            .iter()
            .filter(|r| r["file"] == "retry.sgl" && r["grants"] == json!(["model"]))
            .cloned(),
    );
    ensure!(scenarios.len() == 6, "incomplete comparison inventory");
    let scripts = scenarios
        .iter()
        .map(|case| {
            json!({"profile":"full", "grants":["model"], "activation_limit":256,
               "turn_limit":case["turn_limit"], "replies":case["replies"]})
        })
        .collect::<Vec<_>>();
    if let Some(n) = args.scripted_batch {
        println!(
            "{}",
            overhead::measure(std::str::from_utf8(&bytes)?, &scripts, n)?
        );
        return Ok(());
    }
    boundaries(&bin, &program)?;
    comparisons(&args, &bin, &program, master.as_deref())?;
    let mut rows = vec![];
    let mut observed = vec![];
    let mut resumed = None;
    let mut references = Vec::new();
    let mut leases = Vec::new();
    for (index, script) in scripts.iter().enumerate() {
        let candidate =
            graph(&bin, &program, script).with_context(|| format!("graph case {index}"))?;
        let default = exercise(&bin, Mode::Default, script)?;
        let mut full = exercise(&bin, Mode::Full, script)?;
        default.compare(&full).context("default vs explicit Full")?;
        if let Some(master) = &master {
            exercise(master, Mode::Default, script)?
                .compare(&full)
                .context("frozen master vs explicit Full")?;
        }
        let mut row = vec![
            default.status,
            default.requests.len() as u64,
            full.status,
            full.requests.len() as u64,
        ];
        ensure!(
            row[..2] == candidate[..2],
            "graph disagrees with Full on case {index}"
        );
        let live = exercise(&bin, Mode::Graph(&program), script)
            .with_context(|| format!("loopback case {index}"))?;
        full.compare(&live)
            .with_context(|| format!("Full vs loopback case {index}"))?;
        observed.push(live.row()?);
        if live.resumed.is_some() {
            leases.push(lease::row(&live)?);
        }
        if let Some(next) = live.resumed {
            resumed = Some(next.row()?);
        }
        row.extend(candidate);
        // The timed comparison covers a fresh task, not a second resume process.
        full.resumed = None;
        references.push(full);
        rows.push(row);
    }
    ensure!(leases.len() == 1, "missing task lease evidence");
    if let Some(file) = args.lease_observations {
        fs::write(file, serde_json::to_vec(&leases)?)?;
    }
    observed.push(resumed.context("missing resumed result")?);
    for failure in ["refusal", "invalid", "tool", "unreported", "interrupted"] {
        let script = json!({"turn_limit":1,"replies":[failure]});
        let live = exercise(&bin, Mode::Graph(&program), &script)
            .with_context(|| format!("loopback {failure}"))?;
        if failure == "refusal" {
            exercise(&bin, Mode::Full, &script)?.compare(&live)?;
        } else if matches!(failure, "unreported" | "interrupted") {
            // Graph faults have a fixed public message, unlike native errors.
            // Check both before comparing the rest of the observations.
            let full = exercise(&bin, Mode::Full, &script)?;
            let message = if failure == "unreported" {
                "Stream ended without a completed response"
            } else {
                "Model request failed with reported usage (HTTP 200)"
            };
            ensure!(full.summary == message, "unexpected native failure");
            ensure!(
                live.summary == "Loopback text task failed",
                "unexpected graph failure"
            );
            ensure!(
                full.requests == live.requests && full.transcript == live.transcript,
                "interrupted request or transcript mismatch"
            );
            ensure!(
                full.status == 5
                    && live.status == 5
                    && full.usage == live.usage
                    && full.resumed.is_none()
                    && live.resumed.is_none(),
                "interrupted settlement mismatch"
            );
        }
        observed.push(live.row()?);
    }
    // Mutate the reference fixture, not the caller's file. A graph exit after a
    // complete response must still settle the receipt, without appending text.
    let mutant = snapshot.path().join("abort.sgl");
    let abort = include_str!("sigil/coder.sgl").replace(
        "ask.returned      -> prior",
        "ask.returned      -> fail Abort",
    );
    fs::write(&mutant, abort)?;
    observed.push(
        exercise(
            &bin,
            Mode::Graph(&mutant),
            &json!({"turn_limit":1,"replies":["abort"]}),
        )?
        .row()?,
    );
    if let Some(file) = args.loopback_observations {
        fs::write(file, serde_json::to_vec(&observed)?)?;
    }
    eprintln!(
        "Full: {} scripted and HTTP text cases matched, including resume; refusal, invalid reply and tool rejection checked; historical master {}.",
        rows.len(),
        if master.is_some() {
            "compared"
        } else {
            "not requested"
        }
    );
    if args.overhead_report.is_some() || args.overhead_observations.is_some() {
        let report = sampling::report(
            &bin,
            &program,
            &scripts,
            &references,
            &digest,
            args.overhead_report.is_some(),
        )?;
        if let Some(path) = args.overhead_observations {
            fs::write(path, serde_json::to_vec(&report["scripted"]["rows"])?)?;
        }
        if let Some(path) = args.overhead_report {
            fs::write(path, serde_json::to_vec_pretty(&report)?)?;
        }
    }
    println!("{}", serde_json::to_string(&rows)?);
    Ok(())
}
