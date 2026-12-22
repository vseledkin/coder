//! Compare a supplied Sigil program with unprojected Coder using local processes.
//!
//! The immutable master CLI predates --context-policy. Compare its default
//! wire traffic to current default and explicit Full. The scripted graph has
//! no transport, so only compare their common text-turn boundaries.

// Rust guideline compliant 2026-08-12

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
}

#[derive(PartialEq)]
struct Legacy {
    requests: Vec<Value>,
    usage: Value,
    transcript: Value,
    resumed: Option<Box<Legacy>>,
    status: u64,
    summary: String,
}
impl Legacy {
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

fn response(reply: &Value) -> Result<Value> {
    let text = match reply.as_str() {
        Some("answer") => "answer",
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
    Ok(data)
}

fn legacy(bin: &Path, explicit: bool, script: &Value) -> Result<Legacy> {
    let tmp = tempfile::tempdir()?;
    let task = tmp.path().join("task");
    fs::create_dir(&task)?;
    let server =
        Server::http("127.0.0.1:0").map_err(|_| anyhow::anyhow!("loopback unavailable"))?;
    let cfg = json!({"provider":"openai-responses","api_base":format!("http://{}",server.server_addr()),"auth":"none","model":"local","stream":false,"workdir":".","mid_turn_steering":false,"max_turns":script["turn_limit"],"request_max_retries":0,"stream_max_retries":0,"unbounded_connection_retries":false});
    fs::write(task.join("config.json"), serde_json::to_vec(&cfg)?)?;
    // Resume the direct-answer case in a new CLI process. This extra
    // request is a legacy-only check and not part of the Sigil projection.
    let mut key = None;
    let mut result = submit(bin, explicit, tmp.path(), &server, script, false, &mut key)?;
    if script["turn_limit"] == 1 {
        let next = submit(bin, explicit, tmp.path(), &server, script, true, &mut key)?;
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
    explicit: bool,
    root: &Path,
    server: &Server,
    script: &Value,
    resumed: bool,
    cache_key: &mut Option<Option<Value>>,
) -> Result<Legacy> {
    let task = root.join("task");
    let mut cmd = child(bin, root);
    if explicit {
        cmd.args(["--context-policy", "full"]);
    }
    let log = root.join("events");
    let mut process = cmd
        .args([
            "--timeout-s",
            "15",
            "run-session",
            "task",
            "--message",
            if resumed { "follow-up" } else { "test" },
            "--json",
        ])
        .stdout(fs::File::create(&log)?)
        .spawn()?;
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
            ensure!(req.url() == "/responses", "unexpected endpoint");
            let mut body: Value = serde_json::from_reader(req.as_reader())?;
            ensure!(
                body["tools"] == json!([]) && body["input"].to_string().contains("test"),
                "unexpected task or tools"
            );
            // Replace only the per-session random ID. Detect loss, addition or
            // rotation inside a run before comparing the remaining request.
            let key = body.get("prompt_cache_key").cloned();
            ensure!(
                cache_key.get_or_insert_with(|| key.clone()) == &key,
                "cache key rotated"
            );
            if key.is_some() {
                body["prompt_cache_key"] = json!("SESSION");
            }
            let reply = response(&script["replies"][requests.len()])?;
            requests.push(body);
            req.respond(
                Response::from_string(reply.to_string()).with_header(
                    Header::from_bytes("Content-Type", "application/json")
                        .map_err(|_| anyhow::anyhow!("invalid fixture header"))?,
                ),
            )?;
        }
    })();
    if capture.is_err() {
        let _ = process.kill();
        let _ = process.wait();
    }
    let code = capture?;
    let events = fs::read_to_string(log)?;
    let result: Value = serde_json::from_str(events.lines().last().context("missing result")?)?;
    ensure!(result["type"] == "result", "missing terminal event");
    let summary = result["summary"]
        .as_str()
        .context("missing summary")?
        .to_owned();
    let status = match result["status"].as_str() {
        Some("replied") if summary == "answer" => 0,
        Some("error") if summary.contains("3 consecutive responses") => 1,
        Some("stopped_max_turns") => 2,
        _ => bail!("unexpected legacy exit after {} requests", requests.len()),
    };
    ensure!(
        code.code() == Some(i32::from(status == 1)),
        "unexpected legacy process status"
    );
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
    ensure!(
        usage["model_calls"] == requests.len() + usize::from(resumed) && !requests.is_empty(),
        "call accounting mismatch"
    );
    let transcript = serde_json::from_slice(&fs::read(task.join("transcript.json"))?)?;
    Ok(Legacy {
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
    let master = args.master.map(fs::canonicalize).transpose()?;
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
    let mut rows = vec![];
    for (index, case) in scenarios.iter().enumerate() {
        let script = json!({"profile":"full","grants":["model"],"activation_limit":256,"turn_limit":case["turn_limit"],"replies":case["replies"]});
        let candidate =
            graph(&bin, &program, &script).with_context(|| format!("graph case {index}"))?;
        let default = legacy(&bin, false, &script)?;
        let full = legacy(&bin, true, &script)?;
        default.compare(&full).context("default vs explicit Full")?;
        if let Some(master) = &master {
            legacy(master, false, &script)?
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
        row.extend(candidate);
        rows.push(row);
    }
    eprintln!(
        "Full: {} text cases matched; historical master {}.",
        rows.len(),
        if master.is_some() {
            "compared"
        } else {
            "not requested"
        }
    );
    println!("{}", serde_json::to_string(&rows)?);
    Ok(())
}
