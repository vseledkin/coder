//! Compare one low-effort Codex decision per policy on a fixed history.
//!
//! No inference unless --live is passed. By default two loopback exchanges
//! establish memory; --structured instead tests five host projections of a
//! single journal. Only the final request is timed and scored.

// Rust guideline compliant 2026-08-12

use anyhow::{Context, Result, ensure};
use clap::Parser;
use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::{Duration, Instant},
};
use tiny_http::{Header, Response, Server};

#[path = "context_once/structured.rs"]
mod structured;

#[derive(Parser)]
struct Args {
    #[arg(long)]
    coder: PathBuf,
    #[arg(long)]
    model: String,
    /// Submit one decision per policy using Coder's linked Codex account.
    #[arg(long)]
    live: bool,
    /// Batch the Rust repair and shipping tasks using five host-side views.
    #[arg(long)]
    structured: bool,
}

// Rust adaptation of HumanEval 26; see benchmarks/HumanEval.LICENSE.
const SPEC: &str = "Repair the Rust function solve(xs: Vec<i32>) -> Vec<i32>. Remove ALL occurrences of every integer appearing more than once, including nonadjacent repeats. Keep singleton values in original input order, including negatives. Identify the invariant.";
const NOTE: &str =
    "Preserve original order of integers occurring exactly once, including negatives.";
const QUESTION: &str = "Pick the patch satisfying the original requirement, and compute the exact result on [7,-2,0,3,7,3,3,-8]. Reply with the letter and resulting list like X:[1,2]. No explanation.\nA: xs.sort(); xs.dedup(); xs\nB: xs.iter().copied().filter(|x| xs.iter().filter(|y| *y == x).count() == 1).collect()\nC: let mut seen = std::collections::HashSet::new(); xs.retain(|x| seen.insert(*x)); xs\nD: xs.retain(|x| *x >= 0); xs.dedup(); xs";

fn submit(
    args: &Args,
    dir: &Path,
    policy: &str,
    prompt: &str,
    fixture: Option<(&Server, &str)>,
) -> Result<Vec<Value>> {
    let mut cfg = json!({"provider":"openai-responses", "model":args.model, "reasoning_effort":"low",
        "context_policy":policy, "workdir":".", "max_turns":1, "compaction":{"enabled":false},
        "mid_turn_steering":false,"request_max_retries":0,"stream_max_retries":0,"unbounded_connection_retries":false});
    if let Some((server, _)) = fixture {
        cfg["api_base"] = json!(format!("http://{}", server.server_addr()));
        cfg["auth"] = json!("none");
        cfg["stream"] = json!(false);
    } else {
        ensure!(args.live, "Live inference disabled");
        cfg["auth"] = json!("codex");
        cfg["api_base"] = json!("https://chatgpt.com/backend-api/codex");
    }
    fs::write(dir.join("config.json"), serde_json::to_vec(&cfg)?)?;
    let mut child = Command::new(&args.coder)
        .args([
            "--max-turns",
            "1",
            "--effort",
            "low",
            "--timeout-s",
            "90",
            "run-session",
        ])
        .arg(dir)
        .args(["--json", "--message", prompt])
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    if let Some((server, response)) = fixture {
        let Some(mut req) = server.recv_timeout(Duration::from_secs(8))? else {
            let _ = child.kill();
            let _ = child.wait();
            anyhow::bail!("Local history setup failed");
        };
        let request: Value = serde_json::from_reader(req.as_reader())?;
        ensure!(
            request["reasoning"]["effort"] == "low",
            "Wrong reasoning effort"
        );
        if args.structured {
            structured::verify_request(&request, prompt)?;
        }
        let reply = json!({"status":"completed", "output":[{"type":"message","role":"assistant","content":[{"type":"output_text","text":response}]}],
            "usage":{"input_tokens":0,"output_tokens":0,"cost_usd":0.0}});
        req.respond(
            Response::from_string(reply.to_string())
                .with_header(Header::from_bytes("Content-Type", "application/json").unwrap()),
        )?;
    }
    let output = child.wait_with_output()?;
    let events: Vec<Value> = output
        .stdout
        .split(|b| *b == b'\n')
        .filter_map(|line| serde_json::from_slice(line).ok())
        .collect();
    ensure!(
        output.status.success()
            && events
                .iter()
                .any(|e| e["type"] == "result" && e["status"] == "replied"),
        "{policy}: trial incomplete, stopping without retry"
    );
    Ok(events)
}

fn main() -> Result<()> {
    let args = Args::parse();
    if args.structured {
        return structured::run(&args);
    }
    let root = tempfile::Builder::new()
        .prefix("context-once-")
        .tempdir_in("target")?
        .keep();
    eprintln!("Private trial directory: {}", root.display());
    let server =
        Server::http("127.0.0.1:0").map_err(|_| anyhow::anyhow!("Cannot bind loopback fixture"))?;
    let log = (0..48).map(|n|format!("case {n}: xs=[{n},-2,300,{n},-2,-8] dedup() returned [{n},-2,300,{n},-2,-8], expected [300,-8]\n")).collect::<String>();
    let policies = ["full", "marked", "rolling", "hybrid", "selective"];
    // Build the entire common prefix offline before submitting any live prompt.
    for policy in policies {
        let dir = root.join(policy);
        fs::create_dir(&dir)?;
        let mut reply = String::from(
            "The invariant is stable order among all values whose total frequency is exactly one, regardless of sign or adjacency.",
        );
        if !matches!(policy, "full" | "selective") {
            reply.push_str(&format!(" ⏮{NOTE}⏭"));
        }
        submit(&args, &dir, policy, SPEC, Some((&server, &reply)))?;
        let mut reply = String::from(
            "Adjacent duplicate removal fails on separated repeats. We need a total frequency check, not just a set of seen values.",
        );
        if policy != "full" {
            let prior = if matches!(policy, "hybrid" | "rolling") {
                NOTE
            } else {
                ""
            };
            reply.push_str(&format!(
                " ⏮{prior} Vec::dedup misses nonadjacent duplicates.⏭"
            ));
        }
        submit(&args, &dir, policy, &log, Some((&server, &reply)))?;
    }
    for policy in policies {
        let dir = root.join(policy);
        let start = Instant::now();
        let fixture = (!args.live).then_some((&server, "B:[-2,0,-8]"));
        let events = submit(&args, &dir, policy, QUESTION, fixture)?;
        let elapsed = start.elapsed().as_secs_f64();
        let mut calls = events.iter().filter(|e| e["type"] == "usage");
        let usage = calls.next().context("Missing usage event")?;
        ensure!(
            calls.next().is_none() && usage["usage_complete"] == true,
            "Invalid call count or missing usage"
        );
        let result = events
            .iter()
            .find(|e| e["type"] == "result")
            .context("Missing answer")?;
        let answer = result["summary"]
            .as_str()
            .unwrap_or_default()
            .split_whitespace()
            .collect::<String>();
        println!(
            "{}",
            json!({"policy":policy,"live":args.live,"passed":answer=="B:[-2,0,-8]",
            "input":usage["input_tokens"], "cached":usage["cached_tokens"],"output":usage["output_tokens"],"reasoning":usage["reasoning_tokens"],
            "estimated_usd":usage["cost_usd"],"provider_s":usage["latency_s"],"wall_s":elapsed})
        );
    }
    Ok(())
}
