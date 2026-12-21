//! Compare five Coder policies on two short Rust patch-selection tasks.
//!
//! This opt-in driver submits real requests. It never executes model output.
//! Each row names a separate Coder session for inspection with `coder trace`.

// Rust guideline compliant 2026-08-12

use anyhow::{Context, Result, ensure};
use clap::Parser;
use serde_json::{Value, json};
use std::{path::PathBuf, process::Command, time::Instant};

#[derive(Parser)]
struct Args {
    /// Path to the locally built Coder executable.
    #[arg(long)]
    coder: PathBuf,
    #[arg(long)]
    model: String,
    #[arg(long)]
    provider: String,
    #[arg(long)]
    effort: String,
    /// Estimated USD stop threshold per session (ten sessions, checked before requests).
    #[arg(long)]
    max_cost_usd: f64,
}

// Adapted from HumanEval 26 and 158 (benchmarks/HumanEval.LICENSE).
struct Task {
    name: &'static str,
    requirement: &'static str,
    failure: &'static str,
    patches: &'static str,
    correct: &'static str,
}

const TASKS: [Task; 2] = [
    Task {
        name: "duplicates",
        requirement: "Fix Rust solve(xs: Vec<i32>): remove every occurrence of any repeated integer. Preserve original order. Identify the key invariant in one sentence.",
        failure: "fn solve(mut xs: Vec<i32>) -> Vec<i32> { xs.dedup(); xs }\n[8,2,8,3] returns [8,2,8,3].",
        patches: "A: xs.sort(); xs.dedup(); xs\nB: xs.iter().copied().filter(|x| xs.iter().filter(|y| *y == x).count() == 1).collect()\nC: let mut seen = std::collections::HashSet::new(); xs.retain(|v| seen.insert(*v)); xs",
        correct: "B",
    },
    Task {
        name: "words",
        requirement: "Fix a Rust function returning the word with the largest number of distinct Unicode characters. On ties return the lexicographically smallest word. Identify the invariant in one sentence.",
        failure: "xs.iter().max_by_key(|w| w.len()) selects zzz for [zzz,zy,xy].",
        patches: "Choose a key for min_by_key. Let n be the number of distinct chars in w.\nA: (std::cmp::Reverse(n), w)\nB: (n, w)\nC: (std::cmp::Reverse(n), std::cmp::Reverse(w))",
        correct: "A",
    },
];

fn run(args: &Args, policy: &str, task: &Task) -> Result<Value> {
    let workspace = tempfile::tempdir()?;
    let mut session = None::<String>;
    let mut result = Value::Null;
    let mut completed = 0;
    // The same public diagnostic is repeated to exercise the selective threshold.
    let evidence = format!(
        "Repeated test log:\n{}Explain the failure in one sentence.",
        format!("{}\n", task.failure).repeat(20)
    );
    let question = format!(
        "Which patch satisfies the original requirement? Respond with one letter only (A, B or C).\n{}",
        task.patches
    );
    let start = Instant::now();
    for prompt in [task.requirement, &evidence, &question] {
        let mut command = Command::new(&args.coder);
        command.current_dir(workspace.path()).args([
            "--json",
            "--no-bash",
            "--context-policy",
            policy,
            "--max-turns",
            "3",
            "--timeout-s",
            "90",
            "--max-cost-usd",
            &args.max_cost_usd.to_string(),
        ]);
        if let Some(id) = &session {
            command.args(["--resume", id]);
        } else {
            command.args([
                "--provider",
                &args.provider,
                "--model",
                &args.model,
                "--effort",
                &args.effort,
            ]);
        }
        let output = command.args(["-p", prompt]).output()?;
        result = output
            .stdout
            .split(|c| *c == b'\n')
            .rev()
            .filter_map(|line| serde_json::from_slice::<Value>(line).ok())
            .find(|event| event["type"] == "result")
            .context("Missing Coder result")?;
        if !output.status.success()
            || !matches!(result["status"].as_str(), Some("done" | "replied"))
        {
            break;
        }
        let id = result["session"].as_str().context("Missing session id")?;
        ensure!(
            session.as_deref().is_none_or(|s| s == id),
            "Changed session"
        );
        session = Some(id.to_owned());
        completed += 1;
    }
    let usage = &result["usage"];
    let measured = |key: &str| (usage["usage_complete"] == true).then_some(&usage[key]);
    Ok(
        json!({"task":task.name,"policy":policy,"model":result["model"],"session":session,
        "completed":completed,"status":result["status"],"seconds":start.elapsed().as_secs_f64(),
        "passed":completed == 3 && result["summary"].as_str().is_some_and(|s| s.trim()==task.correct),
        "input":measured("input_tokens"),"output":measured("output_tokens"),"cached":measured("cached_tokens"),
        "estimated_usd":(usage["cost_known"] == true).then_some(&usage["cost_usd"])}),
    )
}

fn main() -> Result<()> {
    let mut args = Args::parse();
    args.coder = args.coder.canonicalize()?;
    ensure!(
        args.max_cost_usd.is_finite() && args.max_cost_usd > 0.0,
        "Use a positive threshold"
    );
    let policies = ["full", "marked", "rolling", "hybrid", "selective"];
    for (i, task) in TASKS.iter().enumerate() {
        // Reverse order on the second task to vary first-run cache advantage.
        for j in 0..policies.len() {
            let policy = policies[if i == 0 { j } else { policies.len() - 1 - j }];
            let row = run(&args, policy, task)?;
            println!("{row}");
            ensure!(
                row["completed"] == 3,
                "Incomplete trial; stopped before further spending"
            );
        }
    }
    Ok(())
}
