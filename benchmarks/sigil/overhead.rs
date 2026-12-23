//! Measure offline Full graph loading and preloaded execution separately.
//!
//! Each iteration loads once and runs all six scripts on the same reference
//! program. Neither phase measures a native baseline or a whole CLI process.

// Rust guideline compliant 2026-08-12

use anyhow::{Context, Result, bail, ensure};
use nix::sys::{
    resource::{UsageWho, getrusage},
    time::TimeValLike,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sigil_lang::load;
use sigil_runtime::{Input, Script, execute};
use std::{hint::black_box, time::Instant};

// (SigilReplay.status, calls) in SigilFull.scenarios order.
const CASES: [(u64, u64); 6] = [(0, 1), (1, 3), (0, 3), (2, 2), (1, 3), (0, 6)];
const BATCHES: usize = 7;
// Limit retained programs and reports independently of the requested batch size.
const WINDOW: usize = 16;
const MAX_ITERATIONS: usize = 100;

fn prepare(script: &Value) -> Result<(Input, Script)> {
    Ok((Input::Prompt("test".into()), Script::deserialize(script)?))
}

fn row(report: &Value, script: &Value, case: usize) -> Result<[u64; 5]> {
    let status = match report["exit"].as_str() {
        Some("success") if report["output"] == json!({"answer":"answer"}) => 0,
        Some("EmptyReply") if report.get("output").is_none() => 1,
        Some("TurnLimit") if report.get("output").is_none() => 2,
        _ => bail!("unexpected Full exit or output in case {case}"),
    };
    let [_, calls, _, _] = super::trace(report, status)?;
    ensure!((status, calls) == CASES[case], "wrong Full case {case}");
    let visits = report["visits"].as_array().context("missing visits")?;
    let sent = report["summary"]["sent"]
        .as_u64()
        .context("missing sends")?;
    let progress = visits
        .iter()
        .filter(|v| v["agent"] == "Coder" && v["site"] == "progress" && v["outcome"] == "ready")
        .count() as u64;
    ensure!(
        progress == calls && sent == 0,
        "unexpected Full probe trace"
    );

    // Follow coder.sgl, including the nested CompactContext.measure visit.
    // A cutoff finalizes its view; an empty reply returns directly to turn.
    let mut sites = vec!["open"];
    let replies = script["replies"].as_array().context("missing replies")?;
    for reply in replies.iter().take(CASES[case].1 as usize) {
        sites.extend([
            "turn", "edit", "budget", "drain", "gate", "auto", "measure", "recheck", "progress",
            "context", "fit", "ask", "prior", "decode", "accept", "classify", "finish",
        ]);
        match reply.as_str() {
            Some("cutoff") => sites.push("tail"),
            Some("answer") => sites.extend(["final", "queue"]),
            Some("empty") => {}
            _ => bail!("unexpected Full reply"),
        }
    }
    if status == 2 {
        sites.push("turn"); // Exhausted BeginTurn, no request.
    }
    ensure!(
        visits.len() == sites.len() && visits.iter().zip(sites).all(|(v, site)| v["site"] == site),
        "unexpected graph path in case {case}"
    );
    Ok([status, calls, visits.len() as u64, progress, sent])
}

fn cpu_us() -> Result<i64> {
    let usage = getrusage(UsageWho::RUSAGE_SELF)?;
    Ok(usage.user_time().num_microseconds() + usage.system_time().num_microseconds())
}

fn peak_rss_bytes() -> Result<u64> {
    let rss = u64::try_from(getrusage(UsageWho::RUSAGE_SELF)?.max_rss())?;
    // Darwin reports bytes; Linux reports KiB.
    if !cfg!(target_os = "macos") {
        rss.checked_mul(1024).context("peak RSS overflow")
    } else {
        Ok(rss)
    }
}

#[derive(Default, Serialize)]
struct Sample {
    wall_ns: u128,
    cpu_us: i64,
}

impl Sample {
    fn record(&mut self, run: impl FnOnce()) -> Result<()> {
        let cpu = cpu_us()?;
        let start = Instant::now();
        run();
        self.wall_ns += start.elapsed().as_nanos();
        self.cpu_us += cpu_us()? - cpu;
        Ok(())
    }
}

/// Return trace projections, raw batch totals and the process RSS high-water mark.
///
/// # Errors
/// Rejects invalid fixtures, inconsistent results and unavailable resource data.
pub(super) fn measure(source: &str, scripts: &[Value], iterations: usize) -> Result<Value> {
    ensure!(scripts.len() == CASES.len(), "expected six Full scripts");
    ensure!(
        (1..=MAX_ITERATIONS).contains(&iterations),
        "expected 1..={MAX_ITERATIONS} iterations per batch"
    );

    // One untimed warmup supplies the complete reference values for both phases.
    let program = load(source)?;
    ensure!(
        program
            .agents()
            .get("Coder")
            .and_then(|agent| agent.nodes.get("progress"))
            .is_some_and(|node| node.kind == "BeforeRequest"),
        "expected Coder.progress to be BeforeRequest"
    );
    let reference = serde_json::to_vec(&program)?;
    let mut rows = Vec::with_capacity(scripts.len());
    let mut expected = Vec::with_capacity(scripts.len());
    for (case, script) in scripts.iter().enumerate() {
        let (input, config) = prepare(script)?;
        let report = execute(&program, Some("Coder"), input, config);
        rows.push(row(&serde_json::to_value(&report)?, script, case)?);
        expected.push(serde_json::to_vec(&report)?);
    }

    let mut loads = Vec::with_capacity(BATCHES);
    let mut executions = Vec::with_capacity(BATCHES);
    for _ in 0..BATCHES {
        let mut loading = Sample::default();
        let mut execution = Sample::default();
        for offset in (0..iterations).step_by(WINDOW) {
            let n = WINDOW.min(iterations - offset);
            let mut programs = Vec::with_capacity(n);
            loading.record(|| {
                for _ in 0..n {
                    programs.push(black_box(load(black_box(source))));
                }
            })?;
            for loaded in programs {
                ensure!(serde_json::to_vec(&loaded?)? == reference, "load changed");
            }

            // execute takes ownership. Prepare all inputs and reserve output
            // storage before starting either clock; compare and drop after.
            let count = n * scripts.len();
            let mut inputs = Vec::with_capacity(count);
            for script in scripts.iter().cycle().take(count) {
                inputs.push(prepare(script)?);
            }
            let mut reports = Vec::with_capacity(count);
            execution.record(|| {
                for (input, config) in inputs.drain(..) {
                    reports.push(black_box(execute(
                        black_box(&program),
                        Some("Coder"),
                        input,
                        config,
                    )));
                }
            })?;
            for (report, original) in reports.iter().zip(expected.iter().cycle()) {
                ensure!(
                    serde_json::to_vec(report)? == *original,
                    "execution changed"
                );
            }
        }
        loads.push(loading);
        executions.push(execution);
    }
    Ok(json!({
        "rows": rows,
        "warmup_iterations": 1,
        "batches": BATCHES,
        "loads_per_batch": iterations,
        "executions_per_batch": iterations * scripts.len(),
        "load": loads,
        "execute": executions,
        "self_peak_rss_bytes": peak_rss_bytes()?,
    }))
}
