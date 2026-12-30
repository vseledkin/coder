//! Measure already matched Full scenarios, not a synthetic replacement for native Full.
//! Keep the scripted interpreter in a fresh process with no HTTP server threads.

// Rust guideline compliant 2026-08-12

use super::{Mode, Observation, child, exercise_with};
use anyhow::{Context, Result, ensure};
use nix::sys::{
    resource::{UsageWho, getrusage},
    time::TimeValLike,
};
use serde_json::{Value, json};
use std::{
    env,
    path::Path,
    time::{Duration, Instant},
};

// Only the timed runs know how many replies to expect from the preceding
// comparison. Stop the exit poll immediately after serving the last one.
pub(super) struct Sample {
    pub(super) expected: usize,
    pub(super) service: Duration,
    wall: Duration,
    cpu_us: i64,
}

fn child_cpu() -> Result<i64> {
    // Each interval includes exactly one reaped CLI child. Do not difference
    // max_rss: RUSAGE_CHILDREN reports a high-water mark, not a running sum.
    let usage = getrusage(UsageWho::RUSAGE_CHILDREN)?;
    Ok(usage.user_time().num_microseconds() + usage.system_time().num_microseconds())
}

impl Sample {
    pub(super) fn start(&mut self) -> Result<Instant> {
        self.cpu_us = child_cpu()?;
        Ok(Instant::now())
    }

    pub(super) fn finish(&mut self, start: Instant) -> Result<()> {
        self.wall = start.elapsed();
        self.cpu_us = child_cpu()? - self.cpu_us;
        ensure!(
            self.cpu_us >= 0 && self.service <= self.wall,
            "invalid process clock"
        );
        Ok(())
    }
}

fn sample(bin: &Path, mode: Mode<'_>, script: &Value, reference: &Observation) -> Result<Value> {
    let mut sample = Sample {
        expected: reference.requests.len(),
        service: Duration::ZERO,
        wall: Duration::ZERO,
        cpu_us: 0,
    };
    let actual = exercise_with(bin, mode, script, Some(&mut sample))?;
    reference.compare(&actual).context("timed CLI diverged")?;
    Ok(
        json!({"wall_ns":sample.wall.as_nanos(), "cpu_us":sample.cpu_us,
              "fixture_service_ns":sample.service.as_nanos()}),
    )
}

pub(super) fn report(
    bin: &Path,
    program: &Path,
    scripts: &[Value],
    references: &[Observation],
    digest: &str,
    timed: bool,
) -> Result<Value> {
    // Use a fresh process so that neither previous fixture allocations nor
    // their background server work contributes to the scripted measurements.
    let root = tempfile::tempdir()?;
    let output = child(&env::current_exe()?, root.path())
        .arg("--coder")
        .arg(bin)
        .arg("--program")
        .arg(program)
        .arg("--scripted-batch")
        .arg(if timed { "100" } else { "1" })
        .output()?;
    ensure!(output.status.success(), "scripted benchmark failed");
    let scripted: Value = serde_json::from_slice(&output.stdout)?;
    let rows = scripted["rows"]
        .as_array()
        .context("missing scripted rows")?;
    ensure!(
        rows.len() == scripts.len() && references.len() == rows.len(),
        "missing case"
    );
    let mut cases = Vec::new();
    for ((script, reference), row) in scripts.iter().zip(references).zip(rows) {
        ensure!(
            row[0] == reference.status && row[1] == reference.requests.len(),
            "scripted measurement diverged"
        );
        if timed {
            let mut pairs = Vec::new();
            // Repeat each order equally often. The earlier matching runs warmed both paths.
            for i in 0..6 {
                let full = || sample(bin, Mode::Full, script, reference);
                let graph = || sample(bin, Mode::Graph(program), script, reference);
                let (first, native, interpreted) = if i % 2 == 0 {
                    ("full", full()?, graph()?)
                } else {
                    let interpreted = graph()?;
                    ("graph", full()?, interpreted)
                };
                pairs.push(json!({"first":first, "full":native, "graph":interpreted}));
            }
            // The CLI retains a numeric placeholder for unknown cost. Do not
            // expose it as a measured zero to downstream analysis.
            let mut usage = reference.usage.clone();
            if usage["cost_known"] != true {
                usage["cost_usd"] = Value::Null;
            }
            cases.push(json!({"script":script, "usage":usage, "pairs":pairs}));
        }
    }
    Ok(
        json!({"version":1, "graph_sha256":digest, "os":env::consts::OS, "arch":env::consts::ARCH,
              "driver_debug_assertions":cfg!(debug_assertions), "scripted":scripted, "loopback":cases}),
    )
}
