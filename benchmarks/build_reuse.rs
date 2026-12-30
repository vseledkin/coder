//! Measure local compilation reuse with fresh targets and a disposable MBX store.
//!
//! Run `make mbx-benchmark` in a trusted checkout. Each pair models two agents
//! compiling concurrently, not inference. The harness itself is outside the timer.

// Rust guideline compliant 2026-08-12

use anyhow::{Context, Result, ensure};
use chrono::Utc;
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::{
    fs::{self, File},
    io::Write,
    os::unix::fs::PermissionsExt,
    path::Path,
    process::Command,
    thread,
    time::Instant,
};
use uuid::Uuid;

const BUILD: &[&str] = &[
    "build",
    "--frozen",
    "--bin",
    "coder",
    "--example",
    "trajectory",
];

// Whitelist numeric counters. Never publish raw MBX reports or compiler output.
#[derive(Deserialize, Serialize)]
struct Counters {
    hits: u64,
    misses: u64,
    downloaded_bytes: u64,
    uploaded_bytes: u64,
    divergences: u64,
}

impl Counters {
    fn local(&self) -> bool {
        self.downloaded_bytes == 0 && self.uploaded_bytes == 0 && self.divergences == 0
    }

    fn demonstrated(&self, succeeded: bool) -> bool {
        succeeded && self.hits > 0 && self.local()
    }
}

#[derive(Serialize)]
struct Build {
    succeeded: bool,
    elapsed_ms: u128,
    cache: Option<Counters>,
}

fn build(root: &Path, label: &str, index: usize, accelerated: bool) -> Result<Build> {
    let target = root.join(format!("{label}-{index}"));
    fs::create_dir(&target)?;
    let report = target.join("mbx.json");
    let mut command = if accelerated {
        let mut cmd = Command::new("./scripts/mbx-cargo");
        cmd.env("MBX_STATS_REPORT", &report)
            .env("MBX_CACHE_DIR", root.join("store"));
        cmd
    } else {
        let mut cmd = Command::new(env!("CARGO"));
        cmd.env("MBX_DISABLE", "1");
        cmd
    };
    // A standalone harness lacks the rustup environment inherited from `cargo run`.
    // Resolve rustc before Cargo switches into dependencies with their own pins.
    let compiler = Path::new(env!("CARGO")).with_file_name("rustc");
    ensure!(
        compiler.is_file(),
        "Expected rustc next to the active Cargo binary"
    );
    let start = Instant::now();
    let status = command
        .env("RUSTC", compiler)
        .args(BUILD)
        .env("CARGO_TARGET_DIR", &target)
        .env("CARGO_BUILD_BUILD_DIR", &target)
        .env_remove("CARGO_MAKEFLAGS")
        .env_remove("MAKEFLAGS")
        .status()?;
    let elapsed_ms = start.elapsed().as_millis();
    let cache = if accelerated && report.try_exists()? {
        Some(serde_json::from_reader(File::open(report)?)?)
    } else {
        None
    };
    Ok(Build {
        succeeded: status.success()
            && target.join("debug/coder").is_file()
            && target.join("debug/examples/trajectory").is_file(),
        elapsed_ms,
        cache,
    })
}

// MBX stores read-only build-script output directories. Only change directories
// in our private scratch tree, never linked files or symlink destinations.
fn writable_dirs(root: &Path) -> Result<()> {
    for entry in fs::read_dir(root)? {
        let entry = entry?;
        if entry.file_type()?.is_dir() {
            let path = entry.path();
            fs::set_permissions(&path, fs::Permissions::from_mode(0o700))?;
            writable_dirs(&path)?;
        }
    }
    Ok(())
}

// Only record a numeric release, not arbitrary paths or toolchain diagnostics.
fn version(tool: &str) -> Result<String> {
    let output = Command::new(tool).arg("--version").output()?;
    let text = std::str::from_utf8(&output.stdout)?;
    let release = text
        .split_whitespace()
        .nth(1)
        .context("Missing tool version")?;
    ensure!(
        output.status.success()
            && release.split('.').count() == 3
            && release.split('.').all(|s| s.parse::<u32>().is_ok()),
        "Expected a stable numeric release for {tool}"
    );
    Ok(release.to_owned())
}

fn main() -> Result<()> {
    let tools = json!({"cargo":version(env!("CARGO"))?,"rustc":version("rustc")?,
        "mbx":version("mbx")?,"os":std::env::consts::OS,"arch":std::env::consts::ARCH});
    ensure!(
        version("cargo")? == tools["cargo"],
        "Cargo version mismatch"
    );
    let scratch = tempfile::tempdir()?;
    let root = scratch.path();
    let id = format!(
        "{}-{}",
        Utc::now().format("%Y%m%dT%H%M%S%3fZ"),
        Uuid::new_v4()
    );
    let dir = Path::new("benchmarks/experiments").join(id);
    fs::create_dir(&dir)?;
    eprintln!("Build experiment: {}", dir.display());
    let mut journal = File::create_new(dir.join("journal.jsonl"))?;
    let mut log = |event: &str, value: &serde_json::Value| -> Result<()> {
        writeln!(
            journal,
            "{}",
            json!({"utc":Utc::now().to_rfc3339(),"event":event,"data":value})
        )?;
        journal.sync_all()?;
        Ok(())
    };
    let mut rows = Vec::new();
    let trial = (|| -> Result<()> {
        for (label, workers, accelerated, warm) in [
            ("cargo", 1, false, false),
            ("cold", 1, true, false),
            ("warm", 1, true, true),
            ("cargo_pair", 2, false, false),
            ("warm_pair", 2, true, true),
        ] {
            log("started", &json!({"phase":label,"workers":workers}))?;
            let start = Instant::now();
            let builds = thread::scope(|scope| {
                let handles: Vec<_> = (0..workers)
                    .map(|index| scope.spawn(move || build(root, label, index, accelerated)))
                    .collect();
                handles
                    .into_iter()
                    .map(|h| {
                        h.join()
                            .map_err(|_| anyhow::anyhow!("Build worker panicked"))?
                    })
                    .collect::<Result<Vec<_>>>()
            })?;
            let wall_ms = start.elapsed().as_millis();
            let valid = builds.iter().all(|b| {
                b.succeeded
                    && (!accelerated
                        || b.cache.as_ref().is_some_and(|c| {
                            if warm {
                                c.demonstrated(b.succeeded)
                            } else {
                                c.local()
                            }
                        }))
            });
            let row = json!({"phase":label,"wall_ms":wall_ms,"workers":builds,"valid":valid});
            log("measured", &row)?;
            println!("{row}");
            rows.push(row);
            ensure!(valid, "{label}: build or local cache evidence check failed");
        }
        Ok(())
    })();
    let mut report = File::create_new(dir.join("results.json"))?;
    serde_json::to_writer_pretty(
        &mut report,
        &json!({"schema":"build-reuse-v1","tools":tools,"build":BUILD,"complete":trial.is_ok(),"phases":rows}),
    )?;
    writeln!(report)?;
    report.sync_all()?;
    log(
        if trial.is_ok() { "complete" } else { "failed" },
        &json!({}),
    )?;
    writable_dirs(root)?;
    scratch.close().context("Remove private build scratch")?;
    log("scratch_removed", &json!({}))?;
    trial
}

#[test]
fn local_reuse_receipt() -> Result<()> {
    let mut rows = Vec::new();
    for ok in [false, true] {
        for hits in [0, 1, 350] {
            for bytes in [0, 1] {
                for divergences in [0, 1] {
                    let mut c = Counters {
                        hits,
                        misses: 0,
                        downloaded_bytes: bytes,
                        uploaded_bytes: 0,
                        divergences,
                    };
                    let reuse = c.demonstrated(ok);
                    std::mem::swap(&mut c.downloaded_bytes, &mut c.uploaded_bytes);
                    assert_eq!(reuse, c.demonstrated(ok));
                    rows.push([u64::from(ok), hits, bytes, divergences, u64::from(reuse)]);
                }
            }
        }
    }
    assert_eq!(rows.iter().filter(|r| r[4] == 1).count(), 2);
    if let Some(dir) = std::env::var_os("CODER_TEST_RECEIPTS") {
        serde_json::to_writer(
            File::create_new(Path::new(&dir).join("buildReuse.json"))?,
            &rows,
        )?;
    }
    Ok(())
}

// Exercise the real adapter without needing MBX on CI or using a shared cache.
#[test]
fn adapter_is_local_and_nonrecursive() -> Result<()> {
    let bin = tempfile::tempdir()?;
    let invoke = || {
        let mut cmd = Command::new("./scripts/mbx-cargo");
        cmd.env_clear()
            .env("PATH", bin.path())
            .env("CARGO", "./scripts/mbx-cargo")
            .env("MBX_BUILD_SERVERS", "unexpected")
            .env("MBX_REMOTE_URL", "https://invalid.test")
            .args(["literal argument", "--locked"]);
        cmd
    };
    assert_eq!(invoke().output()?.status.code(), Some(127));
    let executable = bin.path().join("mbx");
    fs::write(
        &executable,
        r#"#!/bin/sh
set -eu
test "${CARGO+x}" != x
test "$MBX_TARGET_VIEWS:$MBX_GC_AUTO:$MBX_RESTORE_HARDLINK:$MBX_SCHEDULER_TESTS" = '0:0:0:0'
test -z "$MBX_REMOTE_URL$MBX_BUILD_SERVERS"
test "$#" = 2
test "$1" = 'literal argument'
test "$2" = '--locked'
exit 35
"#,
    )?;
    fs::set_permissions(executable, fs::Permissions::from_mode(0o700))?;
    // A distinctive failure must propagate from the wrapped tool, not become success.
    assert_eq!(invoke().output()?.status.code(), Some(35));
    for wrapper in [
        "RUSTC_WRAPPER",
        "RUSTC_WORKSPACE_WRAPPER",
        "CARGO_BUILD_RUSTC_WRAPPER",
        "CARGO_BUILD_RUSTC_WORKSPACE_WRAPPER",
    ] {
        assert_eq!(
            invoke().env(wrapper, "existing").output()?.status.code(),
            Some(2)
        );
    }
    Ok(())
}
