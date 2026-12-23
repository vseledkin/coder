//! Run a second CLI against an occupied disposable task, while the HTTP
//! server holds the owner's request. A losing process may not write a
//! diagnostic inside the task or send a request of its own.

// Rust guideline compliant 2026-08-12

use super::Observation;
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::Duration,
};
use tiny_http::Server;
use wait_timeout::ChildExt;

type Snapshot = BTreeMap<PathBuf, Option<Vec<u8>>>;

fn capture(path: &Path, state: &mut Snapshot) -> Result<()> {
    for file in fs::read_dir(path)? {
        let file = file?;
        let kind = file.file_type()?;
        ensure!(kind.is_dir() || kind.is_file(), "unexpected task entry");
        let path = file.path();
        if kind.is_dir() {
            capture(&path, state)?;
            state.insert(path, None);
        } else {
            let bytes = fs::read(&path)?;
            state.insert(path, Some(bytes));
        }
    }
    Ok(())
}

pub(super) fn contend(cmd: &mut Command, task: &Path, server: &Server) -> Result<[u64; 4]> {
    let mut before = Snapshot::new();
    capture(task, &mut before)?;
    let mut loser = cmd.stdout(Stdio::piped()).stderr(Stdio::piped()).spawn()?;
    if !matches!(loser.wait_timeout(Duration::from_secs(5)), Ok(Some(_))) {
        let _ = loser.kill();
        let _ = loser.wait();
        anyhow::bail!("contender did not exit while owner was active");
    }
    let output = loser.wait_with_output()?;
    let exit = output.status.code().context("contender killed")?;
    ensure!(exit == 2, "lease contention returned {exit}, expected 2");
    let result: Value = serde_json::from_slice(&output.stdout)?;
    let busy = result["type"] == "result"
        && result["status"] == "error"
        && result["summary"]
            .as_str()
            .is_some_and(|s| s.contains("already in use"))
        && result.get("usage").is_none()
        && result.get("graph").is_none();
    ensure!(busy, "missing startup contention diagnostic");
    let mut after = Snapshot::new();
    capture(task, &mut after)?;
    let changed = before != after;
    let extra = server.try_recv()?.is_some();
    ensure!(
        !changed && !extra,
        "loser modified the task or sent a request"
    );
    Ok([exit as u64, busy.into(), changed.into(), extra.into()])
}

pub(super) fn row(owner: &Observation) -> Result<Vec<u64>> {
    let mut row = owner
        .contention
        .context("missing contention probe")?
        .to_vec();
    let resume = owner.resumed.as_deref().context("no lease transfer")?;
    row.extend([
        owner.usage["model_calls"]
            .as_u64()
            .context("no owner calls")?,
        resume.usage["model_calls"]
            .as_u64()
            .context("no resumed calls")?,
        resume.requests[0]["input"]
            .as_array()
            .context("missing resumed wire history")?
            .len() as u64,
    ]);
    Ok(row)
}
