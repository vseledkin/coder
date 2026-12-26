//! Run each turn with a private cwd and a cancellable pipe to the host.

// Rust guideline compliant 2026-08-12

use super::{Cli, Event, Store, SyncSender, ledger::Job};
use anyhow::{Context, Result};
use serde_json::{Value, json};
use std::io::{BufRead, BufReader, Read, Write};
use std::process::{ChildStdin, Command, Stdio};
use std::{env, thread};

pub(super) fn spawn(
    job: &Job,
    cli: &Cli,
    home: &Store,
    events: SyncSender<Event>,
) -> Result<ChildStdin> {
    // Re-exec Coder with explicit Mac-side settings only. No phone input in argv.
    let mut cmd = Command::new(env::current_exe()?);
    for (flag, value) in [
        ("--provider", &cli.provider),
        ("--api-base", &cli.api_base),
        ("--api-key-env", &cli.api_key_env),
        ("--model", &cli.model),
        ("--effort", &cli.effort),
        ("--auth", &cli.auth),
    ] {
        if let Some(value) = value {
            cmd.arg(flag).arg(value);
        }
    }
    if let Some(max) = cli.max_turns {
        cmd.arg("--max-turns").arg(max.to_string());
    }
    if let Some(cost) = cli.max_cost_usd {
        cmd.arg("--max-cost-usd").arg(cost.to_string());
    }
    if let Some(timeout) = cli.timeout_s {
        cmd.arg("--timeout-s").arg(timeout.to_string());
    }
    cmd.args(["serve", "--worker"]);
    if job.bash {
        cmd.arg("--allow-bash");
    }
    let folder = &job.session.folder;
    let mut child = cmd
        .current_dir(&folder.path)
        .env("CODER_HOME", &home.0)
        .env("PWD", &folder.path)
        .env_remove("CODER_SESSION")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()?;
    let mut input = child.stdin.take().context("Worker input unavailable")?;
    let output = child.stdout.take().context("Worker output unavailable")?;
    let id = job.id.clone();
    thread::spawn(move || {
        let mut reader = BufReader::new(output);
        let mut result = None;
        loop {
            // Bound even a buggy local worker; the host separately caps phone frames.
            let mut bytes = Vec::new();
            if reader
                .by_ref()
                .take(8 * 1024 * 1024)
                .read_until(b'\n', &mut bytes)
                .is_err()
                || bytes.last() != Some(&b'\n')
            {
                break;
            }
            let Ok(event) = serde_json::from_slice::<Value>(&bytes) else {
                break;
            };
            match event["type"].as_str() {
                Some("progress") => {
                    if events.send(Event::Update(id.clone(), event)).is_err() {
                        break;
                    }
                }
                Some("done" | "failed" | "stopped") => {
                    result = Some(event);
                    break;
                }
                _ => break,
            }
        }
        drop(reader);
        if result.is_none() {
            let _ = child.kill();
        }
        let status = child.wait();
        let reply = result
            .filter(|_| status.is_ok_and(|s| s.success()))
            .unwrap_or_else(
                || json!({"type":"interrupted","activity":"Check the Mac before continuing"}),
            );
        let _ = events.send(Event::Update(id, reply));
    });
    let request = json!({"session":job.session.id,"job":job.id,"text":job.text,"title":job.session.title,"dev":folder.dev,"ino":folder.ino});
    writeln!(input, "{request}")?;
    Ok(input)
}
