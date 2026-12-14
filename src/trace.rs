//! Keep model request bodies and outcomes outside editable session history.

// Rust guideline compliant 2026-08-12

use crate::{auth::Store, history, session::hex};
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{fs, os::unix::fs::OpenOptionsExt, path::PathBuf};

#[derive(clap::Args)]
pub(crate) struct Options {
    /// Session ID or prefix. Defaults to the latest session here.
    id: Option<String>,
    #[arg(long, conflicts_with = "verify")]
    request: Option<usize>,
    #[arg(long)]
    verify: bool,
    #[arg(short, long, requires = "request")]
    output: Option<PathBuf>,
}

fn folder(store: &Store, id: &str) -> Result<Store> {
    let root = store.0.join("trace");
    let path = root.join(id);
    ensure!(
        !root.is_symlink() && !path.is_symlink(),
        "Invalid trace directory"
    );
    Ok(Store(path))
}

fn hash(value: &Value) -> Result<String> {
    Ok(hex(&Sha256::digest(serde_json::to_vec(value)?)))
}

mod shared;
pub(crate) mod wire;
pub(crate) use shared::Trace;

// Read traces created before the shared JSONL format.
fn read(dir: &Store, key: &Value) -> Result<Value> {
    let name = key.as_str().context("Missing trace hash")?;
    ensure!(
        name.len() == 64
            && name.bytes().all(|c| c.is_ascii_hexdigit())
            && !dir.0.join(name).is_symlink(),
        "Invalid trace hash"
    );
    let data = fs::read(dir.0.join(name))?;
    let data = data.strip_suffix(b"\n").unwrap_or(&data);
    ensure!(
        hex(&Sha256::digest(data)) == name,
        "Trace data failed verification"
    );
    Ok(serde_json::from_slice(data)?)
}

fn rebuild(dir: &Store, event: &Value) -> Result<Value> {
    let mut frame = read(dir, &event["frame"])?;
    if let Some(key) = event["key"].as_str() {
        let items = event["parts"]
            .as_array()
            .context("Missing trace items")?
            .iter()
            .map(|p| read(dir, p))
            .collect::<Result<Vec<_>>>()?;
        ensure!(
            frame.get(key).is_some_and(Value::is_array),
            "Missing input array"
        );
        frame[key] = Value::Array(items);
    }
    ensure!(hash(&frame)? == event["sha"], "Request hash mismatch");
    Ok(frame)
}

pub(crate) fn show(store: &Store, args: Options) -> Result<()> {
    let record = history::find(store, args.id.as_deref())?.context("No session here")?;
    let dir = folder(store, &record.id)?;
    let mut calls = Vec::new();
    for line in shared::lines(&dir, "calls.jsonl")? {
        let event: Value = serde_json::from_str(&line?)?;
        if event["kind"] == "request" {
            calls.push((event, None));
        } else if let Some((_, out)) = calls.last_mut() {
            *out = Some(event);
        }
    }
    let mut reader = shared::Reader::default();
    reader.load(&dir, &mut calls, args.verify || args.request.is_some())?;
    let body = |event: &Value| {
        if event.get("keep").is_some() {
            reader.rebuild(event)
        } else {
            rebuild(&dir, event)
        }
    };
    ensure!(!calls.is_empty(), "Empty trace");
    if let Some(n) = args.request {
        let (entry, _) = n
            .checked_sub(1)
            .and_then(|i| calls.get(i))
            .context("No such request")?;
        let body = body(entry)?;
        if let Some(path) = args.output {
            let mut file = fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .mode(0o600)
                .open(path)?;
            serde_json::to_writer(&mut file, &body)?;
        } else {
            ui_println!("{body}");
        }
    } else if args.verify {
        for (index, (event, _)) in calls.iter().enumerate() {
            body(event).with_context(|| format!("Request {} failed verification", index + 1))?;
        }
        ui_println!(
            "{} of {} requests rebuild exactly as sent",
            calls.len(),
            calls.len()
        );
    } else {
        let failed = calls
            .iter()
            .filter(|(_, v)| v.as_ref().is_some_and(|v| v["ok"] == false))
            .count();
        ui_println!(
            "{} · {} requests ({failed} failed) · {} context edits",
            record.id,
            calls.len(),
            reader.edits.len()
        );
        for edit in &reader.edits {
            ui_println!(
                "turn {} · edit ({}) · {} items removed · {} written",
                edit["turn"],
                edit["when"].as_str().unwrap_or("unknown"),
                edit["removed"].as_array().map_or(0, Vec::len),
                edit["added"].as_array().map_or(0, Vec::len)
            );
        }
        for (i, (request, out)) in calls.iter().enumerate() {
            let status = match out.as_ref().and_then(|o| o["ok"].as_bool()) {
                Some(true) => {
                    let usage = &out.as_ref().context("Missing response")?["usage"];
                    let count = |key: &str, alt: &str| {
                        let n = usage[key]
                            .as_u64()
                            .or_else(|| usage[alt].as_u64())
                            .unwrap_or_default();
                        let digits = n.to_string();
                        let mut text = String::new();
                        for (i, digit) in digits.chars().enumerate() {
                            if i > 0 && (digits.len() - i).is_multiple_of(3) {
                                text.push(',');
                            }
                            text.push(digit);
                        }
                        text
                    };
                    format!(
                        "ok · {} in · {} out",
                        count("input_tokens", "prompt_tokens"),
                        count("output_tokens", "completion_tokens")
                    )
                }
                Some(false) => "failed".into(),
                None => "unfinished".into(),
            };
            ui_println!(
                "{} · {} items · {status}",
                i + 1,
                request["items"]
                    .as_u64()
                    .unwrap_or_else(|| request["parts"].as_array().map_or(0, Vec::len) as u64)
            );
        }
    }
    Ok(())
}
