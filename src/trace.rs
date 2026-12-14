//! Keep model request bodies and outcomes outside editable session history.

// Rust guideline compliant 2026-08-12

use crate::{auth::Store, history, session::hex};
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    fs,
    path::{Path, PathBuf},
};

#[derive(clap::Args)]
pub(crate) struct Options {
    /// Session ID or prefix. Defaults to the latest session here.
    id: Option<String>,
    /// Read the trace beside a standalone run-session directory
    #[arg(long, conflicts_with = "id", value_name = "DIR")]
    task: Option<PathBuf>,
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

// Match Freehand's trace_dir. Keep removed context outside the editable
// task even when the task has no parent named "sessions".
fn run_folder(root: &Path) -> Result<Store> {
    let parent = root.parent().context("Missing run parent")?;
    let id = root.file_name().context("Missing run name")?;
    if parent.file_name().is_some_and(|name| name == "sessions") {
        let home = parent.parent().context("Missing session home")?;
        return folder(
            &Store(home.to_owned()),
            id.to_str().context("Invalid session ID")?,
        );
    }
    let mut name = std::ffi::OsString::from(".");
    name.push(id);
    name.push(".trace");
    let path = parent.join(name);
    ensure!(!path.is_symlink(), "Invalid task trace directory");
    Ok(Store(path))
}

fn hash(value: &Value) -> Result<String> {
    Ok(hex(&Sha256::digest(serde_json::to_vec(value)?)))
}

mod delta;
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
    let data = shared::read_blob(dir, name)?;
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
    let (dir, name, selector) = if let Some(task) = args.task {
        let root = task.canonicalize()?;
        ensure!(root.is_dir(), "Expected a task directory");
        (run_folder(&root)?, root.display().to_string(), "--task DIR")
    } else {
        let record = history::find(store, args.id.as_deref())?.context("No session here")?;
        (folder(store, &record.id)?, record.id, "ID")
    };
    let mut calls = Vec::new();
    for line in shared::lines(&dir, "calls.jsonl")? {
        let event: Value = serde_json::from_str(&line?)?;
        if event["kind"] == "request" {
            calls.push((event, None));
        } else if let Some((_, out)) = calls.last_mut() {
            *out = Some(event);
        }
    }
    // Earlier trace files have positional IDs. Mixed files retain the single
    // positional sequence so their two runs of request numbers never collide.
    let shared_only = calls.is_empty();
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
    let numbered = || {
        calls.iter().enumerate().map(|(i, (request, response))| {
            let n = if shared_only {
                // Reader validated the sequence. It can have gaps after an interrupted write.
                request["n"].as_u64().unwrap_or_default()
            } else {
                i as u64 + 1
            };
            (n, request, response.as_ref())
        })
    };
    if let Some(n) = args.request {
        let (_, entry, _) = numbered()
            .find(|(id, _, _)| *id == n as u64)
            .context("No such request")?;
        let body = body(entry)?;
        if let Some(path) = args.output {
            let parent = path
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or(Path::new("."));
            let mut file = tempfile::NamedTempFile::new_in(parent)?;
            serde_json::to_writer(file.as_file_mut(), &body)?;
            file.persist_noclobber(path).map_err(|e| e.error)?;
        } else {
            ui_println!("{body}");
        }
    } else if args.verify {
        let bad: Vec<_> = numbered()
            .filter(|(_, request, _)| body(request).is_err())
            .map(|(n, _, _)| n.to_string())
            .collect();
        ui_println!(
            "{} of {} requests rebuild exactly as sent",
            calls.len() - bad.len(),
            calls.len()
        );
        if !bad.is_empty() {
            ui_println!("Failed requests: {}", bad.join(", "));
            anyhow::bail!("Trace verification failed");
        }
    } else {
        let mut bytes = 0_u64;
        for entry in fs::read_dir(&dir.0)? {
            let metadata = entry?.metadata()?;
            if metadata.is_file() {
                bytes = bytes.saturating_add(metadata.len());
            }
        }
        let failed = numbered()
            .filter(|(_, _, out)| out.is_some_and(|o| o["ok"] == false))
            .count();
        ui_println!(
            "{} · {} requests ({failed} failed) · {} context edits · trace {:.1} MB",
            history::single_line(&name),
            calls.len(),
            reader.edits.len(),
            bytes as f64 / 1_000_000.0
        );
        ui_println!(
            "{:>4}  {:>4}  {:>5}  {:>4}  outcome",
            "#",
            "turn",
            "items",
            "new"
        );

        // Only show short identifiers from the trace. Raw provider errors may
        // contain private request data and must never appear in the listing.
        let label = |field: &Value| {
            field
                .as_str()
                .filter(|s| {
                    !s.is_empty()
                        && s.len() <= 64
                        && s.bytes()
                            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.'))
                })
                .map(str::to_owned)
        };
        let mut edits = reader
            .edits
            .iter()
            .map(|edit| {
                let turn = edit["turn"].as_u64().context("Invalid edit turn")?;
                Ok((turn, edit))
            })
            .collect::<Result<Vec<_>>>()?;
        edits.sort_by_key(|&(turn, _)| turn);
        let mut edits = edits.into_iter().peekable();
        let print_edit = |edit: &Value| {
            ui_println!(
                "      edit ({}): {} items removed, {} written, {} in the transcript after it",
                label(&edit["when"]).as_deref().unwrap_or("unknown"),
                edit["removed"].as_array().map_or(0, Vec::len),
                edit["added"].as_array().map_or(0, Vec::len),
                edit["after"].as_array().map_or(0, Vec::len)
            );
        };
        for (n, request, out) in numbered() {
            let turn = request["turn"].as_u64();
            // An edit in turn t first affects requests after t. Keep edits
            // with no subsequent request visible at the end of the trace.
            if let Some(t) = turn {
                while let Some((_, edit)) = edits.next_if(|&(key, _)| key < t) {
                    print_edit(edit);
                }
            }
            let status = match out {
                Some(response) if response["ok"] == true => {
                    let usage = &response["usage"];
                    let count = |key: &str, alt: &str| {
                        usage[key]
                            .as_u64()
                            .or_else(|| usage[alt].as_u64())
                            .map_or_else(|| "unknown".into(), history::grouped)
                    };
                    format!(
                        "ok · {} in, {} out",
                        count("input_tokens", "prompt_tokens"),
                        count("output_tokens", "completion_tokens")
                    )
                }
                Some(response) if response["ok"] == false => {
                    let reason = response["status"]
                        .as_u64()
                        .filter(|code| (100..=599).contains(code))
                        .map(|code| code.to_string())
                        .or_else(|| label(&response["error_type"]))
                        .unwrap_or_else(|| "no answer".into());
                    format!("failed: {reason}")
                }
                _ => "no outcome (cut short)".into(),
            };
            let items = request["items"]
                .as_u64()
                .unwrap_or_else(|| request["parts"].as_array().map_or(0, Vec::len) as u64);
            let added = request["add"]
                .as_array()
                .map_or_else(|| "-".into(), |a| a.len().to_string());
            let turn = turn.map_or_else(|| "-".into(), |t| t.to_string());
            ui_println!("{n:>4}  {turn:>4}  {items:>5}  {added:>4}  {status}");
        }
        for (_, edit) in edits {
            print_edit(edit);
        }
        ui_println!(
            "Use coder trace {selector} --request N to print a request or --verify to check them all."
        );
    }
    Ok(())
}
