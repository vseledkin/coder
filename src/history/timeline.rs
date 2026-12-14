//! Replay visible journal events across rewinds and older session formats.

// Rust guideline compliant 2026-08-12

use crate::{auth::Store, images};
use anyhow::Result;
use serde_json::{Value, json};
use std::{
    collections::HashMap,
    fs,
    io::{BufRead, BufReader},
};

pub(crate) fn kind(event: &Value) -> Option<&str> {
    event["kind"].as_str().or_else(|| event["type"].as_str())
}

/// Consume numbered attachments before applying rewinds to preserve their ownership.
pub(crate) fn timeline(dir: &Store) -> Result<Vec<Value>> {
    let mut entries = vec![];
    let folder = dir.0.join("images");
    let mut pictures = Vec::new();
    if !folder.is_symlink() && folder.is_dir() {
        for entry in fs::read_dir(&folder)? {
            let entry = entry?;
            let path = entry.path();
            if let Some(n) = path
                .file_stem()
                .and_then(|v| v.to_str())
                .and_then(|v| v.parse::<u64>().ok())
            {
                pictures.push((n, entry.file_name()));
            }
        }
        pictures.sort_unstable();
    }
    let mut pictures = pictures.into_iter();
    let mut offsets = vec![];
    let file = match fs::File::open(dir.0.join("log/journal.jsonl")) {
        Ok(file) => file,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(entries),
        Err(e) => return Err(e.into()),
    };
    for line in BufReader::new(file).lines() {
        let Ok(mut e) = serde_json::from_str::<Value>(&line?) else {
            continue;
        };
        match kind(&e) {
            Some("rewind") => {
                if let Some(n) = e["users"].as_u64().map(|n| n as usize)
                    && let Some(&at) = offsets.get(n)
                {
                    entries.truncate(at);
                    offsets.truncate(n);
                }
            }
            Some("user") if e["context_only"] != true => {
                if e["queued"] != true {
                    offsets.push(entries.len());
                }
                // Freehand records counts instead of filenames. Consume the original
                // sequence before rewinding so discarded images cannot move forward.
                let count = e["images"].as_u64().unwrap_or(0);
                let mut names = Vec::new();
                for (_, name) in pictures
                    .by_ref()
                    .take(usize::try_from(count).unwrap_or(usize::MAX))
                {
                    if let Some(name) = name.to_str() {
                        names.push(name.to_owned());
                    }
                }
                if !e["pictures"].is_array() {
                    e["pictures"] = json!(names);
                }
                entries.push(e);
            }
            Some(
                "assistant" | "user" | "tool_call" | "tool_result" | "tool_start" | "tool_end"
                | "thought" | "reasoning" | "interrupt" | "finish" | "transcript_edit"
                | "compaction" | "compaction_failed" | "turn_end" | "refusal" | "changes",
            ) => entries.push(e),
            _ => (),
        }
    }

    restore_legacy(dir, &mut entries);
    Ok(entries)
}

/// Read only raster attachments from the session's own images directory.
pub(crate) fn pictures<'a>(
    dir: &'a Store,
    event: &'a Value,
    limit: u64,
) -> impl Iterator<Item = (&'static str, Vec<u8>)> + 'a {
    let folder = dir.0.join("images");
    event["pictures"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(move |name| {
            let name = name.as_str()?;
            if folder.is_symlink() || name.contains('/') {
                return None;
            }
            let path = folder.join(name);
            if path.is_symlink() {
                return None;
            }
            let bytes = images::read(&path, limit).ok()?;
            Some((images::format(&bytes)?.0, bytes))
        })
}

// Pre-0.1 Freehand clipped assistant text by Unicode characters and arguments
// by bytes of the ASCII-escaped JSON produced by Python's json.dumps.
const TEXT_CUT: usize = 4_000;
const ARGS_CUT: usize = 3_000;

fn clipped(event: &Value) -> Option<&'static str> {
    if event.get("type").is_some() {
        return None;
    }
    match kind(event)? {
        "assistant" if event["text"].as_str()?.chars().take(TEXT_CUT + 1).count() == TEXT_CUT => {
            Some("text")
        }
        "tool_call" if event["args"].as_str()?.len() == ARGS_CUT => Some("args"),
        _ => None,
    }
}

fn restore_legacy(dir: &Store, entries: &mut [Value]) {
    if !entries.iter().any(|e| clipped(e).is_some()) {
        return;
    }
    let Ok(data) = dir.read::<Value>("transcript.json", Value::Null) else {
        return;
    };
    let mut known = HashMap::new();
    for item in data
        .get("items")
        .unwrap_or(&data)
        .as_array()
        .into_iter()
        .flatten()
    {
        if item["role"] == "assistant" {
            let text: String = item["content"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(|part| part["text"].as_str())
                .collect();
            if let Some((at, _)) = text.char_indices().nth(TEXT_CUT) {
                known.insert(("text", text[..at].to_owned()), Value::String(text));
            }
        }
        if let Some(raw) = item["arguments"].as_str()
            && let Ok(args @ Value::Object(_)) = serde_json::from_str(raw)
            && let Ok(bytes) = crate::trace::wire::bytes(&args)
            && bytes.len() > ARGS_CUT
        {
            let prefix = String::from_utf8_lossy(&bytes[..ARGS_CUT]).into_owned();
            known.insert(("args", prefix), args);
        }
    }
    for event in entries {
        if let Some(key) = clipped(event)
            && let Some(value) =
                known.get(&(key, event[key].as_str().unwrap_or_default().to_owned()))
        {
            event[key] = value.clone();
        }
    }
}
