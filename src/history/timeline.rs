//! Replay visible journal events across rewinds and older session formats.

// Rust guideline compliant 2026-08-12

use super::playback;
use crate::{auth::Store, images};
use anyhow::Result;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, HashMap},
    fs,
    io::{BufRead, BufReader, Read},
};

pub(crate) fn kind(event: &Value) -> Option<&str> {
    event["kind"].as_str().or_else(|| event["type"].as_str())
}

// Both writers run a batch serially. Older Freehand rows omit IDs and
// some results omit the tool name. A malformed ID is never anonymous.
fn paired(call: &Value, result: &Value) -> bool {
    fn name(v: &Value) -> Option<&Value> {
        v.get("tool").or_else(|| v.get("name"))
    }
    if [call, result].iter().any(|v| {
        let id = &v["call_id"];
        (!id.is_null() && id.as_str().is_none_or(str::is_empty))
            || name(v).is_some_and(|s| !s.is_null() && s.as_str().is_none_or(str::is_empty))
    }) {
        return false;
    }
    playback::accepts(
        call["call_id"].as_str(),
        result["call_id"].as_str(),
        name(call).and_then(Value::as_str).unwrap_or("bash"),
        name(result).and_then(Value::as_str),
    )
}

/// Consume numbered attachments before applying rewinds to preserve their ownership.
pub(crate) fn timeline(dir: &Store) -> Result<Vec<Value>> {
    let mut entries = vec![];
    let folder = dir.0.join("images");
    let mut pictures = BTreeMap::new();
    if !folder.is_symlink() && folder.is_dir() {
        for entry in fs::read_dir(&folder)? {
            let entry = entry?;
            let path = entry.path();
            if let Some(n) = images::storage::number(&path)
                && entry.file_type()?.is_file()
                && let Some(name) = entry.file_name().to_str()
            {
                // If two files claim the same number, a legacy count alone
                // cannot tell us which one to display.
                pictures
                    .entry(n)
                    .and_modify(|slot| *slot = None)
                    .or_insert_with(|| Some(name.to_owned()));
            }
        }
    }
    let mut last_picture = 0;
    let mut offsets = vec![];
    let file = match super::files::reader(dir, super::files::JOURNAL) {
        Ok(file) => file,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(entries),
        Err(e) => return Err(e.into()),
    };
    // Match before filtering and truncating. A hidden session boundary or
    // rewind still closes the slot, even when the old call stays visible.
    let mut pending: Option<usize> = None;
    for line in BufReader::new(file).lines() {
        let Ok(mut e) = serde_json::from_str::<Value>(&line?) else {
            continue;
        };
        let event = kind(&e);
        if event.is_some_and(playback::boundary) {
            pending = None;
        }
        match event {
            Some("tool_call" | "tool_start") => {
                pending = Some(entries.len());
                entries.push(e);
            }
            Some("tool_result" | "tool_end") => {
                if pending.is_some_and(|i| paired(&entries[i], &e)) {
                    pending = None;
                    entries.push(e);
                }
            }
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
                // Reserve the original numbers before any rewind. Missing
                // files must not shift a later picture to an earlier user.
                let end = images::storage::after(last_picture, &e);
                if !e["pictures"].is_array() {
                    use std::ops::Bound::{Excluded, Included};
                    let names: Vec<_> = pictures
                        .range((Excluded(last_picture), Included(end)))
                        .filter_map(|(_, name)| name.as_deref())
                        .collect();
                    e["pictures"] = json!(names);
                }
                last_picture = end;
                entries.push(e);
            }
            Some(
                "assistant" | "user" | "thought" | "reasoning" | "interrupt" | "finish"
                | "transcript_edit" | "compaction" | "compaction_failed" | "turn_end" | "refusal"
                | "changes",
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
    event["pictures"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(move |name| {
            let name = name.as_str()?;
            if name.contains('/') {
                return None;
            }
            let file = super::artifact(dir, &format!("images/{name}"))?;
            let mut bytes = Vec::new();
            file.take(limit.saturating_add(1))
                .read_to_end(&mut bytes)
                .ok()?;
            if bytes.len() as u64 > limit {
                return None;
            }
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
        "tool_call"
            if event["args"].as_str()?.len() == ARGS_CUT
                && serde_json::from_str::<Value>(event["args"].as_str()?).is_err() =>
        {
            Some("args")
        }
        _ => None,
    }
}

// A journal prefix can stand for multiple different original records.
// Only restore complete values when all occurrences are accounted for and
// all candidates agree. A later match must never erase an earlier conflict.
#[derive(Default)]
struct Candidates {
    needed: usize,
    found: usize,
    common: Option<Value>,
}

impl Candidates {
    fn add(&mut self, value: Value) {
        if self.found == 0 {
            self.common = Some(value);
        } else if self.common.as_ref() != Some(&value) {
            self.common = None;
        }
        self.found += 1;
    }

    fn resolved(&self) -> Option<&Value> {
        self.common.as_ref().filter(|_| self.found >= self.needed)
    }
}

fn restore_legacy(dir: &Store, entries: &mut [Value]) {
    let mut known = HashMap::<_, Candidates>::new();
    for e in &*entries {
        if let Some(key) = clipped(e) {
            known
                .entry((key, e[key].as_str().unwrap_or_default().to_owned()))
                .or_default()
                .needed += 1;
        }
    }
    if known.is_empty() {
        return;
    }
    let data = dir
        .read::<Value>("transcript.json", Value::Null)
        .unwrap_or_default();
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
            let mut chars = text.char_indices();
            if let Some((at, c)) = chars.nth(TEXT_CUT - 1)
                && let Some(found) = known.get_mut(&("text", text[..at + c.len_utf8()].to_owned()))
            {
                found.add(Value::String(text));
            }
        }
        if let Some(raw) = item["arguments"].as_str()
            && let Ok(args @ Value::Object(_)) = serde_json::from_str(raw)
            && let Ok(bytes) = crate::trace::wire::bytes(&args)
            && bytes.len() > ARGS_CUT
            && let Some(found) = known.get_mut(&(
                "args",
                String::from_utf8_lossy(&bytes[..ARGS_CUT]).into_owned(),
            ))
        {
            found.add(args);
        }
    }
    for event in entries {
        let Some(key) = clipped(event) else { continue };
        let raw = event[key].as_str().unwrap_or_default();
        if let Some(value) = known
            .get(&(key, raw.to_owned()))
            .and_then(Candidates::resolved)
        {
            event[key] = value.clone();
        } else if key == "args" {
            event[key] = partial_args(raw);
        }
    }
}

// Freehand's ASCII JSON can stop within an escape or a surrogate pair.
// Preserve a complete first string, or back up by at most one escaped scalar.
// These display-only arguments never enter a provider request or the shell.
fn partial_args(raw: &str) -> Value {
    let Some((key, quoted)) = raw.strip_prefix("{\"").and_then(|s| s.split_once("\": ")) else {
        return json!({"_truncated":raw});
    };
    if !matches!(
        key,
        "command" | "path" | "patch" | "summary" | "description"
    ) || !quoted.starts_with('"')
    {
        return json!({"_truncated":raw});
    }
    if let Some(Ok(text)) = serde_json::Deserializer::from_str(quoted)
        .into_iter::<String>()
        .next()
    {
        return json!({(key):text,"_partial":true});
    }
    for cut in 0..12 {
        if let Some(head) = quoted.get(..quoted.len().saturating_sub(cut))
            && let Ok(text) = serde_json::from_str::<String>(&format!("{head}\""))
        {
            return json!({(key):format!("{text}… [truncated]"),"_partial":true});
        }
    }
    json!({"_truncated":raw})
}
