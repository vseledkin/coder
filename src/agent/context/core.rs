//! Project completed Bash observations without rewriting calls or the transcript.
//!
//! Recompute from native items on every request, including retries and resume.
//! Keys are literal commands, not paths to open or commands to execute. Only
//! the editable text of a recognized result can be replaced. No model notes.

// Rust guideline compliant 2026-08-12

pub(super) mod cache;

use super::closed;
use crate::{
    auth::Store,
    compaction::{ids, tokens},
    config::{ANTHROPIC, CHAT, RESPONSES},
    history,
};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::{collections::HashMap, path::PathBuf};

#[derive(Clone, Copy, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Reason {
    Duplicate,
    Superseded,
    Resolved,
    Progress,
}

#[derive(Serialize, Deserialize)]
struct Change {
    item: usize,
    reason: Reason,
    #[serde(skip_serializing_if = "Option::is_none")]
    evidence: Option<usize>,
    saved_chars: usize,
}

/// Content-free receipt of a single projection. Item positions are one-based.
#[derive(Serialize, Deserialize)]
pub(super) struct Report {
    items: usize,
    pinned_users: usize,
    tool_results: usize,
    fallback: bool,
    original_tokens: u64,
    projected_tokens: u64,
    changes: Vec<Change>,
    #[serde(default)]
    cache: cache::Forecast,
}

#[derive(clap::Args)]
pub(crate) struct Options {
    /// Session ID or unique prefix. Defaults to the latest session here.
    id: Option<String>,
    /// Read a standalone run-session task instead.
    #[arg(long, conflicts_with = "id", value_name = "DIR")]
    task: Option<PathBuf>,
}

/// Inspect the last completed Core projection without exposing arbitrary session fields.
pub(crate) fn show(store: &Store, options: Options) -> Result<()> {
    let dir = if let Some(path) = options.task {
        Store(path.canonicalize()?)
    } else {
        let record = history::archive(store, options.id.as_deref())?;
        ensure!(
            PathBuf::from(&record.id)
                .file_name()
                .is_some_and(|id| id == record.id.as_str()),
            "Invalid session ID"
        );
        Store(store.sessions()?.join(record.id))
    };
    #[derive(Default, Deserialize)]
    struct Metadata {
        core_report: Option<Report>,
    }
    let meta = history::session_json(&dir, ".state/meta.json", Metadata::default())?;
    let report = meta
        .core_report
        .context("No completed Core request in this session")?;
    ui_println!("{}", serde_json::to_string_pretty(&report)?);
    Ok(())
}

fn command(provider: &str, item: &Value, id: &str) -> Option<String> {
    let function = match provider {
        RESPONSES => item,
        CHAT => &item["tool_calls"]
            .as_array()?
            .iter()
            .find(|c| c["id"] == id)?["function"],
        ANTHROPIC => item["content"]
            .as_array()?
            .iter()
            .find(|c| c["type"] == "tool_use" && c["id"] == id)?,
        _ => return None,
    };
    if function["name"] != "bash" {
        return None;
    }
    let args: Value = if provider == ANTHROPIC {
        function["input"].clone()
    } else {
        serde_json::from_str(function["arguments"].as_str()?).ok()?
    };
    let cmd = args["command"].as_str()?;
    (!cmd.is_empty()).then(|| cmd.to_owned())
}

fn slot(provider: &str) -> &'static str {
    match provider {
        RESPONSES => "/output",
        ANTHROPIC => "/content/0/content",
        _ => "/content",
    }
}

struct Observation<'a> {
    index: usize,
    command: String,
    body: &'a str,
    trailer: &'a str,
    ok: bool,
}

// Only recognize the final host trailer. Interrupted calls, nontext blocks,
// timeouts, truncated previews and malformed results stay verbatim.
fn observation<'a>(
    provider: &str,
    item: &'a Value,
    index: usize,
    command: String,
) -> Option<Observation<'a>> {
    if provider == ANTHROPIC
        && (item["content"].as_array()?.len() != 1 || item["content"][0]["is_error"] == true)
    {
        return None;
    }
    let text = item.pointer(slot(provider))?.as_str()?;
    let (body, trailer) = text.rsplit_once('\n').unwrap_or(("", text));
    if body.contains("chars truncated") || body.contains("bytes omitted here") {
        return None;
    }
    let (status, seconds) = trailer
        .strip_prefix("[exit ")?
        .strip_suffix("s]")?
        .split_once(", ")?;
    let code = status.parse::<i32>().ok()?;
    let (whole, tenth) = seconds.split_once('.')?;
    if whole.is_empty()
        || tenth.len() != 1
        || !whole
            .bytes()
            .chain(tenth.bytes())
            .all(|b| b.is_ascii_digit())
    {
        return None;
    }
    Some(Observation {
        index,
        command,
        body,
        trailer,
        ok: code == 0,
    })
}

// A single literal path identifies a snapshot. Do not interpret shell syntax,
// redirects, expansions or aliases as a host-verified file write.
fn file_read(command: &str) -> bool {
    command.strip_prefix("cat ").is_some_and(|path| {
        !path.is_empty()
            && !path.starts_with('-')
            && path
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b"./_+-".contains(&b))
    })
}

fn cargo(command: &str) -> bool {
    let mut words = command.split_ascii_whitespace();
    words.next() == Some("cargo")
        && matches!(words.next(), Some("build" | "check" | "test" | "clippy"))
        && command
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b" ./_+=:-".contains(&b))
}

fn progress(body: &str) -> Option<String> {
    let mut count = 0;
    let retained: Vec<_> = body
        .split('\n')
        .filter(|line| {
            let text = line.trim_start();
            let noise = ["Compiling ", "Checking ", "Fresh "]
                .iter()
                .any(|prefix| text.starts_with(prefix))
                || (text.starts_with("test ") && text.ends_with(" ... ok"));
            count += usize::from(noise);
            !noise
        })
        .collect();
    (count > 0).then(|| {
        format!(
            "[Core: {count} Cargo progress lines omitted]\n{}",
            retained.join("\n")
        )
    })
}

fn replacement(
    current: &Observation<'_>,
    latest: Option<&Observation<'_>>,
) -> Option<(Reason, Option<usize>, String)> {
    if let Some(next) = latest {
        let item = next.index + 1;
        let reason = if current.ok && current.body == next.body {
            Some((Reason::Duplicate, "duplicate"))
        } else if current.ok && file_read(&current.command) {
            Some((Reason::Superseded, "superseded file snapshot"))
        } else if !current.ok && cargo(&current.command) {
            Some((Reason::Resolved, "earlier failure; later command succeeded"))
        } else {
            None
        };
        if let Some((reason, label)) = reason {
            return Some((
                reason,
                Some(item),
                format!("[Core: {label}; see result item {item}]"),
            ));
        }
    }
    if current.ok && cargo(&current.command) {
        return Some((Reason::Progress, None, progress(current.body)?));
    }
    None
}

// Return no plan for a non-unique ID, a missing partner, or an unknown
// provider. Use the latest successful observation even across several repeats.
fn plan<'a>(
    provider: &str,
    items: &'a [Value],
    report: &mut Report,
) -> Option<(Vec<Observation<'a>>, usize)> {
    if !matches!(provider, RESPONSES | CHAT | ANTHROPIC) || !closed(provider, items) {
        return None;
    }
    let mut commands = HashMap::new();
    let mut observations = Vec::new();
    let mut last_assistant = 0;
    for (index, item) in items.iter().enumerate() {
        let group = ids(provider, item);
        if item["role"] == "assistant" || !group.calls.is_empty() {
            last_assistant = index;
        }
        if item["role"] == "user" && group.results.is_empty() {
            report.pinned_users += 1;
        }
        for id in group.calls {
            let id = id.filter(|s| !s.is_empty())?;
            if commands.insert(id, command(provider, item, id)).is_some() {
                return None;
            }
        }
        report.tool_results += group.results.len();
        for id in group.results {
            if let Some(cmd) = commands.get_mut(id?)?.take()
                && let Some(result) = observation(provider, item, index, cmd)
            {
                observations.push(result);
            }
        }
    }
    Some((observations, last_assistant))
}

pub(super) fn project(provider: &str, items: &[Value]) -> (Vec<Value>, Report) {
    project_locked(provider, items, None)
}

type Lock = (usize, Option<usize>);
fn project_locked(
    provider: &str,
    items: &[Value],
    frozen: Option<(usize, &[Lock])>,
) -> (Vec<Value>, Report) {
    let original_tokens = tokens(items);
    let mut report = Report {
        items: items.len(),
        pinned_users: 0,
        tool_results: 0,
        fallback: false,
        original_tokens,
        projected_tokens: original_tokens,
        changes: Vec::new(),
        cache: cache::Forecast::default(),
    };
    let mut output = items.to_vec();
    let Some((observations, last_assistant)) = plan(provider, items, &mut report) else {
        report.fallback = true;
        return (output, report);
    };
    let (cut, locks) = frozen.unwrap_or_default();
    let locks: HashMap<_, _> = locks.iter().copied().collect();
    let by_item: HashMap<_, _> = observations
        .iter()
        .filter(|o| o.index < cut)
        .map(|o| (o.index + 1, o))
        .collect();
    let mut latest = HashMap::new();
    for current in observations.iter().rev() {
        let key = current.command.as_str();
        // Rebuild the exact old reference from canonical evidence, not text
        // stored in metadata. A newer duplicate must not move a frozen link.
        let candidate = if current.index < cut {
            match locks.get(&(current.index + 1)) {
                Some(Some(pos)) => by_item
                    .get(pos)
                    .filter(|next| {
                        next.ok && next.index > current.index && next.command == current.command
                    })
                    .and_then(|next| replacement(current, Some(next))),
                Some(None) => replacement(current, None),
                None => None,
            }
        } else {
            replacement(current, latest.get(key).copied())
        };
        if current.index < last_assistant
            && let Some((reason, evidence, body)) = candidate
        {
            let new = format!("{body}\n{}", current.trailer);
            let old = current.body.chars().count() + 1 + current.trailer.chars().count();
            let len = new.chars().count();
            if len < old
                && new.len() < current.body.len() + 1 + current.trailer.len()
                && let Some(text) = output[current.index].pointer_mut(slot(provider))
            {
                *text = Value::String(new);
                report.changes.push(Change {
                    item: current.index + 1,
                    reason,
                    evidence,
                    saved_chars: old - len,
                });
            }
        }
        if current.ok {
            latest.entry(key).or_insert(current);
        }
    }
    report.changes.reverse();
    report.projected_tokens = tokens(&output);
    (output, report)
}

#[cfg(test)]
mod tests;
