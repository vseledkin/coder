//! Cross-check queued steering and progress against the saved session and every create.

// Rust guideline compliant 2026-08-12

use super::super::tools::{call, normalize};
use super::{NOTES, journal};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{collections::HashSet, fs, path::Path, slice::Iter};

const INTERACTIVE: &str = "\nThis is an interactive session with a person. A reply without a tool call ends your turn and is shown to them; their next message continues the session.\n";
const REMINDER: &str = concat!(
    "[harness] The user hasn't heard from you in a while. As you continue, keep them updated when there's ",
    "something to tell: a finding, a change of plan, or a blocker. One short sentence is enough; don't ",
    "narrate internal deliberation or invent progress. If work remains, include the update with your next ",
    "tool call in the same response."
);

// Plain mode wraps the first prompt in its local environment. Check the envelope
// once, then require the identical, unmodified prompt in every wire prefix.
fn initial(items: &Value, graph: bool) -> Result<&str> {
    let text = items[0]["content"][0]["text"]
        .as_str()
        .context("initial prompt")?;
    if graph {
        ensure!(text == "begin", "wrong loopback prompt");
    } else {
        let env = text
            .strip_prefix("<context>\n<environment>\n")
            .and_then(|s| s.strip_suffix("\n</environment>\n</context>\n\nbegin"))
            .context("plain prompt envelope")?;
        let mut lines = env.lines();
        for label in ["cwd: ", "os: ", "shell: ", "date: "] {
            ensure!(
                lines.next().is_some_and(|s| s.starts_with(label)),
                "plain environment"
            );
        }
        ensure!(lines.next().is_none(), "extra plain context");
    }
    Ok(text)
}

fn request(body: &mut Value, path: &str, key: &str, graph: bool) -> Result<()> {
    ensure!(
        body["type"] == "response.create"
            && body["store"] == false
            && body.get("stream").is_none()
            && body.get("previous_response_id").is_none()
            && body["tools"].as_array().is_some_and(|a| a.len() == 1)
            && body["tools"][0]["name"] == "bash"
            && body["prompt_cache_key"] == key,
        "wrong joint request, tools or cache identity"
    );
    let instructions = body["instructions"].as_str().context("instructions")?;
    ensure!(
        instructions.contains(path)
            && instructions.matches("## Progress updates").count() == 1
            && instructions.matches(INTERACTIVE).count() == usize::from(!graph),
        "wrong joint instructions"
    );
    body["instructions"] = json!(
        instructions
            .replace(path, "TRANSCRIPT")
            .replace(INTERACTIVE, "")
    );
    body["prompt_cache_key"] = json!("SESSION");
    Ok(())
}

fn message(role: &str, text: &str) -> Value {
    let kind = if role == "assistant" {
        "output_text"
    } else {
        "input_text"
    };
    json!({"type":"message","role":role,"content":[{"type":kind,"text":text}]})
}

// Replay journal effects in order, without skipping unexpected events. The
// resulting provider history still contains the actual timed tool results.
struct Replay<'a> {
    events: Iter<'a, Value>,
    items: Vec<Value>,
    receipts: HashSet<&'a str>,
    usage: Vec<Value>,
    logs: Vec<String>,
    steered: u64,
    queued: u64,
    reminders: u64,
}

impl<'a> Replay<'a> {
    fn event(&mut self, kind: &str) -> Result<&'a Value> {
        let e = self
            .events
            .next()
            .with_context(|| format!("missing {kind}"))?;
        ensure!(e["type"] == kind, "expected {kind} in joint journal");
        Ok(e)
    }

    fn create(&mut self, input: &mut Value, i: usize) -> Result<u64> {
        let notes = input
            .as_array()
            .context("joint input")?
            .iter()
            .filter(|v| v["role"] == "developer")
            .count() as u64;
        // Queued delivery after tool-1 starts a fresh five-silent-reply interval.
        ensure!(
            notes == i.saturating_sub(1) as u64 / 5,
            "wrong reminders after {i} tools"
        );
        if notes > self.reminders {
            let reminder = self.event("progress_reminder")?;
            self.reminders += 1;
            ensure!(reminder["count"] == self.reminders, "wrong reminder index");
            self.items.push(message("developer", REMINDER));
        }
        ensure!(
            input.as_array() == Some(&self.items),
            "wrong joint prefix after {i} tools"
        );
        ensure!(normalize(input)? == vec![1; i], "wrong joint tool results");
        input[0]["content"][0]["text"] = json!("begin");
        let model = self.event("model_call")?;
        ensure!(
            model["steered"] != true && model["turn"] == self.receipts.len() + 1,
            "wrong model call"
        );
        Ok(notes)
    }

    fn notes(&mut self, notes: &[&str], steered: bool) -> Result<()> {
        for text in notes {
            let e = self.event("user")?;
            ensure!(
                e["queued"] == true && e["steered"] == steered && e["text"] == *text,
                "wrong joint note delivery"
            );
            self.steered += u64::from(steered);
            self.queued += u64::from(!steered);
            self.items.push(message("user", text));
        }
        Ok(())
    }

    fn usage(&mut self) -> Result<()> {
        let e = self.event("usage")?;
        let id = e["billing_id"].as_str().context("joint billing ID")?;
        ensure!(
            !id.is_empty() && self.receipts.insert(id),
            "duplicate receipt"
        );
        ensure!(
            e["turn"] == self.receipts.len()
                && e["input_tokens"] == 40
                && e["cost_known"] == false
                && e["usage_complete"] == true
                && e["cache_measured"] == true
                && e["cached_tokens"] == 8
                && e["cache_write_tokens"] == 0
                && e["output_tokens"] == 2,
            "wrong joint usage"
        );
        self.usage.push(json!([
            e["request_model"],
            e["input_tokens"],
            e["cache_measured"],
            e["cached_tokens"],
            e["cache_write_tokens"],
            e["output_tokens"],
            e["cost_known"],
            e["cost_usd"]
        ]));
        Ok(())
    }

    fn reply(&mut self, text: &str) -> Result<()> {
        ensure!(self.event("assistant")?["text"] == text, "unexpected reply");
        self.items.push(message("assistant", text));
        self.usage()
    }

    fn tool(&mut self, dir: &Path) -> Result<()> {
        let id = format!("tool-{}", self.logs.len() + 1);
        let tool = call(&id, "printf alpha");
        let start = self.event("tool_start")?;
        let end = self.event("tool_end")?;
        // A continued reply posts usage before tool-1, shifting the log number.
        let turn = self.receipts.len() + 1;
        let file = dir.join(format!("log/outputs/t{turn:03}_c1.txt"));
        ensure!(
            start["name"] == "bash"
                && start["call_id"] == id
                && start["args"] == tool["arguments"]
                && end["name"] == "bash"
                && end["call_id"] == id
                && end["exit_code"] == 0
                && end["killed"] == false
                && end["output"] == json!(file),
            "wrong joint tool {id}"
        );
        let log = fs::read_to_string(file)?;
        ensure!(log == "$ printf alpha\nalpha", "wrong tool log {id}");
        self.logs.push(log);
        self.items.push(tool);
        self.items
            .push(json!({"type":"function_call_output","call_id":id,"output":end["result"]}));
        self.usage()
    }
}

/// Return common session evidence and the observed row without graph visits.
///
/// # Errors
/// Reject missing artifacts, divergent histories, or out-of-order session effects.
pub(super) fn collect(
    dir: &Path,
    mut requests: Vec<Value>,
    tools: usize,
    continued: bool,
) -> Result<(Value, Vec<u64>)> {
    let dir = dir.canonicalize()?;
    let graph = dir.join(".sigil-loopback-v1").try_exists()?;
    ensure!(requests.len() == tools + 1, "wrong joint create count");
    ensure!(
        !dir.join(".state/pending.json").try_exists()?,
        "pending tool tail"
    );
    let meta: Value = serde_json::from_slice(&fs::read(dir.join(".state/meta.json"))?)?;
    let key = meta["session_id"]
        .as_str()
        .filter(|s| !s.is_empty())
        .context("session ID")?;
    let path = dir.join("transcript.json");
    let mut transcript: Value = serde_json::from_slice(&fs::read(&path)?)?;
    let items = transcript
        .get_mut("items")
        .context("missing joint transcript")?;
    for item in items.as_array_mut().context("joint transcript")? {
        if item["role"] == "assistant" {
            item.as_object_mut().context("assistant item")?.remove("id");
        }
    }
    let events = journal(&dir)?;
    let mut replay = Replay {
        events: events.iter(),
        items: vec![message("user", initial(items, graph)?)],
        receipts: HashSet::new(),
        usage: vec![],
        logs: vec![],
        steered: 0,
        queued: 0,
        reminders: 0,
    };
    replay.event("session")?;
    let begin = replay.event("user")?;
    ensure!(
        begin["text"] == "begin" && begin["queued"] != true && begin["steered"] != true,
        "wrong initial user"
    );
    let mut counts = vec![];
    for (i, body) in requests.iter_mut().enumerate() {
        request(body, path.to_str().context("transcript path")?, key, graph)?;
        counts.push(replay.create(&mut body["input"], i)?);
        if i == 0 && continued {
            replay.reply("first reply")?;
            replay.notes(&[NOTES[0], NOTES[2]], true)?;
            ensure!(
                replay.event("model_call")?["steered"] == true,
                "missing continuation"
            );
        }
        if i == tools {
            replay.reply("answer")?;
        } else {
            replay.tool(&dir)?;
            if i == 0 {
                replay.notes(if continued { &NOTES[1..2] } else { &NOTES }, false)?;
            }
        }
    }
    ensure!(
        items.as_array() == Some(&replay.items) && normalize(items)? == vec![1; tools],
        "wrong saved history"
    );
    items[0]["content"][0]["text"] = json!("begin");
    let result = replay.event("result")?;
    ensure!(
        result["status"] == if graph { "replied" } else { "done" }
            && result["summary"] == "answer"
            && replay.events.next().is_none(),
        "wrong joint result"
    );
    let calls = replay.receipts.len();
    ensure!(
        calls == requests.len() + usize::from(continued)
            && result["usage"]["model_calls"] == calls
            && meta["model_calls"] == calls
            && meta["tool_calls"] == tools
            && meta["bash_calls"] == tools
            && fs::read_dir(dir.join("log/outputs"))?.count() == replay.logs.len(),
        "wrong joint accounting"
    );
    let mut row = vec![
        requests.len() as u64,
        calls as u64,
        replay.logs.len() as u64,
        replay.steered,
        replay.queued,
        replay.reminders,
    ];
    row.extend(counts);
    Ok((
        json!([requests, transcript, replay.logs, replay.usage, row]),
        row,
    ))
}
