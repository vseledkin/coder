//! Assemble provider streams and release tool calls only after completion.

// Rust guideline compliant 2026-08-12

use crate::{auth::field, control::Control};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::collections::BTreeMap;

#[derive(Default)]
pub struct Decoder {
    text: String,
    buffering_note: bool,
    reasoning: String,
    summary: String,
    summaries: Vec<String>,
    details: Vec<Value>,
    detail_slots: BTreeMap<(u64, String), usize>,
    refused: bool,
    calls: BTreeMap<u64, Value>,
    usage: Value,
    finish: Option<String>,
    message: Value,
    items: BTreeMap<u64, Value>,
    partial: String,
    invalid_input: bool,
}

pub(crate) fn refused(item: &Value) -> bool {
    item["type"] == "message"
        && item["role"] != "user"
        && item["content"]
            .as_array()
            .is_some_and(|parts| parts.iter().any(|part| part["type"] == "refusal"))
}

fn append(v: &mut Value, s: &str) {
    if let Value::String(text) = v {
        text.push_str(s);
    } else {
        *v = json!(s);
    }
}

impl Decoder {
    /// At message_stop, counters are final even if tool validation fails.
    pub(crate) fn message_envelope(&self) -> &Value {
        &self.message
    }

    fn summary_delta(&mut self, control: Option<&Control>, delta: &str) {
        let Some(control) = control else { return };
        self.summary.push_str(delta);
        if control.json {
            ui_println!("{}", json!({"type":"reasoning","delta":delta}));
        }
        if let Some(sink) = &control.acp {
            sink.text("agent_thought_chunk", delta);
        }
        crate::terminal::thought(delta);
    }

    fn end_summary(&mut self) {
        if !self.summary.is_empty() {
            crate::terminal::thought_ready();
            self.summaries.push(std::mem::take(&mut self.summary));
        }
    }

    pub(crate) fn finish_summaries(&mut self, control: Option<&Control>) {
        self.end_summary();
        if !self.summaries.is_empty() {
            crate::terminal::finish_thought(true);
        }
        self.publish_summaries(control);
    }

    // Live chunks cannot be retracted, but only a completed attempt enters replay.
    fn publish_summaries(&mut self, control: Option<&Control>) {
        if let Some(control) = control {
            control
                .summaries
                .borrow_mut()
                .push_back(std::mem::take(&mut self.summaries));
        }
    }

    fn merge_details(&mut self, delta: &Value) {
        for part in delta["reasoning_details"]
            .as_array()
            .into_iter()
            .flatten()
            .filter(|v| v.is_object())
        {
            // An index is a provider identifier, not a position in the
            // arrival list. Keep encounter order and never size by wire ID.
            let Some(index) = part["index"].as_u64() else {
                self.details.push(part.clone());
                continue;
            };
            let kind = field(part, "type").unwrap_or_default().to_owned();
            let slot = *self
                .detail_slots
                .entry((index, kind))
                .or_insert(self.details.len());
            if slot == self.details.len() {
                self.details.push(part.clone());
                continue;
            }
            let current = &mut self.details[slot];
            for (key, value) in part.as_object().into_iter().flatten() {
                if matches!(key.as_str(), "text" | "summary" | "data" | "signature")
                    && let Some(s) = value.as_str()
                {
                    append(&mut current[key], s);
                } else if !value.is_null() {
                    current[key] = value.clone();
                }
            }
        }
    }

    pub fn push(
        &mut self,
        kind: &str,
        p: &Value,
        control: Option<&Control>,
    ) -> Result<Option<Value>> {
        if let Some(c) = control.filter(|c| c.check_dir.is_some()) {
            c.check_stream.set(c.check_stream.get() + 1);
        }
        let mut text = None;
        match kind {
            "response.reasoning_summary_part.added" => {
                self.end_summary();
                if control.is_some() {
                    crate::terminal::finish_thought(true);
                }
            }
            "response.refusal.delta" | "response.refusal.done" => self.refused = true,
            "response.content_part.added" | "response.content_part.done" => {
                self.refused |= p["part"]["type"] == "refusal";
            }
            "response.output_item.done" if p["item"].is_object() => {
                self.refused |= refused(&p["item"]);
                self.end_summary();
                if control.is_some() {
                    crate::terminal::finish_thought(true);
                }
                let index = p["output_index"]
                    .as_u64()
                    .unwrap_or(self.items.len() as u64);
                self.items.insert(index, p["item"].clone());
            }
            "response.completed" | "response.incomplete" => {
                self.finish_summaries(control);
                let mut result = p["response"].clone();
                ensure!(result.is_object(), "Missing response body");
                if kind == "response.incomplete" {
                    result["status"] = json!("incomplete");
                }
                // Preserve any refusal before assembled items replace a
                // sparse final envelope, including repeated output slots.
                if result["refusal"].is_null()
                    && (self.refused
                        || result["output"]
                            .as_array()
                            .is_some_and(|items| items.iter().any(refused)))
                {
                    result["refusal"] = json!({"type":"refusal"});
                }
                // Completed item events include data a gateway can omit from its final envelope.
                if !self.items.is_empty()
                    || (kind == "response.incomplete" && result["output"].is_null())
                {
                    result["output"] =
                        Value::Array(std::mem::take(&mut self.items).into_values().collect());
                }
                return Ok(Some(result));
            }
            "response.output_text.delta" => text = field(p, "delta"),
            "response.reasoning_summary_part.done" => self.end_summary(),
            "response.reasoning_summary_text.delta" => {
                self.summary_delta(control, field(p, "delta").unwrap_or_default());
            }
            "message_start" => self.message = p["message"].clone(),
            "content_block_start" => {
                self.partial.clear();
                self.message["content"]
                    .as_array_mut()
                    .context("Missing content")?
                    .push(p["content_block"].clone());
            }
            "content_block_delta" => {
                let delta = &p["delta"];
                for key in ["thinking", "signature"] {
                    if let Some(piece) = field(delta, key) {
                        let block = self.message["content"]
                            .as_array_mut()
                            .and_then(|a| a.last_mut())
                            .filter(|b| b["type"] == "thinking")
                            .context("Missing thinking block")?;
                        append(&mut block[key], piece);
                        if key == "thinking" {
                            self.summary_delta(control, piece);
                        }
                    }
                }
                if let Some(s) = field(delta, "partial_json") {
                    self.partial.push_str(s);
                }
                if let Some(s) = field(delta, "text") {
                    let block = self.message["content"]
                        .as_array_mut()
                        .and_then(|a| a.last_mut())
                        .context("Missing text block")?;
                    append(&mut block["text"], s);
                    text = Some(s);
                }
            }
            "content_block_stop" if !self.partial.is_empty() => {
                let block = self.message["content"]
                    .as_array_mut()
                    .and_then(|a| a.last_mut())
                    .context("Missing tool block")?;
                // The stop reason follows the block. Only an explicit cutoff
                // can safely account for a partial tool input without running it.
                match serde_json::from_str(&self.partial) {
                    Ok(input) => block["input"] = input,
                    Err(_) => {
                        self.invalid_input = true;
                        block["input"] = json!({});
                    }
                }
                self.partial.clear();
            }
            "content_block_stop" => self.end_summary(),
            "message_delta" => {
                self.message["stop_reason"] = p["delta"]["stop_reason"].clone();
                if let Some(details) = p["delta"].get("stop_details") {
                    self.message["stop_details"] = details.clone();
                }
                if let Some(obj) = p["usage"].as_object() {
                    for (k, v) in obj {
                        self.message["usage"][k] = v.clone();
                    }
                }
            }
            "message_stop" => {
                ensure!(
                    !self.invalid_input
                        || matches!(
                            field(&self.message, "stop_reason"),
                            Some("max_tokens" | "model_context_window_exceeded" | "refusal")
                        ),
                    "Invalid tool input in Messages stream"
                );
                self.finish_summaries(control);
                return Ok(Some(self.message.take()));
            }
            _ if p["choices"].is_array() || p["usage"].is_object() => {
                if p["usage"].is_object() {
                    self.usage = p["usage"].clone();
                }
                let Some(slot) = crate::chat::primary(p)? else {
                    return Ok(None);
                };
                let choice = &p["choices"][slot];
                if let Some(reason) = field(choice, "finish_reason") {
                    self.finish = Some(reason.into());
                }
                let delta = &choice["delta"];
                self.refused |= field(delta, "refusal").is_some();
                if let Some(piece) =
                    field(delta, "reasoning_content").or_else(|| field(delta, "reasoning"))
                {
                    self.reasoning.push_str(piece);
                    self.summary_delta(control, piece);
                }
                self.merge_details(delta);
                text = field(delta, "content");
                for call in delta["tool_calls"].as_array().into_iter().flatten() {
                    let index = match call.get("index") {
                        Some(v) => v
                            .as_u64()
                            .or_else(|| v.as_str()?.parse().ok())
                            .context("Invalid tool call index")?,
                        None => {
                            // Unindexed calls are complete entries, not fragments of call zero.
                            let mut next = self.calls.len() as u64;
                            while self.calls.contains_key(&next) {
                                next += 1;
                            }
                            next
                        }
                    };
                    let target = self
                        .calls
                        .entry(index)
                        .or_insert_with(|| json!({"type":"function","function":{}}));
                    if let Some(id) = field(call, "id") {
                        target["id"] = json!(id);
                    }
                    // Signatures can arrive on a different chunk from the arguments.
                    for (key, value) in call.as_object().into_iter().flatten() {
                        if matches!(key.as_str(), "index" | "id" | "type" | "function")
                            || value.is_null()
                        {
                            continue;
                        }
                        if let (Some(dest), Some(src)) =
                            (target[key].as_object_mut(), value.as_object())
                        {
                            dest.extend(src.clone());
                        } else {
                            target[key] = value.clone();
                        }
                    }
                    for k in ["name", "arguments"] {
                        if let Some(piece) = field(&call["function"], k) {
                            append(&mut target["function"][k], piece);
                        }
                    }
                }
            }
            _ => {}
        }
        if let Some(s) = text {
            if !s.is_empty() {
                self.end_summary();
            }
            if let Some(c) = control
                && !self.buffering_note
            {
                // Withhold only a possible suffix. complete() flushes it on malformed input.
                if c.context_policy.notes()
                    && let Some((before, _)) = s.split_once("⏮")
                {
                    self.buffering_note = true;
                    if !before.is_empty() {
                        c.delta(before);
                    }
                } else {
                    c.delta(s);
                }
            }
            if p["choices"].is_array() {
                self.text.push_str(s);
            }
        }
        ensure!(self.calls.len() <= 1024, "Too many simultaneous tool calls");
        Ok(None)
    }

    pub fn finish(&mut self, done_marker: bool, control: Option<&Control>) -> Option<Value> {
        // Some chat gateways send only [DONE]. A plain EOF still needs a finish reason.
        let reason = match self.finish.take() {
            Some(reason) => reason,
            None if done_marker
                && (!self.text.is_empty() || !self.calls.is_empty() || self.refused) =>
            {
                if self.calls.is_empty() {
                    "stop"
                } else {
                    "tool_calls"
                }
                .into()
            }
            None => return None,
        };
        self.finish_summaries(control);
        let mut message = json!({"role":"assistant","content":self.text});
        if self.refused {
            message["refusal"] = json!("declined");
        }
        if !self.reasoning.is_empty() {
            message["reasoning_content"] = Value::String(std::mem::take(&mut self.reasoning));
        }
        if !self.details.is_empty() {
            message["reasoning_details"] = Value::Array(std::mem::take(&mut self.details));
        }
        if !self.calls.is_empty() {
            message["tool_calls"] =
                Value::Array(std::mem::take(&mut self.calls).into_values().collect());
        }
        Some(json!({"choices":[{"finish_reason":reason,"message":message}],"usage":self.usage}))
    }
}
