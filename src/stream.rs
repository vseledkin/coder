//! Assemble provider streams and release tool calls only after completion.

// Rust guideline compliant 2026-08-12

use crate::{auth::field, control::Control};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::collections::BTreeMap;

#[derive(Default)]
pub struct Decoder {
    text: String,
    reasoning: String,
    details: Vec<Value>,
    refused: bool,
    calls: BTreeMap<u64, Value>,
    usage: Value,
    finish: Option<String>,
    message: Value,
    items: BTreeMap<u64, Value>,
    partial: String,
}

fn append(v: &mut Value, s: &str) {
    if let Value::String(text) = v {
        text.push_str(s);
    } else {
        *v = json!(s);
    }
}

impl Decoder {
    fn merge_details(&mut self, delta: &Value) {
        for part in delta["reasoning_details"]
            .as_array()
            .into_iter()
            .flatten()
            .filter(|v| v.is_object())
        {
            let Some(current) = part["index"]
                .as_u64()
                .and_then(|i| self.details.get_mut(i as usize))
                .filter(|v| v["type"] == part["type"])
            else {
                self.details.push(part.clone());
                continue;
            };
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
            "response.output_item.done" => {
                let index = p["output_index"]
                    .as_u64()
                    .unwrap_or(self.items.len() as u64);
                self.items.insert(index, p["item"].clone());
            }
            "response.completed" => {
                let mut result = p["response"].clone();
                if !self.items.is_empty() && result["output"].as_array().is_none_or(Vec::is_empty) {
                    result["output"] = json!(self.items.values().collect::<Vec<_>>());
                }
                return Ok(Some(result));
            }
            "response.output_text.delta" => text = field(p, "delta"),
            "response.reasoning_summary_text.delta" if control.is_some_and(|c| c.json) => {
                println!("{}", json!({"type":"reasoning","delta":p["delta"]}));
            }
            "response.reasoning_summary_text.delta" if control.is_some() => {
                let delta = field(p, "delta").unwrap_or_default();
                if let Some(s) = control.and_then(|c| c.acp.as_ref()) {
                    s.text("agent_thought_chunk", delta)
                }
                crate::terminal::thought(delta)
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
                block["input"] = serde_json::from_str(&self.partial)?;
                self.partial.clear();
            }
            "message_delta" => {
                self.message["stop_reason"] = p["delta"]["stop_reason"].clone();
                if let Some(obj) = p["usage"].as_object() {
                    for (k, v) in obj {
                        self.message["usage"][k] = v.clone();
                    }
                }
            }
            "message_stop" => return Ok(Some(self.message.take())),
            _ if p["choices"].is_array() => {
                if p["usage"].is_object() {
                    self.usage = p["usage"].clone();
                }
                let choice = &p["choices"][0];
                if let Some(reason) = field(choice, "finish_reason") {
                    self.finish = Some(reason.into());
                }
                let delta = &choice["delta"];
                self.refused |= field(delta, "refusal").is_some();
                if let Some(piece) =
                    field(delta, "reasoning_content").or_else(|| field(delta, "reasoning"))
                {
                    self.reasoning.push_str(piece);
                }
                self.merge_details(delta);
                text = field(delta, "content");
                for call in delta["tool_calls"].as_array().into_iter().flatten() {
                    let index = call["index"].as_u64().unwrap_or(0);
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
            if let Some(c) = control {
                c.delta(s);
            }
            if p["choices"].is_array() {
                self.text.push_str(s);
            }
        }
        ensure!(self.calls.len() <= 1024, "Too many simultaneous tool calls");
        Ok(None)
    }

    pub fn finish(&mut self) -> Option<Value> {
        let reason = self.finish.take()?;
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
            message["tool_calls"] = json!(self.calls.values().collect::<Vec<_>>());
        }
        Some(json!({"choices":[{"finish_reason":reason,"message":message}],"usage":self.usage}))
    }
}
