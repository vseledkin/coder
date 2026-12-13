//! Translate editor content and session events without dereferencing editor URIs.

// Rust guideline compliant 2026-08-12

use super::Wire;
use crate::{
    auth::{Store, field},
    images,
};
use anyhow::{Context, Result, bail, ensure};
use base64::{Engine, engine::general_purpose::STANDARD};
use serde_json::{Value, json};
use std::{
    cell::RefCell,
    fs,
    io::{BufRead, BufReader},
    path::PathBuf,
};

pub(super) struct Prompt {
    pub text: String,
    pub images: Vec<Vec<u8>>,
}

pub(super) fn parse(blocks: &Value) -> Result<Prompt> {
    let mut texts = vec![];
    let mut images = vec![];
    for block in blocks.as_array().context("Expected content blocks")? {
        let kind = field(block, "type").context("Missing block type")?;
        match kind {
            "text" => texts.push(block["text"].as_str().context("Invalid text")?.to_owned()),
            "resource_link" => texts.push(format!(
                "{}: {}",
                field(block, "name").context("Missing name")?,
                field(block, "uri").context("Missing URI")?
            )),
            "image" | "resource" => {
                let (data, label, key) = if kind == "image" {
                    (block, "image", "data")
                } else {
                    let resource = &block["resource"];
                    let uri = field(resource, "uri").context("Missing URI")?;
                    if let Some(text) = resource["text"].as_str() {
                        texts.push(format!("{uri}:\n{text}"));
                        continue;
                    }
                    (resource, uri, "blob")
                };
                let bytes = STANDARD.decode(field(data, key).context("Missing bytes")?)?;
                let mime = field(data, "mimeType").unwrap_or_default();
                if kind == "resource" && !mime.starts_with("image/") {
                    texts.push(format!("{label}:\n{}", String::from_utf8(bytes)?));
                } else {
                    ensure!(
                        images.len() < 8
                            && bytes.len() as u64 <= images::LIMIT
                            && images::format(&bytes).is_some_and(|(m, _)| m == mime),
                        "Invalid image"
                    );
                    images.push(bytes);
                }
            }
            _ => bail!("Unsupported block"),
        }
    }
    let text = texts.join("\n\n");
    ensure!(
        !text.trim().is_empty() || !images.is_empty(),
        "Empty prompt"
    );
    Ok(Prompt { text, images })
}

pub(crate) struct Sink {
    pub(super) wire: Wire,
    pub(super) sid: String,
    pub cwd: PathBuf,
    pub(super) current: RefCell<(String, String)>,
}
impl Sink {
    fn update(&self, update: Value) {
        self.wire.send(json!({"jsonrpc":"2.0","method":"session/update","params":{"sessionId":self.sid,"update":update}}))
    }
    pub fn text(&self, kind: &str, text: &str) {
        if !text.is_empty() {
            self.update(json!({"sessionUpdate":kind,"content":{"type":"text","text":text}}))
        }
    }
    pub fn start(&self, id: &str, name: &str, args: &Value) {
        *self.current.borrow_mut() = (id.into(), String::new());
        self.update(json!({"sessionUpdate":"tool_call","toolCallId":id,"title":field(args,"description").unwrap_or(name),"kind":if name=="bash"{"execute"}else{"other"},"status":"in_progress","rawInput":args}))
    }
    pub fn progress(&self, text: &str) {
        let mut active = self.current.borrow_mut();
        active.1.push_str(text);
        self.tool(&active.0, &active.1, "in_progress")
    }
    pub fn tool(&self, id: &str, text: &str, status: &str) {
        self.update(json!({"sessionUpdate":"tool_call_update","toolCallId":id,"status":status,"content":[{"type":"content","content":{"type":"text","text":text}}]}))
    }
    pub(super) fn replay(&self, dir: &Store) -> Result<()> {
        let mut entries = vec![];
        let mut offsets = vec![];
        for line in BufReader::new(fs::File::open(dir.0.join("log/journal.jsonl"))?).lines() {
            let Ok(e) = serde_json::from_str::<Value>(&line?) else {
                continue;
            };
            match field(&e, "kind").or_else(|| field(&e, "type")) {
                Some("rewind") => {
                    if let Some(n) = e["users"].as_u64().map(|n| n as usize)
                        && let Some(&at) = offsets.get(n)
                    {
                        entries.truncate(at);
                        offsets.truncate(n);
                    }
                }
                Some("user" | "assistant" | "tool_call" | "tool_result" | "thought") => {
                    if e["kind"] == "user" && e["context_only"] != true {
                        offsets.push(entries.len())
                    }
                    entries.push(e);
                }
                _ => (),
            }
        }
        for e in entries {
            let text = e["text"].as_str().unwrap_or_default();
            let id = field(&e, "call_id").unwrap_or("tool");
            match field(&e, "kind").or_else(|| field(&e, "type")) {
                Some("user") => {
                    self.text("user_message_chunk", text);
                    for name in e["pictures"]
                        .as_array()
                        .into_iter()
                        .flatten()
                        .filter_map(Value::as_str)
                    {
                        if name.contains('/') {
                            continue;
                        }
                        let path = dir.0.join("images").join(name);
                        if path.is_symlink() {
                            continue;
                        }
                        if let Ok(bytes) = images::read(&path)
                            && let Some((mime, _)) = images::format(&bytes)
                        {
                            self.update(json!({"sessionUpdate":"user_message_chunk","content":{"type":"image","mimeType":mime,"data":STANDARD.encode(bytes)}}))
                        }
                    }
                }
                Some("assistant") => self.text("agent_message_chunk", text),
                Some("thought") => self.text("agent_thought_chunk", text),
                Some("tool_call") => self.start(
                    id,
                    field(&e, "tool").unwrap_or("bash"),
                    &e["args"]
                        .as_str()
                        .and_then(|a| serde_json::from_str(a).ok())
                        .unwrap_or_else(|| e["args"].clone()),
                ),
                Some("tool_result") => self.tool(
                    id,
                    field(&e, "result").unwrap_or_default(),
                    if e["exit_code"] == 0 {
                        "completed"
                    } else {
                        "failed"
                    },
                ),
                _ => (),
            }
        }
        Ok(())
    }
}
