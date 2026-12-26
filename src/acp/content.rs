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
    path::{Path, PathBuf},
};

pub(crate) struct Prompt {
    pub text: String,
    pub images: Vec<Vec<u8>>,
}

pub(super) fn parse(blocks: &Value, image_limit: u64) -> Result<Prompt> {
    fn label<'a>(block: &'a Value, key: &str) -> Result<&'a str> {
        field(block, key)
            .filter(|s| !s.contains('\0'))
            .context("Invalid resource label")
    }
    let mut texts = vec![];
    let mut images = vec![];
    for block in blocks.as_array().context("Expected content blocks")? {
        let kind = field(block, "type").context("Missing block type")?;
        match kind {
            "text" => texts.push(block["text"].as_str().context("Invalid text")?.to_owned()),
            "resource_link" => texts.push(format!(
                "{}: {}",
                label(block, "name")?,
                label(block, "uri")?
            )),
            "image" | "resource" => {
                let data = if kind == "image" {
                    block
                } else {
                    &block["resource"]
                };
                let mime = match data.get("mimeType") {
                    Some(_) => label(data, "mimeType")?.to_ascii_lowercase(),
                    None => String::new(),
                };
                let (name, key) = if kind == "image" {
                    ("image", "data")
                } else {
                    let uri = label(data, "uri")?;
                    ensure!(
                        data.get("text").is_some() != data.get("blob").is_some(),
                        "Expected exactly one resource body"
                    );
                    // A binary payload can also be valid UTF-8, e.g. silence.
                    ensure!(
                        !mime.starts_with("audio/") && !mime.starts_with("video/"),
                        "Unsupported media resource"
                    );
                    if let Some(text) = data.get("text") {
                        let text = text.as_str().context("Invalid resource text")?;
                        ensure!(!text.contains('\0'), "Binary resource");
                        texts.push(format!("{uri}:\n{text}"));
                        continue;
                    }
                    (uri, "blob")
                };
                let bytes = STANDARD.decode(field(data, key).context("Missing bytes")?)?;
                if kind == "resource" && !mime.starts_with("image/") {
                    ensure!(!bytes.contains(&0), "Binary resource");
                    texts.push(format!("{name}:\n{}", String::from_utf8(bytes)?));
                } else {
                    ensure!(
                        images.len() < 8
                            && bytes.len() as u64 <= image_limit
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

// Freehand's editor protocol caps command output independently of model context.
const OUTPUT_MAX: usize = 20_000;

fn without_status(text: &str) -> &str {
    let (body, status) = text.rsplit_once('\n').unwrap_or(("", text));
    if status.ends_with(']') && (status.starts_with("[exit ") || status.starts_with("[killed ")) {
        body
    } else {
        text
    }
}

fn tool_output(output: &str, clipped: bool) -> std::borrow::Cow<'_, str> {
    use std::borrow::Cow;
    let len = output.chars().count();
    if len <= OUTPUT_MAX {
        return Cow::Borrowed(output);
    }
    let removed = if clipped {
        "output omitted".to_owned()
    } else {
        let count = crate::history::grouped((len - OUTPUT_MAX) as u64);
        format!("{count} characters")
    };
    let head: String = output.chars().take(OUTPUT_MAX / 2).collect();
    let tail = output
        .chars()
        .skip(len - OUTPUT_MAX / 2)
        .collect::<String>();
    Cow::Owned(format!("{head}\n… {removed} …\n{tail}"))
}

/// Live turn output without tool arguments, results, or reasoning text.
pub(crate) enum Stream<'a> {
    Text(&'a str),
    Thinking,
    ToolStarted(&'static str),
    ToolFinished { success: bool },
    Retry,
}

pub(super) enum Destination {
    Editor(Wire),
    Local(Box<dyn Fn(Stream<'_>) + Send>),
}

pub(crate) struct Sink {
    pub(super) destination: Destination,
    pub(super) sid: String,
    pub cwd: PathBuf,
    pub(super) current: RefCell<Option<(String, String)>>,
}
impl Sink {
    pub(crate) fn local(cwd: PathBuf, emit: impl Fn(Stream<'_>) + Send + 'static) -> Self {
        Self {
            destination: Destination::Local(Box::new(emit)),
            sid: String::new(),
            cwd,
            current: RefCell::default(),
        }
    }
    pub(crate) fn retry(&self) {
        if let Destination::Local(emit) = &self.destination {
            return emit(Stream::Retry);
        }
        self.text(
            "agent_message_chunk",
            "\n\n[Retrying the model request. Partial output may repeat.]\n\n",
        );
    }
    fn update(&self, update: Value) {
        if let Destination::Editor(wire) = &self.destination {
            wire.send(json!({"jsonrpc":"2.0","method":"session/update","params":{"sessionId":self.sid,"update":update}}));
        }
    }
    pub fn text(&self, kind: &str, text: &str) {
        if !text.is_empty() {
            if let Destination::Local(emit) = &self.destination {
                return match kind {
                    "agent_message_chunk" => emit(Stream::Text(text)),
                    "agent_thought_chunk" => emit(Stream::Thinking),
                    _ => (),
                };
            }
            self.update(json!({"sessionUpdate":kind,"content":{"type":"text","text":text}}))
        }
    }
    pub fn start(&self, name: &str, args: &Value) {
        if let Destination::Local(emit) = &self.destination {
            // Only Bash is dispatched natively. Never forward arbitrary tool IDs.
            return emit(Stream::ToolStarted(match name {
                "bash" | "Bash" => "Bash",
                _ => "MCP",
            }));
        }
        self.interrupt_tool();
        // Model call IDs can be reused between prompts and older journals omit them.
        let id = uuid::Uuid::new_v4().simple().to_string();
        self.update(json!({"sessionUpdate":"tool_call","toolCallId":id,"title":field(args,"description").unwrap_or(name),"kind":if name=="bash"{"execute"}else{"other"},"status":"in_progress","rawInput":args}));
        *self.current.borrow_mut() = Some((id, String::new()));
    }
    pub fn progress(&self, text: &str) {
        if let Some((id, output)) = self.current.borrow_mut().as_mut() {
            let room = OUTPUT_MAX.saturating_sub(output.chars().count());
            if room > 0 {
                output.extend(text.chars().take(room));
                self.tool(id, output, "in_progress");
            }
        }
    }
    pub fn finish_tool(
        &self,
        dir: &Store,
        command: Option<&str>,
        result: Option<&str>,
        log: Option<&Path>,
        success: bool,
    ) {
        if let Destination::Local(emit) = &self.destination {
            return emit(Stream::ToolFinished { success });
        }
        if let Some((id, _)) = self.current.take() {
            // The model's clipped preview contains the private log path.
            // Use the same bounded, session-local log reader for live tool
            // completions and journal replay, even after moving a session.
            let from_log;
            let (text, clipped) = match (result, log) {
                (Some(text), _) if !text.contains("; full output: ") => {
                    (without_status(text), false)
                }
                (_, Some(path)) => {
                    from_log = crate::history::tool_log(dir, path, command);
                    from_log
                        .as_ref()
                        .map_or(("[Tool output unavailable]", false), |v| {
                            (v.text.as_str(), v.clipped)
                        })
                }
                (None, None) => ("", false),
                _ => ("[Tool output unavailable]", false),
            };
            self.tool(
                &id,
                &tool_output(text, clipped),
                if success { "completed" } else { "failed" },
            );
        }
    }
    pub fn interrupt_tool(&self) {
        if let Some((id, output)) = self.current.take() {
            self.tool(&id, &output, "failed");
        }
    }
    fn tool(&self, id: &str, text: &str, status: &str) {
        self.update(json!({"sessionUpdate":"tool_call_update","toolCallId":id,"status":status,"content":[{"type":"content","content":{"type":"text","text":text}}]}))
    }
    pub(super) fn replay(&self, dir: &Store, image_limit: u64) -> Result<()> {
        let mut command = None;
        for e in crate::history::timeline(dir)? {
            let text = e["text"].as_str().unwrap_or_default();
            match crate::history::kind(&e) {
                Some("user") if e["context_only"] != true => {
                    self.interrupt_tool();
                    self.text("user_message_chunk", crate::history::user_text(&e));
                    for (mime, bytes) in crate::history::pictures(dir, &e, image_limit) {
                        self.update(json!({"sessionUpdate":"user_message_chunk","content":{"type":"image","mimeType":mime,"data":STANDARD.encode(bytes)}}))
                    }
                }
                Some("interrupt") => self.interrupt_tool(),
                Some("assistant") => {
                    self.interrupt_tool();
                    self.text("agent_message_chunk", text);
                }
                Some("thought" | "reasoning") => self.text("agent_thought_chunk", text),
                Some("tool_call" | "tool_start") => {
                    let args = e["args"]
                        .as_str()
                        .and_then(|a| serde_json::from_str(a).ok())
                        .unwrap_or_else(|| e["args"].clone());
                    command = field(&args, "command").map(str::to_owned);
                    self.start(
                        field(&e, "tool")
                            .or_else(|| field(&e, "name"))
                            .unwrap_or("bash"),
                        &args,
                    );
                }
                Some("tool_result" | "tool_end") => self.finish_tool(
                    dir,
                    command.take().as_deref(),
                    e["result"].as_str(),
                    e["output"].as_str().map(Path::new),
                    e["exit_code"] == 0 && e["killed"] != true,
                ),
                _ => (),
            }
        }
        self.interrupt_tool();
        Ok(())
    }
}
