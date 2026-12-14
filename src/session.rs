//! Persist agent turns and merge transcript edits without losing in-flight tool results.

// Rust guideline compliant 2026-08-12

use crate::history::{self, Record};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{fs, io::ErrorKind, os::unix::fs::DirBuilderExt, path::Path};

use crate::{
    auth::Store,
    config::{ANTHROPIC, RESPONSES, Route},
    project,
    usage::Meter,
};

const PROMPT: &str = include_str!("prompt.md");
const TRANSCRIPT: &str = "transcript.json";

#[derive(Serialize)]
struct Snapshot<'a> {
    items: &'a [Value],
}

#[derive(Deserialize)]
#[serde(untagged)]
enum Edit {
    Snapshot { items: Vec<Value> },
    List(Vec<Value>),
}

#[derive(Deserialize, Serialize)]
struct Checkpoint {
    items: Vec<Value>,
    rollback: Option<Vec<Value>>,
    meta: Value,
    hash: [u8; 32],
    previous_hash: [u8; 32],
    generation: u64,
}

#[derive(Serialize, Deserialize)]
struct Pending {
    generation: u64,
    tail: Vec<Value>,
    usage: Value,
}

pub struct Session {
    pub record: Record,
    pub instructions: String,
    pub items: Vec<Value>,
    pub dir: Store,
    pub meter: Meter,
    _lock: fs::File,
    generation: u64,
    pub extra: Value,
    template: String,
    hash: [u8; 32],
    edits: u64,
    status_line: bool,
    needs_context: bool,
    pub(crate) mcp_refresh: Option<String>,
    pub(crate) anthropic_ends: Vec<usize>,
    rollback: Option<Vec<Value>>,
    json: bool,
}

pub fn message(provider: &str, role: &str, text: &str) -> Value {
    match provider {
        RESPONSES => {
            json!({"type":"message","role":role,"content":[{"type":"input_text","text":text}]})
        }
        ANTHROPIC => json!({"role":"user","content":[{"type":"text","text":text}]}),
        _ => json!({"role":"user","content":text}),
    }
}

fn note(items: &mut Vec<Value>, route: &Route, text: &str) {
    if route.provider == ANTHROPIC
        && let Some(last) = items.last_mut()
        && last["role"] == "user"
        && let Some(blocks) = last["content"].as_array_mut()
    {
        // Preserve the leading tool results required in an Anthropic user turn.
        blocks.push(json!({"type":"text","text":text}));
        return;
    }
    items.push(message(&route.provider, "developer", text));
}

const GOOD: &str = ".state/transcript.last_good.json";
pub fn hex(bytes: &[u8]) -> String {
    use std::fmt::Write;
    let mut out = String::new();
    for b in bytes {
        let _ = write!(out, "{b:02x}");
    }
    out
}
const STATE: &str = ".state/checkpoint.json";
const PENDING: &str = ".state/pending.json";

fn read<T: serde::de::DeserializeOwned>(dir: &Store, path: &str) -> Result<T> {
    let raw = fs::read(dir.0.join(path)).with_context(|| format!("Cannot read {path}"))?;
    serde_json::from_slice(&raw).with_context(|| format!("Invalid {path}"))
}

fn instructions(
    route: &Route,
    dir: &Path,
    agent: bool,
    template: &str,
    progress: bool,
) -> Result<String> {
    if !agent {
        return Ok(
            "You are Coder. No tools are available. Answer the user's request directly.".into(),
        );
    }
    let image = match route.provider.as_str() {
        RESPONSES => "an input_image part",
        ANTHROPIC => "an image block",
        _ => "an image_url part",
    };
    let prompt = if progress {
        format!("{template}\n{}", include_str!("progress.md"))
    } else {
        template.into()
    };
    Ok(prompt.replace("{image_part}", image).replace(
        "{transcript_path}",
        dir.join(TRANSCRIPT)
            .to_str()
            .context("Session path must be UTF-8")?,
    ))
}

const MODEL_FIELDS: [&str; 4] = [
    "context_window",
    "max_output_tokens",
    "request_extra",
    "service_tier",
];

fn apply_model(config: &mut Value, model: &str) {
    // Resolve each switch against the original connection, never the preceding model.
    for key in MODEL_FIELDS {
        config[key] = config["model_options"][model]
            .get(key)
            .filter(|v| !v.is_null())
            .unwrap_or(&config["model_defaults"][key])
            .clone();
    }
}

impl Session {
    pub fn change_model(&mut self, store: &Store, route: &mut Route, explicit_effort: bool) {
        let cfg = &mut self.record.config;
        apply_model(cfg, &route.model);
        if !explicit_effort {
            if let Some(effort) = cfg["model_options"][&route.model]["reasoning_effort"]
                .as_str()
                .or_else(|| cfg["model_defaults"]["reasoning_effort"].as_str())
            {
                route.effort = effort.into();
            }
            crate::catalog::fit(store, route);
        }
        let totals = self.meter.meta();
        self.meter = Meter::new(store, &route.model, cfg);
        self.meter.resume(&totals);
        cfg["context_window"] = self.meter.meta()["context_window"].clone();
    }

    pub fn partial(&mut self, route: &Route, text: &str) -> Result<()> {
        let mut item = json!({"role":"assistant","content":text});
        if route.provider == RESPONSES {
            item = json!({"type":"message","role":"assistant","content":[{"type":"output_text","text":text,"annotations":[]}]});
        }
        self.items.push(item);
        self.save("interrupted")
    }
    pub fn open(
        store: &Store,
        settings: &Value,
        mut record: Record,
        resume: bool,
        json: bool,
    ) -> Result<Self> {
        let dir = Store(store.0.canonicalize()?.join("sessions").join(&record.id));
        if !resume {
            fs::DirBuilder::new()
                .recursive(true)
                .mode(0o700)
                .create(dir.0.join(".state"))?;
        }
        let lock = history::lock(&dir)?;
        fs::create_dir_all(dir.0.join("log/outputs"))?;
        let route = &record.route;
        let interactive = record.info["interactive"] == true;
        for key in [
            "compaction",
            "pricing_per_token",
            "shell_environment_policy",
            "bash_timeout_s",
            "request_max_retries",
            "stream_max_retries",
            "stream_idle_timeout_ms",
            "send_reasoning",
            "mid_turn_steering",
            "retry_budget_s",
            "status_line",
            "progress_updates",
            "max_cost_usd",
        ] {
            if record.config.get(key).is_none() && !settings[key].is_null() {
                record.config[key] = settings[key].clone();
            }
        }
        if !record.config["model_defaults"].is_object() {
            let cfg = &mut record.config;
            let same = crate::auth::field(settings, "provider").unwrap_or(RESPONSES)
                == route.provider
                || settings["gateway"].is_object();
            if same && !resume {
                cfg["model_options"] = settings["model_options"].clone();
            }
            let mut defaults = json!({});
            for key in MODEL_FIELDS {
                defaults[key] = cfg.get(key).cloned().unwrap_or_else(|| {
                    if same {
                        settings[key].clone()
                    } else {
                        Value::Null
                    }
                });
            }
            if cfg["model_options"]
                .as_object()
                .is_some_and(|v| !v.is_empty())
            {
                defaults["reasoning_effort"] = json!(
                    settings["reasoning_effort"]
                        .as_str()
                        .unwrap_or(crate::config::EFFORT)
                );
            }
            cfg["model_defaults"] = defaults;
            if !resume {
                apply_model(cfg, &route.model);
            }
        }
        if record.config.get("progress_updates").is_none() {
            record.config["progress_updates"] = json!(interactive);
        }
        if record.config.get("project_instructions").is_none() {
            record.config["project_instructions"] =
                json!(project::Project::at(&record.cwd)?.trusted(settings));
        }
        let template = if resume && record.agent && dir.0.join("prompt.md").is_file() {
            fs::read_to_string(dir.0.join("prompt.md"))?
        } else if interactive {
            format!(
                "{PROMPT}\nThis is an interactive session with a person. A reply without a tool call ends your turn and is shown to them; their next message continues the session.\n"
            )
        } else {
            PROMPT.into()
        };
        let instructions = instructions(
            route,
            &dir.0,
            record.agent,
            &template,
            record.config["progress_updates"] == true,
        )?;
        let meter = Meter::new(store, &route.model, &record.config);
        let status_line = record.config["status_line"] != false;
        let extra =
            json!({"t0":crate::auth::now(),"session_id":record.id,"tool_calls":0,"bash_calls":0});
        if record.config["context_window"].is_null() {
            record.config["context_window"] = meter.meta()["context_window"].clone();
        }
        let mut s = Self {
            record,
            dir,
            _lock: lock,
            instructions,
            meter,
            items: Vec::new(),
            hash: [0; 32],
            edits: 0,
            generation: 0,
            status_line,
            extra,
            template,
            needs_context: false,
            mcp_refresh: None,
            anthropic_ends: Vec::new(),
            rollback: None,
            json,
        };
        if resume {
            s.load_shared()?;
        } else {
            s.write_prompt()?;
            s.save("ready")?;
            s.record.save(&s.dir)?;
        }
        s.log(json!({"type":"session","schema":1,"id":s.record.id,"path":s.dir.0,"version":env!("CARGO_PKG_VERSION"),"resumed":resume}))?;
        if resume && s.dir.0.join(PENDING).exists() {
            let pending: Pending = read(&s.dir, PENDING)?;
            if pending.generation == s.generation {
                s.finish_turn(&s.record.route.clone(), pending.tail, &pending.usage, false)?;
                s.log(json!({"type":"recovery","reason":"interrupted tool call"}))?;
                ui_eprintln!("Recovered interrupted tool calls without running them again.");
            } else {
                fs::remove_file(s.dir.0.join(PENDING))?;
            }
        }
        if resume {
            s.repair_pairs()?;
        }
        if s.record.agent && !crate::terminal::enabled() {
            ui_eprintln!("Transcript: {}", s.dir.0.join(TRANSCRIPT).display());
        }
        Ok(s)
    }

    // Permission comes from this invocation. It must never be granted by the transcript.
    pub fn set_bash(&mut self, enabled: bool) -> Result<()> {
        if self.record.agent != enabled {
            self.needs_context = enabled;
            self.record.agent = enabled;
            self.instructions = instructions(
                &self.record.route,
                &self.dir.0,
                enabled,
                &self.template,
                self.record.config["progress_updates"] == true,
            )?;
        }
        Ok(())
    }

    pub fn fork(&self, store: &Store, settings: &Value, json: bool) -> Result<Self> {
        let mut record = Record::new(
            &self.record.route,
            self.record.agent,
            self.record.project.clone(),
            &self.record.title,
        )?;
        record.cwd = self.record.cwd.clone();
        record.config = self.record.config.clone();
        if !record.title.ends_with("(branch)") {
            record.title.push_str(" (branch)");
        }
        record.info["interactive"] = self.record.info["interactive"].clone();
        if let Some(tree) = self.record.info.get("worktree") {
            record.info["worktree"] = tree.clone();
        }
        let mut copy = Self::open(store, settings, record, false, json)?;
        copy.needs_context = self.needs_context;
        copy.extra = self.extra.clone();
        copy.extra["session_id"] = json!(copy.record.id);
        copy.extra["finish_summary"] = Value::Null;
        copy.edits = self.edits;
        copy.meter.resume(&self.meter.meta());
        if self.dir.0.join("images").is_dir() {
            let folder = copy.dir.0.join("images");
            fs::create_dir_all(&folder)?;
            for item in fs::read_dir(self.dir.0.join("images"))? {
                let item = item?;
                if item.file_type()?.is_file() {
                    fs::copy(item.path(), folder.join(item.file_name()))?;
                }
            }
        }
        copy.template = self.template.replace(
            &self.dir.0.to_string_lossy().to_string(),
            &copy.dir.0.to_string_lossy(),
        );
        copy.instructions = self.instructions.replace(
            &self.dir.0.to_string_lossy().to_string(),
            &copy.dir.0.to_string_lossy(),
        );
        copy.write_prompt()?;
        for path in ["messages.json", "log/journal.jsonl", "snapshots.json"] {
            if self.dir.0.join(path).is_file()
                && !(path == "snapshots.json" && self.dir.0.join("snapshots.git/HEAD").exists())
            {
                fs::copy(self.dir.0.join(path), copy.dir.0.join(path))?;
            }
        }
        copy.log(json!({"type":"fork_origin"}))?;
        copy.items = self.items.clone();
        copy.rollback = self.rollback.clone();
        if let Ok(bytes) = fs::read(self.dir.0.join("task.md")) {
            copy.dir.write("task.md", &bytes)?;
        }
        copy.log(json!({"type":"fork","parent":self.record.id}))?;
        copy.save("idle")?;
        Ok(copy)
    }

    pub fn path(&self) -> Option<&Path> {
        self.record.agent.then_some(&self.dir.0)
    }
    pub fn log(&self, mut event: Value) -> Result<()> {
        event["time"] = json!(chrono::Utc::now().timestamp());
        event["ts"] = json!(crate::auth::now());
        if event.get("turn").is_none() {
            event["turn"] = self.meter.meta()["turn"].clone();
        }
        let kind = match event["type"].as_str().unwrap_or_default() {
            "model_call" => "request_start",
            "usage" => "model_call",
            "tool_start" => "tool_call",
            "tool_end" => "tool_result",
            "result" => "finish",
            other => other,
        };
        event["kind"] = json!(kind);
        if event["kind"] == "tool_call" {
            event["tool"] = event["name"].clone();
            event["args"] = json!(event["args"].to_string());
        }
        history::journal(&self.dir, &event)?;
        if self.json {
            ui_println!("{event}");
        }
        Ok(())
    }

    pub fn user(
        &mut self,
        store: &Store,
        settings: &Value,
        route: &Route,
        text: &str,
        attachments: Option<&crate::images::Drops>,
    ) -> Result<()> {
        let mut images = Vec::new();
        if let Some(drops) = attachments {
            let mut seen = std::collections::HashSet::new();
            for (span, path) in crate::images::references(text) {
                let raw = path.to_str().context("Expected a UTF-8 image path")?;
                if let Some(bytes) = drops.get(raw) {
                    if seen.insert(path.canonicalize().unwrap_or_else(|_| path.to_owned())) {
                        images.push(bytes.clone());
                    }
                    continue;
                }
                let escaped = !text[span][1..].starts_with(['"', '\'']);
                let resolved = crate::images::resolve(raw, escaped);
                let path = resolved
                    .as_deref()
                    .map(std::path::Path::new)
                    .unwrap_or(path);
                if seen.insert(path.canonicalize().unwrap_or_else(|_| path.to_owned())) {
                    let bytes = crate::images::read(path)
                        .with_context(|| format!("Cannot attach {}", path.display()))?;
                    ensure!(
                        crate::images::format(&bytes).is_some(),
                        "Expected a PNG, JPEG, GIF or WebP image"
                    );
                    images.push(bytes);
                }
            }
            for path in crate::images::mentioned(text) {
                if !seen.insert(path.canonicalize().unwrap_or_else(|_| path.clone())) {
                    continue;
                }
                match crate::images::read(&path) {
                    Ok(bytes) if crate::images::format(&bytes).is_some() => images.push(bytes),
                    _ => ui_eprintln!("Could not attach {} (invalid or too large)", path.display()),
                }
            }
        }
        self.submit(store, settings, route, text, &images)
    }

    pub(crate) fn submit(
        &mut self,
        store: &Store,
        settings: &Value,
        route: &Route,
        text: &str,
        images: &[Vec<u8>],
    ) -> Result<()> {
        self.record_input(store, settings, route, text, images, false)
    }
    pub fn submit_steered(
        &mut self,
        store: &Store,
        settings: &Value,
        route: &Route,
        text: &str,
    ) -> Result<()> {
        self.record_input(store, settings, route, text, &[], true)
    }
    fn record_input(
        &mut self,
        store: &Store,
        settings: &Value,
        route: &Route,
        text: &str,
        images: &[Vec<u8>],
        steered: bool,
    ) -> Result<()> {
        self.prepare(route)?;
        let task = if (self.items.is_empty() || self.needs_context) && self.record.agent {
            project::task(store, settings, &self.record.cwd, text)?
        } else if let Some(note) = self.mcp_refresh.take() {
            format!("{note}\n\n{text}")
        } else {
            text.into()
        };
        if self.items.is_empty() {
            self.dir.write("task.md", task.as_bytes())?;
            if self.record.title.is_empty() {
                self.record.title = history::clip_title(text);
            }
        }
        let mut item = message(&route.provider, "user", &task);
        let pictures = images
            .iter()
            .map(|bytes| crate::images::attach(&self.dir, bytes, &route.provider, &mut item))
            .collect::<Result<Vec<_>>>()?;
        let count = pictures.len() as u64;
        if count > 0 {
            self.extra["images"] = json!(self.extra["images"].as_u64().unwrap_or_default() + count);
        }
        if let Some(previous) = &mut self.rollback {
            previous.push(item.clone());
        }
        if self.record.agent {
            self.write_prompt()?;
        }
        let mut messages: Vec<Value> = self.dir.read("messages.json", vec![])?;
        messages.push(
            json!({"items":self.items.len(),"commit":null,"text":text,"time":crate::auth::now()}),
        );
        self.dir
            .write("messages.json", &serde_json::to_vec_pretty(&messages)?)?;
        self.record.route = route.clone();
        self.needs_context = false;
        self.items.push(item);
        self.record.updated = chrono::Utc::now().timestamp_millis();
        self.record.save(&self.dir)?;
        self.log(
            json!({"type":"user","text":text,"images":count,"pictures":pictures,"steered":steered}),
        )?;
        self.save("running")
    }

    pub fn rewind_target(&self, index: usize) -> Result<(usize, String)> {
        let records: Vec<Value> = self.dir.read("messages.json", vec![])?;
        let record = records.get(index).context("No such message")?;
        let at = record["items"].as_u64().context("No message position")? as usize;
        let text = record["text"]
            .as_str()
            .context("No recorded text")?
            .to_owned();
        let snippet: String = text.chars().take(200).collect();
        ensure!(
            self.items.get(at).is_some_and(|item| item["role"] == "user"
                && item["content"]
                    .as_str()
                    .or_else(|| item["content"][0]["text"].as_str())
                    .is_some_and(|t| t.contains(&snippet))),
            "That message is no longer in the transcript"
        );
        Ok((at, text))
    }
    pub fn rewind(&mut self, index: usize) -> Result<String> {
        let (at, text) = self.rewind_target(index)?;
        let mut records: Vec<Value> = self.dir.read("messages.json", vec![])?;
        self.dir.write(
            &format!("log/outputs/rewind-{}.json", uuid::Uuid::new_v4()),
            &serde_json::to_vec(&Snapshot { items: &self.items })?,
        )?;
        records.truncate(index);
        self.items.truncate(at);
        self.anthropic_ends.clear();
        self.rollback = None;
        self.extra["compaction_usage"] = Value::Null;
        self.save("idle")?;
        self.dir
            .write("messages.json", &serde_json::to_vec_pretty(&records)?)?;
        self.log(json!({"type":"rewind","users":index}))?;
        Ok(text)
    }

    pub fn shell_context(&mut self, r: &Route, command: &str, result: &str) -> Result<()> {
        self.prepare(r)?;
        let text = format!("$ {command}\n{result}");
        self.items.push(message(&r.provider, "user", &text));
        self.log(json!({"type":"user","context_only":true,"text":text}))?;
        self.save("idle")
    }

    pub fn pending(&self, tail: &[Value], usage: &Value) -> Result<()> {
        self.dir.write(
            PENDING,
            &serde_json::to_vec(&json!({"generation":self.generation,"tail":tail,"usage":usage}))?,
        )
    }

    fn write_prompt(&self) -> Result<()> {
        let prompt = if self.record.agent {
            &self.template
        } else {
            &self.instructions
        };
        self.dir
            .write("prompt.md", prompt.trim_end_matches('\n').as_bytes())
    }

    fn load_shared(&mut self) -> Result<()> {
        let mut meta: Value = self.dir.read(".state/meta.json", json!({}))?;
        ensure!(meta.is_object(), "Invalid session metadata");
        let raw = fs::read(self.dir.0.join(TRANSCRIPT)).ok();
        let hash = raw.as_deref().map(|r| <[u8; 32]>::from(Sha256::digest(r)));
        // The extra transaction is present only during an interrupted write or on older Rust sessions.
        if self.dir.0.join(STATE).exists() {
            let state: Checkpoint = read(&self.dir, STATE)?;
            if hash.is_none() || hash == Some(state.previous_hash) || hash == Some(state.hash) {
                self.items = state.items;
                self.rollback = state.rollback;
                self.meter.resume(&state.meta);
                self.edits = state.meta["transcript_edits"].as_u64().unwrap_or_default();
                self.generation = state.generation;
                self.hash = state.hash;
                self.extra = state.meta;
                self.write_transcript()?;
                self.write_good()?;
                self.save_meta("idle")?;
                fs::remove_file(self.dir.0.join(STATE))?;
                return Ok(());
            }
            fs::remove_file(self.dir.0.join(STATE))?;
        }
        let good = || -> Result<Vec<Value>> {
            let Edit::Snapshot { items } = read(&self.dir, GOOD)? else {
                anyhow::bail!("Invalid last good transcript")
            };
            Ok(items)
        };
        let parsed = raw
            .as_ref()
            .and_then(|r| serde_json::from_slice::<Edit>(r).ok());
        self.items = match parsed {
            Some(Edit::Snapshot { items } | Edit::List(items)) => items,
            None if raw.is_none() && meta["turn"].as_u64().unwrap_or(0) == 0 => vec![],
            None => good().context("Cannot recover malformed session transcript")?,
        };
        self.hash = hash.unwrap_or_default();
        if meta["transcript_edit_pending"] == true
            || meta["transcript_sha"]
                .as_str()
                .is_some_and(|v| v != hex(&self.hash))
        {
            self.rollback = good().ok();
        }
        if !meta["turn"].is_null() {
            self.meter.resume(&meta);
        }
        self.edits = meta["transcript_edits"].as_u64().unwrap_or_default();
        self.generation = meta["generation"].as_u64().unwrap_or_default();
        self.extra
            .as_object_mut()
            .context("Invalid session state")?
            .append(meta.as_object_mut().context("Invalid session metadata")?);
        if raw.is_none() {
            self.save("idle")?;
        }
        Ok(())
    }

    // Upstream can stop after persisting a tool call but before its result.
    fn repair_pairs(&mut self) -> Result<()> {
        let present: std::collections::HashSet<_> = self
            .items
            .iter()
            .flat_map(|v| crate::compaction::ids(v).1)
            .collect();
        let mut additions = Vec::new();
        let mut count = 0;
        for (i, item) in self.items.iter().enumerate() {
            let mut blocks = vec![];
            for id in crate::compaction::ids(item).0 {
                if present.contains(id) {
                    continue;
                }
                count += 1;
                let missing = "[harness] Interrupted before a result was recorded. Check side effects before retrying.";
                match self.record.route.provider.as_str(){
                    RESPONSES=>{
                        let mut at=i+1;
                        while at<self.items.len() && matches!(self.items[at]["type"].as_str(),Some("function_call"|"function_call_output")){at+=1;}
                        additions.push((at,json!({"type":"function_call_output","call_id":id,"output":missing})));
                    }
                    ANTHROPIC=>blocks.push(json!({"type":"tool_result","tool_use_id":id,"content":missing,"is_error":true})),
                    _=>additions.push((i+1,json!({"role":"tool","tool_call_id":id,"content":missing}))),
                }
            }
            if !blocks.is_empty() {
                additions.push((i + 1, json!({"role":"user","content":blocks})));
            }
        }
        if count > 0 {
            for (i, v) in additions.into_iter().rev() {
                if self.record.route.provider == ANTHROPIC
                    && self
                        .items
                        .get(i)
                        .is_some_and(|e| e["content"][0]["type"] == "tool_result")
                {
                    let mut content = v["content"].as_array().cloned().unwrap_or_default();
                    content.extend(
                        self.items[i]["content"]
                            .as_array()
                            .into_iter()
                            .flatten()
                            .cloned(),
                    );
                    self.items[i]["content"] = json!(content);
                } else {
                    self.items.insert(i, v);
                }
            }
            self.save("idle")?;
            self.log(json!({"type":"tool_result_repair","added":count}))?;
        }
        Ok(())
    }

    fn write_good(&self) -> Result<()> {
        let items = self.rollback.as_ref().unwrap_or(&self.items);
        self.dir
            .write(GOOD, &serde_json::to_vec_pretty(&Snapshot { items })?)
    }

    pub fn result(&mut self, status: &str, summary: &str, interactive: bool) -> Result<()> {
        let status = if interactive && status == "done" {
            "idle"
        } else {
            status
        };
        self.extra["finish_summary"] = if status == "idle" {
            Value::Null
        } else {
            json!(summary)
        };
        if !interactive {
            self.dir.write(
                "log/result.md",
                format!("# {status}\n\n{summary}").as_bytes(),
            )?;
        }
        self.save_meta(status)
    }

    fn write_transcript(&self) -> Result<()> {
        self.dir.write(
            TRANSCRIPT,
            &serde_json::to_vec_pretty(&Snapshot { items: &self.items })?,
        )
    }

    fn save(&mut self, status: &str) -> Result<()> {
        let raw = serde_json::to_vec_pretty(&Snapshot { items: &self.items })?;
        let previous_hash = self.hash;
        self.hash = Sha256::new()
            .chain_update(&raw)
            .chain_update(b"\n")
            .finalize()
            .into();
        self.generation += 1;
        #[derive(Serialize)]
        struct Save<'a> {
            items: &'a [Value],
            rollback: &'a Option<Vec<Value>>,
            meta: Value,
            hash: [u8; 32],
            previous_hash: [u8; 32],
            generation: u64,
        }
        let state = Save {
            items: &self.items,
            rollback: &self.rollback,
            meta: self.meta(status),
            hash: self.hash,
            previous_hash,
            generation: self.generation,
        };
        self.dir.write(STATE, &serde_json::to_vec(&state)?)?;
        self.dir.write(TRANSCRIPT, &raw)?;
        self.write_good()?;
        self.save_meta(status)?;
        fs::remove_file(self.dir.0.join(STATE))?;
        Ok(())
    }

    fn meta(&self, status: &str) -> Value {
        let mut meta = self.extra.clone();
        if let (Some(map), Some(totals)) = (meta.as_object_mut(), self.meter.meta().as_object()) {
            map.extend(totals.clone());
        }
        if meta["cost_usd"].is_null() {
            meta["cost_usd"] = json!(0.0);
        }
        if meta["last_context_tokens"].is_null() {
            meta["last_context_tokens"] = json!(0);
        }
        if meta["t0"].is_null() {
            meta["t0"] = json!(crate::auth::now());
        }
        meta["generation"] = json!(self.generation);
        meta["transcript_sha"] = json!(hex(&self.hash));
        meta["status"] = json!(status);
        meta["transcript_edits"] = json!(self.edits);
        meta["transcript_edit_pending"] = json!(self.rollback.is_some());
        meta
    }

    pub fn save_meta(&self, status: &str) -> Result<()> {
        self.dir.write(
            ".state/meta.json",
            &serde_json::to_vec_pretty(&self.meta(status))?,
        )
    }
    fn edit(&mut self) -> Result<Option<String>> {
        let raw = match fs::read(self.dir.0.join(TRANSCRIPT)) {
            Ok(bytes) => bytes,
            Err(e) if e.kind() == ErrorKind::NotFound => {
                return Ok(Some(
                    "[harness] transcript.json was missing. Kept previous context.".into(),
                ));
            }
            Err(e) => return Err(e.into()),
        };
        if Sha256::digest(&raw)[..] == self.hash {
            return Ok(None);
        }
        let parsed = serde_json::from_slice::<Edit>(&raw);
        let items = match parsed {
            Ok(Edit::Snapshot { items } | Edit::List(items)) if items.iter().all(Value::is_object) => items,
            _ => return Ok(Some(
                "[harness] transcript.json could not be loaded. Expected a list of objects under items. Kept previous context.".into()
            )),
        };
        let old = std::mem::replace(&mut self.items, items);
        let before = old.len();
        self.rollback.get_or_insert(old);
        self.anthropic_ends.clear();
        self.edits += 1;
        self.log(json!({"type":"context_edit","before":before,"after":self.items.len()}))?;
        Ok(Some(format!(
            "[harness] loaded your edited transcript.json ({before} -> {} items).",
            self.items.len()
        )))
    }

    pub fn prepare(&mut self, route: &Route) -> Result<()> {
        if let Some(text) = self.edit()? {
            note(&mut self.items, route, &text);
            self.save("running")?;
        }
        Ok(())
    }

    pub(crate) fn discard_rejected_reasoning(&mut self, provider: &str) -> Result<bool> {
        fn strip(items: &mut Vec<Value>, provider: &str) -> usize {
            if provider == RESPONSES {
                let before = items.len();
                items.retain(|v| v["type"] != "reasoning" || v["encrypted_content"].is_null());
                return before - items.len();
            }
            let mut count = 0;
            if provider == ANTHROPIC {
                for item in items.iter_mut().filter(|m| m["role"] == "assistant") {
                    if let Some(blocks) = item["content"].as_array_mut() {
                        let before = blocks.len();
                        blocks.retain(|b| {
                            !matches!(
                                crate::auth::field(b, "type"),
                                Some("thinking" | "redacted_thinking")
                            )
                        });
                        count += before - blocks.len();
                    }
                }
            }
            count
        }
        let removed = strip(&mut self.items, provider);
        if removed == 0 {
            return Ok(false);
        }
        if let Some(previous) = self.rollback.as_mut() {
            strip(previous, provider);
        }
        self.log(json!({"type":"reasoning_recovery","count":removed}))?;
        self.save("running")?;
        Ok(true)
    }

    pub fn remove_images(&mut self, route: &Route) -> Result<bool> {
        fn strip(parts: &mut Value, provider: &str) -> usize {
            let mut removed = 0;
            for part in parts.as_array_mut().into_iter().flatten() {
                match crate::auth::field(part, "type") {
                    Some("image" | "input_image" | "image_url") => {
                        *part = json!({"type":if provider==RESPONSES{"input_text"}else{"text"},"text":"[Image removed because the API rejected it as invalid image data. Ask for a replacement if needed.]"});
                        removed += 1;
                    }
                    Some("tool_result") if provider == ANTHROPIC => {
                        removed += strip(&mut part["content"], provider)
                    }
                    _ => {}
                }
            }
            removed
        }
        let removed: usize = self
            .items
            .iter_mut()
            .filter(|i| i.is_object() && (i["role"] == "user" || route.provider == ANTHROPIC))
            .map(|i| strip(&mut i["content"], &route.provider))
            .sum();
        if removed == 0 {
            return Ok(false);
        }
        self.log(json!({"type":"image_recovery","count":removed}))?;
        self.save("running")?;
        ui_eprintln!("The provider rejected image data. Retrying without {removed} image(s).");
        Ok(true)
    }

    pub fn restore(&mut self, route: &Route) -> Result<bool> {
        let Some(previous) = self.rollback.take() else {
            return Ok(false);
        };
        self.items = previous;
        note(
            &mut self.items,
            route,
            "[harness] The API rejected your edited transcript. The last accepted transcript was restored with the current tool results.",
        );
        self.save("running")?;
        Ok(true)
    }

    pub fn account(&mut self, route: &Route, usage: &Value, summary: bool) -> Result<()> {
        let before = self.meter.meta();
        self.meter.record(usage, summary);
        let after = self.meter.meta();
        let delta = |k: &str| {
            after[k]
                .as_u64()
                .unwrap_or_default()
                .saturating_sub(before[k].as_u64().unwrap_or_default())
        };
        let cost = after["cost_usd"]
            .as_f64()
            .zip(before["cost_usd"].as_f64())
            .map(|(a, b)| a - b);

        let mut event = json!({"type":"usage","request_model":route.model,"model":route.model,"input_tokens":delta("input_tokens"),"cached_tokens":delta("cached_tokens"),"output_tokens":delta("output_tokens"),"input":delta("input_tokens"),"output":delta("output_tokens"),"cost_usd":cost,"turn":after["turn"]});
        if summary {
            event["purpose"] = json!("compaction");
        }
        self.log(event)?;

        Ok(())
    }

    pub fn replace_history(&mut self, items: Vec<Value>) -> Result<std::path::PathBuf> {
        ensure!(
            Sha256::digest(fs::read(self.dir.0.join(TRANSCRIPT))?)[..] == self.hash,
            "Transcript changed during compaction"
        );
        let path = format!(
            "log/outputs/compaction-{:04}-{}.json",
            self.meter.meta()["turn"].as_u64().unwrap_or_default(),
            &uuid::Uuid::new_v4().simple().to_string()[..8]
        );
        self.dir.write(
            &path,
            &serde_json::to_vec_pretty(&Snapshot { items: &self.items })?,
        )?;
        let old = std::mem::replace(&mut self.items, items);
        self.rollback.get_or_insert(old);
        self.anthropic_ends.clear();
        self.extra["compaction_usage"] = Value::Null;
        self.save("running")?;
        Ok(self.dir.0.join(path))
    }

    pub fn finish_turn(
        &mut self,
        route: &Route,
        tail: Vec<Value>,
        usage: &Value,
        done: bool,
    ) -> Result<()> {
        self.rollback = None;
        let notice = self.edit()?;
        if let Some(previous) = &mut self.rollback {
            previous.extend_from_slice(&tail);
        }
        self.items.extend(tail);
        if let Some(text) = notice {
            note(&mut self.items, route, &text);
        }
        self.account(route, usage, false)?;
        let line = self.meter.line();
        if self.record.agent && self.status_line {
            note(&mut self.items, route, &line);
            if let Some(previous) = &mut self.rollback {
                note(previous, route, &line);
            }
        }
        if self.record.agent {
            ui_eprintln!("{line}");
        }
        self.save(if done { "done" } else { "running" })?;
        if self.dir.0.join(PENDING).exists() {
            fs::remove_file(self.dir.0.join(PENDING))?;
        }
        Ok(())
    }
}
