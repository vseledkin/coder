//! Persist agent turns and merge transcript edits without losing in-flight tool results.

// Rust guideline compliant 2026-08-12

mod attachments;
mod billing;
mod edits;
mod pairs;
#[cfg(test)]
mod publication;
mod recovery;
mod returned;
mod rewind;
mod shared;
pub(crate) use shared::Refresh;
pub(crate) mod task;

use self::recovery::Recovery;
use crate::history::{self, Record, files, session_json};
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

const CHAT_PROMPT: &str =
    "You are Coder. No tools are available. Answer the user's request directly.";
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
    migration: Option<Migration>,
}

#[derive(Deserialize, Serialize)]
struct Migration {
    id: String,
    messages: Vec<Value>,
}

impl Migration {
    fn save_offsets(&self, dir: &Store) -> Result<()> {
        if !self.messages.is_empty() {
            dir.write("messages.json", &serde_json::to_vec_pretty(&self.messages)?)?;
        }
        Ok(())
    }
}

#[derive(Debug)]
pub(crate) struct UnverifiedPrefix;

impl std::fmt::Display for UnverifiedPrefix {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Cannot verify the last good transcript for the pending turn or interrupted save. Restore the original transcript before reopening.")
    }
}

impl std::error::Error for UnverifiedPrefix {}

#[derive(Debug)]
pub(crate) struct SwitchFailed;

impl std::fmt::Display for SwitchFailed {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Could not persist the switch. Reopen the chat to recover its committed state.")
    }
}

#[derive(Serialize, Deserialize)]
struct Pending {
    generation: u64,
    tail: Vec<Value>,
    usage: Value,
    billing: Option<crate::usage::BillingBasis>,
    stamp: Option<billing::Stamp>,
    // Older pending files have only the tail and usage. Their transcript
    // cannot tell us which calls actually reached a shell.
    tool_calls: Option<u64>,
    bash_calls: Option<u64>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum OpenMode<'a> {
    New,
    Resume,
    Fork,
    Task(&'a Path),
}

/// A slash command commits a selection. A launch argument belongs to this run.
enum ModelSelection<'a> {
    Connection(&'a Value),
    Preference,
    ForRun,
}

#[derive(Default, Clone)]
pub(crate) struct RunOptions {
    pub model: Option<String>,
    pub effort: Option<String>,
}

#[derive(Clone, Copy)]
pub(crate) enum Delivery<'a> {
    Turn,
    Command(&'a str),
    Followup(&'a [crate::terminal::Input]),
    Queued { steered: bool, shell: bool },
}

pub struct Session {
    pub record: Record,
    pub resumed: bool,
    run_options: RunOptions,
    trace: std::sync::OnceLock<Option<std::sync::Arc<crate::trace::Trace>>>,
    pub instructions: String,
    pub items: Vec<Value>,
    pub dir: Store,
    pub meter: Meter,
    pub(crate) goal: Option<crate::goal::Goal>,
    pending_stamp: Option<billing::Stamp>,
    published: Option<returned::Published>,
    checkpoint_failed: bool,
    // Only during open, until merge or the between-turn edit report.
    unrecorded_edit: Option<edits::Footprint>,
    task_store: bool,
    pub(crate) checkpoints: crate::snapshots::Checkpoints,
    lock: history::SessionLock,
    generation: u64,
    pub extra: Value,
    template: String,
    prompt_hash: Option<[u8; 32]>,
    saved_bytes: usize,
    /// Only for display until the next provider reply reports actual usage.
    pub(crate) context_estimate: Option<u64>,
    hash: [u8; 32],
    edits: u64,
    status_line: bool,
    needs_context: bool,
    pub(crate) mcp_refresh: Option<String>,
    pub(crate) clients: crate::sdk::Clients,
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

/// Append a provider-native harness note, keeping tool results together.
pub(crate) fn note(items: &mut Vec<Value>, route: &Route, text: &str) {
    if route.provider == ANTHROPIC
        && crate::anthropic::takes_system(&crate::anthropic::model_name(&route.model))
        && let Some(last) = items.last_mut()
    {
        if last["role"] == "system"
            && let Some(prior) = last["content"].as_str()
        {
            last["content"] = json!(format!("{prior}\n{text}"));
            return;
        }
        if last["role"] == "user" {
            items.push(json!({"role":"system","content":text}));
            return;
        }
    }
    items.push(message(&route.provider, "developer", text));
}

const GOOD: &str = ".state/transcript.last_good.json";

fn rejection_reason(status: u16) -> String {
    if status == 200 {
        "stream validation".into()
    } else {
        format!("HTTP {status}")
    }
}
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
    let raw = files::read(dir, path).with_context(|| format!("Cannot read {path}"))?;
    serde_json::from_slice(&raw).with_context(|| format!("Invalid {path}"))
}

fn stored_prompt(dir: &Store) -> Result<Option<String>> {
    match files::text(dir, "prompt.md") {
        Ok(template) => Ok(Some(template)),
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e.into()),
    }
}

fn prompt_hash(source: &str) -> [u8; 32] {
    Sha256::digest(source.as_bytes()).into()
}

fn instructions(
    route: &Route,
    dir: &Path,
    agent: bool,
    template: &str,
    progress: bool,
) -> Result<String> {
    if !agent {
        return Ok(CHAT_PROMPT.into());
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

fn model_defaults(cfg: &mut Value, settings: &Value, inherit: bool) {
    // An omitted account mapping is part of the original session too.
    // Never pick up a later home alias or another endpoint's wire options.
    if inherit {
        for key in ["accounts", "send_reasoning", "model_options"] {
            if cfg.get(key).is_none() && !settings[key].is_null() {
                cfg[key] = settings[key].clone();
            }
        }
    }
    if !cfg["model_defaults"].is_object() {
        let mut defaults = json!({});
        for key in MODEL_FIELDS {
            defaults[key] = cfg.get(key).cloned().unwrap_or_else(|| {
                if inherit {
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
            let source = if inherit { settings } else { &*cfg };
            defaults["reasoning_effort"] = json!(
                crate::auth::field(source, "reasoning_effort").unwrap_or(crate::config::EFFORT)
            );
        }
        cfg["model_defaults"] = defaults;
    }
}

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

fn checked_meter(store: &Store, route: &Route, config: &Value) -> Result<Meter> {
    let window = &config["context_window"];
    ensure!(
        window.is_null() || window.as_u64().is_some_and(|n| (1..(1 << 53)).contains(&n)),
        "context_window must be a positive integer below 2^53 or null"
    );
    let meter = Meter::for_route(store, route, config);
    if let (Some(selected), Some(maximum)) = (window.as_u64(), meter.profile.maximum) {
        ensure!(
            selected <= maximum,
            "context_window ({selected}) exceeds the connection maximum ({maximum}) for {}",
            route.model
        );
    }
    if let (Some(output), Some(maximum)) = (
        config["max_output_tokens"].as_u64(),
        meter.profile.fields["max_output_tokens"].as_u64(),
    ) {
        ensure!(
            output <= maximum,
            "max_output_tokens ({output}) exceeds the connection maximum ({maximum}) for {}",
            route.model
        );
    }
    crate::compaction::Policy::resolve(
        &config["compaction"],
        &route.provider,
        &route.model,
        &meter,
    )?;
    Ok(meter)
}

impl Session {
    /// Re-read limits after discovery without resetting charges or conversation state.
    pub(crate) fn refresh_profile(&mut self, store: &Store, route: &Route) -> Result<()> {
        let mut settings = self.record.config.clone();
        if settings["inferred_context_window"] == true {
            settings["context_window"] = Value::Null;
        }
        let meter = checked_meter(store, route, &settings)?;
        if settings["context_window"].is_null() {
            self.record.config["context_window"] = meter.meta()["context_window"].clone();
            self.record.config["inferred_context_window"] = json!(true);
        }
        self.meter.update_profile(meter);
        Ok(())
    }

    /// Persist just the selected effort, even while using a temporary model.
    pub(crate) fn change_effort(&mut self, effort: &str) -> Result<()> {
        let mut saved: Value = read(&self.dir, "config.json")?;
        ensure!(saved.is_object(), "Expected a session configuration object");
        saved["reasoning_effort"] = json!(effort);
        self.dir
            .write("config.json", &serde_json::to_vec_pretty(&saved)?)?;
        self.run_options.effort = None;
        self.record.config["reasoning_effort"] = json!(effort);
        self.record.route.effort = effort.into();
        Ok(())
    }

    /// Reapply launch flags after an idle terminal reloads another writer's turn.
    pub(crate) fn apply_run_options(&mut self, store: &Store, options: RunOptions) -> Result<()> {
        let mut route = self.record.route.clone();
        if let Some(model) = &options.model {
            route.select_model(model);
        }
        self.run_options = options;
        if self.record.route.model != route.model {
            self.select_model(store, &mut route, ModelSelection::ForRun)?;
        } else if let Some(effort) = &self.run_options.effort {
            self.record.route.effort.clone_from(effort);
        }
        Ok(())
    }

    pub(crate) fn change_model(&mut self, store: &Store, route: &mut Route) -> Result<()> {
        self.select_model(store, route, ModelSelection::Preference)
    }

    /// Commit an explicitly authorized connection without replacing the conversation.
    pub(crate) fn change_connection(
        &mut self,
        store: &Store,
        route: &mut Route,
        settings: &Value,
    ) -> Result<()> {
        self.select_model(store, route, ModelSelection::Connection(settings))
    }

    fn select_model(
        &mut self,
        store: &Store,
        route: &mut Route,
        selection: ModelSelection<'_>,
    ) -> Result<()> {
        let old = self.record.route.clone();
        // Validate the destination before converting or saving the transcript.
        let mut candidate = self.record.config.clone();
        let reconnect = matches!(selection, ModelSelection::Connection(_));
        if let ModelSelection::Connection(settings) = selection {
            // Rebuild wire settings from the destination, including absent values.
            // Never let the old endpoint supply a deployment alias or request body.
            let fields = candidate
                .as_object_mut()
                .context("Invalid session configuration")?;
            for key in MODEL_FIELDS.into_iter().chain([
                "accounts",
                "send_reasoning",
                "model_options",
                "model_defaults",
            ]) {
                fields.remove(key);
            }
            candidate["connection_id"] = if route.matches_connection(settings) {
                settings["active_connection"].clone()
            } else {
                Value::Null
            };
            let inherit = route.uses_model_settings(settings);
            // An absent override is a durable choice to use destination catalog rates.
            candidate["pricing_per_token"] = if inherit {
                settings["pricing_per_token"].clone()
            } else {
                Value::Null
            };
            model_defaults(&mut candidate, settings, inherit);
        }
        apply_model(&mut candidate, &route.model);
        let meter = checked_meter(store, route, &candidate)?;
        let switching =
            old.provider != route.provider || (reconnect && !old.permits_refresh(route));
        let mut migration = None;
        if switching {
            self.prepare(&old)?;
            let prompt = instructions(
                route,
                &self.dir.0,
                self.record.agent,
                &self.template,
                self.record.config["progress_updates"] == true,
            )?;
            let mut messages: Vec<Value> = session_json(&self.dir, "messages.json", vec![])?;
            let mut items = crate::conversion::convert(
                &self.items,
                &old.provider,
                &route.provider,
                &mut messages,
            );
            anyhow::ensure!(
                crate::conversion::preserved(&self.items, &old.provider, &items, &route.provider),
                "Cannot carry the conversation safely. The connection was not changed. Use /fork to review the history or /new for an empty chat."
            );
            if !self.items.is_empty() {
                let format = match route.provider.as_str() {
                    ANTHROPIC => "Anthropic Messages",
                    RESPONSES => "OpenAI Responses",
                    _ => "Chat Completions",
                };
                note(
                    &mut items,
                    route,
                    &format!(
                        "[harness] The user switched from {} to {}. The transcript was converted to the {format} API format. Earlier reasoning was omitted. Provider-only records and unsupported content were not transferred.",
                        old.model, route.model
                    ),
                );
                self.log(json!({"type":"api_switch","model":route.model,"before":old.provider,"after":route.provider,"items_before":self.items.len(),"items_after":items.len()}))?;
            }
            let id = uuid::Uuid::new_v4().simple().to_string();
            candidate["migration_id"] = json!(id);
            migration = Some(Migration { id, messages });
            self.items = items;
            self.instructions = prompt;
            self.anthropic_ends.clear();
            self.rollback = None;
            self.extra["compaction_usage"] = Value::Null;
            self.context_estimate = None;
        }
        if reconnect {
            self.run_options = RunOptions::default();
            self.clients = Default::default();
            self.extra["session_id"] = json!(uuid::Uuid::new_v4().simple().to_string());
        }
        self.record.config = candidate;
        let cfg = &mut self.record.config;
        // Fit the durable effort independently so /model cannot pin --effort.
        if self.run_options.effort.is_some()
            && let Some(saved) = cfg["reasoning_effort"].as_str()
        {
            route.effort = saved.into();
        }
        if !reconnect
            && cfg["model_options"]
                .as_object()
                .is_some_and(|options| !options.is_empty())
            && let Some(effort) = cfg["model_options"][&route.model]["reasoning_effort"]
                .as_str()
                .or_else(|| cfg["model_defaults"]["reasoning_effort"].as_str())
        {
            route.effort = effort.into();
        }
        crate::catalog::fit(store, route);
        let mut totals = self.meter.meta();
        if reconnect {
            totals["auth"] = Value::Null;
        }
        self.meter = meter;
        self.meter.resume(&totals, &self.items);
        cfg["inferred_context_window"] = json!(cfg["context_window"].is_null());
        cfg["context_window"] = self.meter.meta()["context_window"].clone();
        self.record.route = route.clone();
        // Converted transcripts must reopen with the matching protocol.
        if switching || !matches!(selection, ModelSelection::ForRun) {
            if switching {
                self.checkpoint("idle", migration).context(SwitchFailed)?;
            } else {
                self.record.save(&self.dir).context(SwitchFailed)?;
            }
            self.run_options.model = None;
            self.record.config["reasoning_effort"] = json!(route.effort);
        }
        if let Some(effort) = &self.run_options.effort {
            route.effort.clone_from(effort);
            crate::catalog::fit(store, route);
            self.record.route.effort.clone_from(&route.effort);
        }
        if !switching
            && (reconnect
                || old.model != route.model && matches!(selection, ModelSelection::Preference))
        {
            self.save_meta("idle").context(SwitchFailed)?;
        }
        Ok(())
    }

    /// Keep the visible part of a stopped stream in both replay and model history.
    pub(crate) fn stopped(
        &mut self,
        route: &Route,
        control: &crate::control::Control,
        status: &str,
    ) -> Result<()> {
        self.record_summaries(control)?;
        let partial = control.partial();
        crate::terminal::finish_thought(false);
        control.reset_stream();
        // A one-shot task can report failure and exit without reusing the
        // writer. Do not save partial text over its recovery image.
        if self.task_store && self.requires_reopen() && matches!(status, "error" | "interrupted") {
            return Ok(());
        }
        // Only an explicitly deferred reservation can return to the console.
        if self.published.is_some() {
            ensure!(!self.requires_reopen(), "Unsettled tool reply");
            return Ok(());
        }
        let text = partial.trim();
        if !text.is_empty() {
            let item = if route.provider == RESPONSES {
                json!({"type":"message","role":"assistant","content":[{"type":"output_text","text":text,"annotations":[]}]})
            } else {
                json!({"role":"assistant","content":text})
            };
            self.log(json!({"type":"assistant","text":text,"partial":true}))?;
            self.items.push(item);
        }
        if status == "interrupted" {
            self.log(json!({"type":"interrupt"}))?;
            note(
                &mut self.items,
                route,
                "[harness] the user interrupted your previous turn.",
            );
        }
        if !text.is_empty() || status == "interrupted" {
            self.save(status)?;
        }
        Ok(())
    }
    pub fn open(
        store: &Store,
        settings: &Value,
        record: Record,
        mode: OpenMode<'_>,
        json: bool,
    ) -> Result<Self> {
        Self::open_locked(store, settings, record, mode, json, None)
    }

    fn open_locked(
        store: &Store,
        settings: &Value,
        mut record: Record,
        mode: OpenMode<'_>,
        json: bool,
        held: Option<history::SessionLock>,
    ) -> Result<Self> {
        crate::git::verify_session(&record)?;
        let refreshing = held.is_some() && !matches!(mode, OpenMode::Task(_));
        let new = mode == OpenMode::New;
        let fork = mode == OpenMode::Fork;
        // Old sessions without this setting predate the interactive default.
        if new && record.config.get("progress_updates").is_none() {
            if let Some(value) = settings.get("progress_updates") {
                record.config["progress_updates"] = value.clone();
            } else if record.info["interactive"] == true {
                record.config["progress_updates"] = json!(true);
            }
        }
        shared::validate_progress(&record.config)?;
        crate::compaction::validate_settings(
            record
                .config
                .get("compaction")
                .unwrap_or(&settings["compaction"]),
        )?;
        let dir = match mode {
            OpenMode::Task(path) => Store(path.to_owned()),
            _ => Store(store.sessions()?.join(&record.id)),
        };
        let task = matches!(mode, OpenMode::Task(_));
        if new || task {
            fs::DirBuilder::new()
                .recursive(true)
                .mode(0o700)
                .create(dir.0.join(".state"))?;
        }
        let lock = match held {
            Some(file) => file,
            None => history::lock(&dir)?,
        };
        history::validate_layout(&dir)?;
        let resume = !new
            && (!task
                || dir.0.join(TRANSCRIPT).try_exists()?
                || dir.0.join(STATE).try_exists()?
                || dir.0.join(".state/meta.json").try_exists()?);
        if !fork {
            fs::create_dir_all(dir.0.join("log/outputs"))?;
        }
        if !resume && record.config.get("connection_id").is_none() {
            record.config["connection_id"] = settings["active_connection"].clone();
        }
        let route = &record.route;
        let interactive = record.info["interactive"] == true;
        // Summary requests belong to the session. The renderer can change on
        // resume, and switching providers must preserve an explicit opt-out.
        if new && interactive && record.config.get("reasoning_summary").is_none() {
            record.config["reasoning_summary"] = settings
                .get("reasoning_summary")
                .cloned()
                .unwrap_or_else(|| json!("auto"));
        }
        // Missing retry and status options in a saved session keep their
        // runtime defaults. Only a new session inherits today's preferences.
        if new {
            for key in [
                "request_max_retries",
                "stream_max_retries",
                "stream_idle_timeout_ms",
                "unbounded_connection_retries",
                "retry_budget_s",
                "status_line",
                "context_policy",
            ] {
                if record.config.get(key).is_none()
                    && (settings.get(key).is_some() || key == "retry_budget_s")
                {
                    record.config[key] = settings[key].clone();
                }
            }
        }
        for key in [
            "compaction",
            "shell_environment_policy",
            "bash_timeout_s",
            "tool_output_max_chars",
            "image_max_bytes",
            "keep_reasoning_items",
            "stream",
            "prompt_cache_key",
            "parallel_tool_calls",
            "reasoning_summary",
            "benchmark",
            "mid_turn_steering",
            "max_cost_usd",
        ] {
            if record.config.get(key).is_none() && !settings[key].is_null() {
                record.config[key] = settings[key].clone();
            }
        }
        if record.config.get("pricing_per_token").is_none() && (new || task) {
            record.config["pricing_per_token"] = settings["pricing_per_token"].clone();
        }
        let inherit = new && route.uses_model_settings(settings);
        model_defaults(&mut record.config, settings, inherit);
        if !resume && record.config.get("context_window").is_none() {
            apply_model(&mut record.config, &route.model);
        }
        // An explicit null marks a personal workspace. Legacy sessions
        // without a project field still belong to their working folder.
        if record.info.get("project") == Some(&Value::Null) {
            record.config["project_instructions"] = json!(false);
        } else if record.config.get("project_instructions").is_none() {
            record.config["project_instructions"] =
                json!(project::Project::at(&record.cwd)?.trusted(settings));
        }
        let stored = if resume || task {
            stored_prompt(&dir)?
        } else {
            None
        };
        // Track the file as read, before replacing chat defaults or placeholders.
        let prompt_hash = stored.as_deref().map(prompt_hash);
        let template = if let Some(template) =
            stored.filter(|s| task || s.trim_end() != CHAT_PROMPT)
        {
            template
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
        // A saved automatic resolution is not an explicit override on resume.
        if resume && record.config["inferred_context_window"] == true {
            record.config["context_window"] = Value::Null;
        }
        let meter = checked_meter(store, route, &record.config)?;
        let status_line = record.config["status_line"] != false;
        let extra = json!({"t0":crate::auth::now(),"session_id":uuid::Uuid::new_v4().simple().to_string(),"tool_calls":0,"bash_calls":0,
            "images":0,"patches":0,"restarts":0,"crashes":0,"config_reloads":0,"prompt_reloads":0});
        if record.config["context_window"].is_null() {
            record.config["inferred_context_window"] = json!(true);
            record.config["context_window"] = meter.meta()["context_window"].clone();
        }
        let mut s = Self {
            record,
            resumed: resume,
            run_options: RunOptions::default(),
            trace: Default::default(),
            dir,
            lock,
            instructions,
            meter,
            pending_stamp: None,
            published: None,
            checkpoint_failed: false,
            unrecorded_edit: None,
            task_store: task,
            goal: None,
            checkpoints: Default::default(),
            items: Vec::new(),
            hash: [0; 32],
            edits: 0,
            generation: 0,
            status_line,
            extra,
            template,
            prompt_hash,
            saved_bytes: 0,
            context_estimate: None,
            needs_context: false,
            mcp_refresh: None,
            clients: Default::default(),
            anthropic_ends: Vec::new(),
            rollback: None,
            json,
        };
        let mut recovered_switch = None;
        if resume {
            recovered_switch = s.load_shared(fork, task)?;
            if let Some(value) = s
                .extra
                .as_object_mut()
                .and_then(|m| m.remove("thread_goal"))
                && !fork
            {
                let goal: crate::goal::Goal =
                    serde_json::from_value(value).context("Invalid saved goal")?;
                s.goal = Some(goal);
            }
            // Older Coder releases used the local directory name. Freehand
            // and the provider session header both require a UUID.
            let id = s.extra["session_id"]
                .as_str()
                .and_then(|id| uuid::Uuid::parse_str(id).ok())
                .unwrap_or_else(uuid::Uuid::new_v4);
            s.extra["session_id"] = json!(id.simple().to_string());
        } else if !task {
            s.write_prompt()?;
            s.save("ready")?;
            s.record.save(&s.dir)?;
        }
        // Migrate the embedded route before a metadata-only save removes it.
        if mode == OpenMode::Resume && !s.record.config["model"].is_string() {
            s.record.save(&s.dir)?;
        }
        let mut pending = (resume && s.dir.0.join(PENDING).try_exists()?)
            .then(|| read::<Pending>(&s.dir, PENDING))
            .transpose()?;
        let generation = s.generation;
        if let Some(p) = &mut pending {
            p.stamp
                .get_or_insert_with(|| billing::Stamp::legacy(&s, generation));
        }
        let reopened = s.reopened_edit();
        if fork {
            // Recover interrupted work only in the branch. The original journal,
            // checkpoints and any pending result belong to the source session.
            s = s.fork(store, settings, json)?;
            if let Some(migration) = recovered_switch {
                migration.save_offsets(&s.dir)?;
            }
        } else if !refreshing {
            s.log(json!({"type":"session","schema":1,"id":s.record.id,"path":s.dir.0,"version":env!("CARGO_PKG_VERSION"),"resumed":resume}))?;
        }
        // A receipt can be the only write to survive this open. Do not
        // acknowledge a later edit as part of the interrupted request.
        s.unrecorded_edit = reopened;
        s.recover_billing()?;
        if let Some(mut pending) = pending {
            let decision = recovery::select(
                generation,
                pending.generation,
                pending.tool_calls,
                pending.bash_calls,
            );
            if !matches!(decision, Recovery::Stale) {
                // Restore absolute totals from the same durable prefix as the
                // results. Older files leave the last committed totals intact.
                if let Recovery::Restore(tools, bash) = decision {
                    s.extra["tool_calls"] = json!(tools);
                    s.extra["bash_calls"] = json!(bash);
                }
                let route = s.record.route.clone();
                if fork {
                    // This branch now owns a recoverable copy. Never advance
                    // the parent's checkpoint while merging inherited work.
                    pending.generation = s.generation;
                    s.dir.write(PENDING, &serde_json::to_vec(&pending)?)?;
                }
                let stamp = pending.stamp.context("Missing pending billing identity")?;
                if s.extra["last_billing_id"] != stamp.id {
                    s.pending_stamp = Some(stamp);
                    let mut origin = route.clone();
                    if let Some(basis) = pending.billing {
                        let current = s.meter.billing_basis();
                        origin.model = basis.model.clone();
                        s.meter.apply_basis(basis);
                        let result = s.account(&origin, &pending.usage, None);
                        s.meter.apply_basis(current);
                        result?;
                    } else {
                        s.account(&origin, &pending.usage, None)?;
                    }
                }
                let before = s.unrecorded_edit.take();
                s.merge_turn(&route, pending.tail, false, before)?;
                s.log(json!({"type":"recovery","reason":"interrupted tool call"}))?;
                ui_eprintln!("Recovered interrupted tool calls without running them again.");
            } else if !fork {
                fs::remove_file(s.dir.0.join(PENDING))?;
            }
        }
        // Settle any interrupted tool/summary charge against its original
        // objective before parking it. No background run survives reopening.
        if let Some(goal) = &mut s.goal
            && goal.status == crate::goal::Status::Active
        {
            goal.stop(false);
            s.save_meta("idle")?;
        }
        if let Some(before) = s.unrecorded_edit.take() {
            s.record_reopened_edit(before, "between turns", 0)?;
            s.save_meta("idle")?;
        }
        if resume && s.repair_pairs()? {
            s.save("idle")?;
        }
        if !fork && !refreshing && s.record.agent && !crate::terminal::enabled() {
            ui_eprintln!("Transcript: {}", s.dir.0.join(TRANSCRIPT).display());
        }
        Ok(s)
    }

    // The caller resolves permission independently of the editable transcript.
    pub fn set_bash(&mut self, enabled: bool) -> Result<()> {
        if self.record.agent != enabled {
            self.instructions = instructions(
                &self.record.route,
                &self.dir.0,
                enabled,
                &self.template,
                self.record.config["progress_updates"] == true,
            )?;
            self.needs_context = enabled;
            self.record.agent = enabled;
        }
        Ok(())
    }

    pub fn fork(&self, store: &Store, settings: &Value, json: bool) -> Result<Self> {
        // Fork the saved settings under the parent lock. The active route and
        // its model-specific limits can be overrides for this process only.
        let saved = Record::load(&self.dir)?;
        let mut record = Record::new(
            &saved.route,
            self.record.agent,
            self.record.project.clone(),
            &self.record.title,
        )?;
        record.cwd = self.record.cwd.clone();
        record.config = saved.config;
        if self.no_project() {
            record.info["project"] = Value::Null;
        }
        if self.record.config["project_instructions"] == false {
            record.config["project_instructions"] = json!(false);
        }
        if record.title.is_empty() {
            record.title = "Untitled".into();
        }
        if !record.title.ends_with("(branch)") {
            record.title.push_str(" (branch)");
        }
        record.info["interactive"] = self.record.info["interactive"].clone();
        if let Some(tree) = self.record.info.get("worktree") {
            record.info["worktree"] = tree.clone();
        }
        record.config["progress_updates"] = json!(self.record.config["progress_updates"] == true);
        let source_images = crate::images::storage::directory(&self.dir)?;
        let mut copy = Self::open(store, settings, record, OpenMode::New, json)?;
        copy.needs_context = self.needs_context;
        let provider_id = copy.extra["session_id"].take();
        copy.extra = self.extra.clone();
        copy.extra["session_id"] = provider_id;
        copy.extra["finish_summary"] = Value::Null;
        copy.edits = self.edits;
        copy.meter.resume(&self.meter.meta(), &self.items);
        if let Some(source) = source_images {
            let folder = copy.dir.0.join("images");
            fs::DirBuilder::new().mode(0o700).create(&folder)?;
            for item in fs::read_dir(source)? {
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
        crate::snapshots::fork(&self.dir, &copy.dir)?;
        for path in ["messages.json", "log/journal.jsonl", "snapshots.json"] {
            match files::reader(&self.dir, path) {
                Ok(mut source) => {
                    let mut target = tempfile::NamedTempFile::new_in(&copy.dir.0)?;
                    std::io::copy(&mut source, target.as_file_mut())?;
                    target.persist(copy.dir.0.join(path))?;
                }
                Err(e) if e.kind() == ErrorKind::NotFound => (),
                Err(e) => return Err(e.into()),
            }
        }
        copy.log(json!({"type":"fork_origin"}))?;
        copy.items = self.items.clone();
        copy.rollback = self.rollback.clone();
        copy.context_estimate = self.context_estimate;
        if let Ok(bytes) = files::read(&self.dir, "task.md") {
            copy.dir.write("task.md", &bytes)?;
        }
        copy.log(json!({"type":"fork","parent":self.record.id}))?;
        copy.save("idle")?;
        Ok(copy)
    }

    pub fn path(&self) -> Option<&Path> {
        self.record.agent.then_some(&self.dir.0)
    }
    pub(crate) fn record_summaries(&self, control: &crate::control::Control) -> Result<()> {
        let summaries = control
            .summaries
            .borrow_mut()
            .pop_front()
            .unwrap_or_default();
        for text in summaries {
            if let Some(note) = control.print_summaries.render(&text) {
                ui_eprintln!("{note}");
            }
            if let Some(trace) = self.trace()
                && let Err(e) = trace.summary(&text)
            {
                ui_eprintln!("Could not record summary: {e}");
            }
            self.log(
                json!({"type":"reasoning","text":text.chars().take(20_000).collect::<String>()}),
            )?;
        }
        Ok(())
    }

    pub fn log(&self, mut event: Value) -> Result<()> {
        let ts = event["ts"].as_f64().unwrap_or_else(crate::auth::now);
        event["time"] = json!(ts as i64);
        event["ts"] = json!(ts);
        if event.get("turn").is_none() {
            event["turn"] = self.meter.meta()["turn"].clone();
        }
        let kind = match event["type"].as_str().unwrap_or_default() {
            "model_call" => "request_start",
            "usage" => "model_call",
            "tool_start" => "tool_call",
            "tool_end" => "tool_result",
            "context_edit" => "transcript_edit",
            "image_recovery" => "image_strip",
            "reasoning_recovery" => "reasoning_strip",
            "result" => "finish",
            other => other,
        };
        event["kind"] = json!(kind);
        if event["kind"] == "tool_call" {
            event["tool"] = event["name"].clone();
            event["args"] = json!(event["args"].to_string());
        }
        history::journal(&self.dir, &event)?;
        // The JSON stream already delivered the summary deltas.
        if self.json && event["kind"] != "reasoning" {
            ui_println!("{event}");
        }
        Ok(())
    }

    pub(crate) fn no_project(&self) -> bool {
        self.record.info.get("project") == Some(&Value::Null)
    }

    pub(crate) fn project_sources(&self, store: &Store) -> Result<Option<project::Project>> {
        project::Project::permitted(store, self.record.config["project_instructions"] == true)
    }

    pub fn user(
        &mut self,
        store: &Store,
        settings: &Value,
        route: &Route,
        text: &str,
        attachments: Option<&crate::images::Drops>,
        delivery: Delivery<'_>,
    ) -> Result<()> {
        // Only the person's own command arguments can select local images.
        // A filename in a prompt template is not a request to upload it.
        let draft = match delivery {
            Delivery::Command(original) => original,
            _ => text,
        };
        let mut images = attachments::collect(
            draft,
            attachments,
            crate::images::limit(&self.record.config),
        )?;
        match delivery {
            Delivery::Command(original) => {
                images.recall = Some(attachments.map_or_else(
                    || crate::hints::public_text(original),
                    |drops| drops.recall(original),
                ));
            }
            Delivery::Queued { shell: true, .. } => images.recall = Some(String::new()),
            Delivery::Followup(lines) => {
                images.recall = Some(
                    lines
                        .iter()
                        .filter(|i| !i.shell_output())
                        .map(|i| i.text.as_str())
                        .collect::<Vec<_>>()
                        .join("\n\n"),
                );
            }
            _ => {}
        }
        let composed = attachments.and_then(|draft| {
            let prompt = draft.compose(text)?;
            images.recall = Some(draft.recall(text));
            Some(prompt)
        });
        self.record_input(
            store,
            settings,
            route,
            composed.as_deref().unwrap_or(text),
            images,
            delivery,
        )
    }

    pub(crate) fn submit(
        &mut self,
        store: &Store,
        settings: &Value,
        route: &Route,
        text: &str,
        images: &[Vec<u8>],
    ) -> Result<()> {
        self.record_input(store, settings, route, text, images.into(), Delivery::Turn)
    }
    pub(crate) fn submit_queued(
        &mut self,
        store: &Store,
        settings: &Value,
        route: &Route,
        input: &crate::terminal::Input,
        steered: bool,
    ) -> Result<()> {
        self.user(
            store,
            settings,
            route,
            input.prompt(),
            if steered { None } else { input.attachments() },
            Delivery::Queued {
                steered,
                shell: input.shell_output(),
            },
        )
    }
    fn record_input(
        &mut self,
        store: &Store,
        settings: &Value,
        route: &Route,
        text: &str,
        images: attachments::Images<'_>,
        delivery: Delivery<'_>,
    ) -> Result<()> {
        self.prepare(route)?;
        let task = if self.items.is_empty() && self.record.config["benchmark"] == true {
            // The benchmark adapter already supplies the task environment.
            format!("{text}\n")
        } else if (self.items.is_empty() || self.needs_context) && self.record.agent {
            let mut prompt = project::task(
                store,
                settings,
                &self.record.cwd,
                (!self.no_project()).then_some(self.record.config["project_instructions"] == true),
                text,
            )?;
            if !self.resumed && self.record.info["interactive"] == false && !prompt.ends_with('\n')
            {
                prompt.push('\n');
            }
            prompt
        } else if let Some(note) = self.mcp_refresh.take() {
            format!("{note}\n\n{text}")
        } else {
            text.into()
        };
        let mut item = message(&route.provider, "user", &task);
        let limit = crate::images::limit(&self.record.config);
        let pictures =
            crate::images::attach(&self.dir, &images.bytes, &route.provider, &mut item, limit)?;
        if self.items.is_empty() {
            self.dir.write("task.md", task.as_bytes())?;
            if self.record.title.is_empty() {
                // Keep command templates and captured output out of the session list.
                let draft = images.recall.as_deref().unwrap_or(match delivery {
                    Delivery::Command(original) => original,
                    _ => text,
                });
                self.record.title = history::clip_title(&crate::hints::public_text(draft));
            }
        }
        let count = pictures.len() as u64;
        if count > 0 {
            self.extra["images"] = json!(self.extra["images"].as_u64().unwrap_or_default() + count);
        }
        // A custom template belongs to the session. Only replace a chat
        // placeholder on the first turn that actually has tools.
        if self.record.agent {
            let path = self.dir.0.join("prompt.md");
            if !path.try_exists()?
                || self.needs_context
                    && files::text(&self.dir, "prompt.md")?.trim_end() == CHAT_PROMPT
            {
                self.write_prompt()?;
            }
        }
        let queued = matches!(delivery, Delivery::Queued { .. });
        let steered = matches!(delivery, Delivery::Queued { steered: true, .. });
        if !queued {
            let mut messages: Vec<Value> = session_json(&self.dir, "messages.json", vec![])?;
            let mut entry = json!({
                "items": self.items.len(), "commit": null, "text":text,"time": crate::auth::now()
            });
            images.annotate(&mut entry);
            messages.push(entry);
            self.dir
                .write("messages.json", &serde_json::to_vec_pretty(&messages)?)?;
        }
        if let Some(Value::String(notice)) = self
            .extra
            .as_object_mut()
            .and_then(|extra| extra.remove("rewind_notice"))
        {
            let text = match notice.as_str() {
                "put_back" => Some(
                    "[harness] the user put back their own changes after a file restore. Check the current files.",
                ),
                "undo" => {
                    Some("[harness] the user undid the file changes. Check the current files.")
                }
                "chat" => Some(
                    "[harness] The user rewound the conversation and kept the files. Check their current contents.",
                ),
                "files" => Some(
                    "[harness] The user restored files and kept the conversation. Check their current contents.",
                ),
                _ => None,
            };
            if let Some(text) = text {
                let mut text = text.to_owned();
                if let Some(Value::Array(paths)) = self
                    .extra
                    .as_object_mut()
                    .and_then(|e| e.remove("restored_paths"))
                {
                    let names: Vec<_> = paths
                        .iter()
                        .filter_map(Value::as_str)
                        .take(20)
                        .map(|s| s.chars().take(256).collect::<String>())
                        .collect();
                    text.push_str(&format!(" Paths {}.", json!(names)));
                }
                note(&mut self.items, route, &text);
                if let Some(previous) = &mut self.rollback {
                    note(previous, route, &text);
                }
            }
        }
        if let Some(previous) = &mut self.rollback {
            previous.push(item.clone());
        }
        self.record.route = route.clone();
        self.needs_context = false;
        self.items.push(item);
        self.record.updated = chrono::Utc::now().timestamp_millis();
        self.record.save_info(&self.dir)?;
        let mut event = json!({"type":"user","text":text,"images":count,"pictures":pictures,"steered":steered,"queued":queued});
        images.annotate(&mut event);
        self.log(event)?;
        self.save("running")?;
        crate::terminal::attachments(images.labels);
        Ok(())
    }

    pub fn shell_context(&mut self, r: &Route, text: &str) -> Result<()> {
        self.prepare(r)?;
        let item = message(&r.provider, "user", text);
        if let Some(previous) = &mut self.rollback {
            previous.push(item.clone());
        }
        self.items.push(item);
        self.log(json!({"type":"user","context_only":true,"text":text}))?;
        self.save("idle")?;
        ui_eprintln!(
            "The model will see this output with your next message (!! runs without sharing)."
        );
        Ok(())
    }

    pub fn pending(&mut self, tail: &[Value], usage: &Value) -> Result<()> {
        let stamp = self.pending_stamp.get_or_insert_with(billing::Stamp::new);
        let bytes = serde_json::to_vec(&json!({
            "generation":self.generation, "tail":tail, "usage":usage,
            "billing":self.meter.billing_basis(), "stamp":stamp,
            "tool_calls":self.extra["tool_calls"].as_u64().unwrap_or_default(),
            "bash_calls":self.extra["bash_calls"].as_u64().unwrap_or_default(),
        }))?;
        self.publish_pending(&bytes)
    }

    fn write_prompt(&mut self) -> Result<()> {
        let prompt = if self.record.agent {
            &self.template
        } else {
            &self.instructions
        };
        let source = prompt.trim_end_matches('\n');
        self.dir.write("prompt.md", source.as_bytes())?;
        // Store::write appends one newline, just as it does for the transcript.
        self.prompt_hash = Some(
            Sha256::new()
                .chain_update(source.as_bytes())
                .chain_update(b"\n")
                .finalize()
                .into(),
        );
        Ok(())
    }

    fn load_shared(&mut self, fork: bool, task: bool) -> Result<Option<Migration>> {
        let mut meta: Value = match session_json(&self.dir, ".state/meta.json", json!({})) {
            Ok(value) if value.is_object() => value,
            Err(e) if !fork || e.is::<std::io::Error>() => return Err(e),
            _ if fork => json!({}),
            _ => anyhow::bail!("Invalid session metadata"),
        };
        let raw = match files::read(&self.dir, TRANSCRIPT) {
            Ok(bytes) => Some(bytes),
            Err(e) if e.kind() == ErrorKind::NotFound => None,
            Err(e) => return Err(e.into()),
        };
        self.saved_bytes = raw.as_ref().map_or(0, Vec::len);
        let hash = raw.as_deref().map(|r| <[u8; 32]>::from(Sha256::digest(r)));
        // The extra transaction is present only during an interrupted write or on older Rust sessions.
        if self.dir.0.join(STATE).try_exists()? {
            let state: Checkpoint = read(&self.dir, STATE)?;
            // Config replacement commits a switch. Before that point both the
            // transcript and message offsets are still on the original route.
            let committed = state
                .migration
                .as_ref()
                .is_none_or(|m| self.record.config["migration_id"] == m.id);
            if committed
                && (hash.is_none() || hash == Some(state.previous_hash) || hash == Some(state.hash))
            {
                self.items = state.items;
                self.rollback = state.rollback;
                self.context_estimate = state.meta["context_estimate"].as_u64();
                self.meter.resume(&state.meta, &self.items);
                self.edits = state.meta["transcript_edits"].as_u64().unwrap_or_default();
                self.generation = state.generation;
                self.hash = state.hash;
                self.extra = state.meta;
                if fork {
                    return Ok(state.migration);
                }
                if let Some(migration) = state.migration {
                    migration.save_offsets(&self.dir)?;
                }
                self.write_transcript()?;
                self.saved_bytes = fs::metadata(self.dir.0.join(TRANSCRIPT))?.len() as usize;
                self.write_good()?;
                self.save_meta("idle")?;
                fs::remove_file(self.dir.0.join(STATE))?;
                return Ok(None);
            }
            // Neither saved hash matches. Metadata may already name the new
            // generation while the rollback copy still lacks the paid tail.
            // Keep the checkpoint and conflicting bytes even for an ordinary
            // answer (no pending file) or a committed protocol migration.
            if committed && (task || !state.edited_question(&self.dir, &meta, raw.as_deref())?) {
                return Err(UnverifiedPrefix.into());
            }
            if !fork {
                fs::remove_file(self.dir.0.join(STATE))?;
            }
        }
        let good = || -> Result<Vec<Value>> {
            #[derive(Deserialize)]
            struct Good {
                items: Vec<Value>,
                #[serde(default)]
                tail: Vec<Value>,
            }
            let mut saved: Good = read(&self.dir, GOOD)?;
            saved.items.extend(saved.tail);
            ensure!(
                saved.items.iter().all(Value::is_object),
                "Invalid last good transcript"
            );
            Ok(saved.items)
        };
        // Initializing an absent transcript via save() would advance the
        // generation and make a still-owed tool batch look stale. Restore
        // only the committed prefix, not an unverified rollback image.
        let mut raw = raw;
        let mut hash = hash;
        if raw.is_none() && self.dir.0.join(PENDING).try_exists()? {
            let pending: Pending = read(&self.dir, PENDING)?;
            let generation = meta["generation"]
                .as_u64()
                .context("Cannot verify pending turn without a saved generation")?;
            if pending.generation == generation {
                let items = good().context("Cannot recover pending turn without its transcript")?;
                let mut bytes = serde_json::to_vec_pretty(&Snapshot { items: &items })?;
                let digest: [u8; 32] = Sha256::new()
                    .chain_update(&bytes)
                    .chain_update(b"\n")
                    .finalize()
                    .into();
                if meta["transcript_sha"] != hex(&digest)
                    || meta["transcript_bytes"] != bytes.len() + 1
                    || meta["transcript_edit_pending"] != false
                {
                    return Err(UnverifiedPrefix.into());
                }
                if !fork {
                    self.dir.write(TRANSCRIPT, &bytes)?;
                }
                bytes.push(b'\n');
                self.saved_bytes = bytes.len();
                hash = Some(digest);
                raw = Some(bytes);
            }
        }
        let parsed = raw
            .as_ref()
            .and_then(|r| serde_json::from_slice::<Edit>(r).ok());
        let mut recovered = false;
        self.items = match parsed {
            Some(Edit::Snapshot { items } | Edit::List(items))
                if fork || items.iter().all(Value::is_object) =>
            {
                items
            }
            _ if fork => Vec::new(),
            _ if raw.is_none() && meta["turn"].as_u64().unwrap_or(0) == 0 => vec![],
            _ => {
                let previous = good().context("Cannot recover malformed session transcript")?;
                ui_eprintln!("Could not load transcript.json. Recovered the last good transcript.");
                recovered = true;
                previous
            }
        };
        if fork {
            self.items.retain(Value::is_object);
        }
        self.hash = hash.unwrap_or_default();
        if !recovered
            && (meta["transcript_edit_pending"] == true
                || meta["transcript_sha"]
                    .as_str()
                    .is_some_and(|v| v != hex(&self.hash)))
        {
            self.rollback = good().ok();
            if meta["transcript_edit_pending"] == true {
                self.context_estimate = meta["context_estimate"].as_u64();
            }
        }
        self.meter.resume(&meta, &self.items);
        self.edits = meta["transcript_edits"].as_u64().unwrap_or_default();
        self.generation = meta["generation"].as_u64().unwrap_or_default();
        self.extra
            .as_object_mut()
            .context("Invalid session state")?
            .append(meta.as_object_mut().context("Invalid session metadata")?);
        if !fork && raw.is_none() {
            if task && self.items.is_empty() && self.generation == 0 {
                // A failed startup may have saved only its diagnostic metadata.
                // The initial task still needs to be submitted on retry.
                self.resumed = false;
            } else {
                self.save("idle")?;
            }
        }
        Ok(None)
    }

    fn reopened_edit(&self) -> Option<edits::Footprint> {
        let good = self.rollback.as_ref()?;
        if self.extra["transcript_sha"]
            .as_str()
            .is_none_or(|v| v == hex(&self.hash))
        {
            return None;
        }
        // The newly opened file may have replaced a still-unaccepted edit.
        // Only the accepted version is retained verbatim for recovery.
        Some(
            serde_json::from_value::<edits::Footprint>(self.extra["edit_footprint"].clone())
                .unwrap_or_else(|_| edits::Footprint::read(good)),
        )
    }

    fn record_reopened_edit(
        &mut self,
        before: edits::Footprint,
        when: &str,
        tail: usize,
    ) -> Result<()> {
        let tokens = self
            .context_estimate
            .or(self.meter.context())
            .unwrap_or_default();
        let mut event = before.change(&self.items, when, tokens);
        event["bytes_before"] = self.extra["transcript_bytes"].clone();
        event["bytes_after"] = json!(self.saved_bytes);
        event["tail"] = json!(tail);
        if let Some(previous) = &self.rollback
            && self.extra["accepted_items"].is_null()
        {
            self.extra["accepted_items"] = json!(previous.len());
        }
        self.context_estimate = event["tokens_after_est"].as_u64();
        self.edits = self.edits.saturating_add(1);
        self.log(event.clone())?;
        crate::terminal::transcript_edit(self, &event);
        Ok(())
    }

    fn write_good(&self) -> Result<()> {
        // Freehand reads only the exact accepted request from items. Keep
        // later calls and their results alongside it for crash recovery.
        #[derive(Serialize)]
        struct Good<'a> {
            items: &'a [Value],
            #[serde(skip_serializing_if = "<[Value]>::is_empty")]
            tail: &'a [Value],
        }
        let items = self.rollback.as_ref().unwrap_or(&self.items);
        let accepted = self
            .rollback
            .as_ref()
            .and_then(|_| self.extra["accepted_items"].as_u64())
            .and_then(|n| usize::try_from(n).ok())
            .unwrap_or(items.len())
            .min(items.len());
        let (items, tail) = items.split_at(accepted);
        self.dir
            .write(GOOD, &serde_json::to_vec_pretty(&Good { items, tail })?)
    }

    pub fn result(&mut self, status: &str, summary: &str, interactive: bool) -> Result<()> {
        #[cfg(test)]
        publication::before_result();
        // A failed checkpoint leaves a speculative live generation. Report
        // the original task error to the caller and journal, without trying
        // to publish a result over the recovery image or masking the cause.
        if self.checkpoint_failed || (self.task_store && self.requires_reopen()) {
            ensure!(
                status == "error" || (self.task_store && status == "interrupted"),
                "Reopen the session after a failed checkpoint"
            );
            return Ok(());
        }
        crate::agent::context::end_task(self, status);
        let status =
            if (interactive && matches!(status, "done" | "interrupted")) || status == "replied" {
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
        self.checkpoint(status, None)
    }

    fn checkpoint(&mut self, status: &str, migration: Option<Migration>) -> Result<()> {
        // The transaction updates the live generation before its first write.
        // On any failure only a fresh reader may decide which image won.
        ensure!(
            !self.checkpoint_failed,
            "Reopen the session after a failed checkpoint"
        );
        let result = self.publish_checkpoint(status, migration);
        self.checkpoint_failed = result.is_err();
        result
    }

    fn publish_checkpoint(&mut self, status: &str, migration: Option<Migration>) -> Result<()> {
        let raw = serde_json::to_vec_pretty(&Snapshot { items: &self.items })?;
        let previous_hash = self.hash;
        self.hash = Sha256::new()
            .chain_update(&raw)
            .chain_update(b"\n")
            .finalize()
            .into();
        self.generation += 1;
        self.saved_bytes = raw.len() + 1;
        #[derive(Serialize)]
        struct Save<'a> {
            items: &'a [Value],
            rollback: &'a Option<Vec<Value>>,
            meta: Value,
            hash: [u8; 32],
            previous_hash: [u8; 32],
            generation: u64,
            #[serde(skip_serializing_if = "Option::is_none")]
            migration: Option<Migration>,
        }
        let state = Save {
            items: &self.items,
            rollback: &self.rollback,
            meta: self.meta(status),
            hash: self.hash,
            previous_hash,
            generation: self.generation,
            migration,
        };
        self.dir.write(STATE, &serde_json::to_vec(&state)?)?;
        if let Some(migration) = state.migration {
            self.record.save(&self.dir)?;
            migration.save_offsets(&self.dir)?;
        }
        self.dir.write(TRANSCRIPT, &raw)?;
        // Task runners report the installed transcript's economics even if
        // refreshing the rollback copy fails. Publish that ledger inside
        // this transaction, never from a later error handler. Keep STATE
        // until both files are durable so a fresh opener can still repair.
        if self.task_store {
            self.save_meta(status)?;
            self.write_good()?;
        } else {
            self.write_good()?;
            self.save_meta(status)?;
        }
        fs::remove_file(self.dir.0.join(STATE))?;
        Ok(())
    }

    pub(crate) fn transcript_edits(&self) -> u64 {
        self.edits
    }

    pub(crate) fn meta(&self, status: &str) -> Value {
        let mut meta = self.extra.clone();
        if let Some(goal) = &self.goal {
            meta["thread_goal"] = json!(goal);
        }
        if let (Some(map), Some(totals)) = (meta.as_object_mut(), self.meter.meta().as_object()) {
            map.extend(totals.clone());
        }
        if meta["last_context_tokens"].is_null() {
            meta["last_context_tokens"] = json!(0);
        }
        if meta["t0"].is_null() {
            meta["t0"] = json!(crate::auth::now());
        }
        meta["generation"] = json!(self.generation);
        meta["status"] = json!(status);
        meta["version"] = json!(env!("CARGO_PKG_VERSION"));
        // Preserve the original fingerprint and rollback metadata together.
        // The next open must still see an external edit after a debit cut.
        if self.unrecorded_edit.is_some() {
            return meta;
        }
        meta["transcript_sha"] = json!(hex(&self.hash));
        meta["transcript_bytes"] = json!(self.saved_bytes);
        meta["transcript_edits"] = json!(self.edits);
        meta["transcript_edit_pending"] = json!(self.rollback.is_some());
        if self.rollback.is_some() {
            meta["context_estimate"] = json!(self.context_estimate);
            meta["edit_footprint"] = json!(edits::Footprint::read(&self.items));
        } else if let Some(fields) = meta.as_object_mut() {
            fields.remove("accepted_items");
            fields.remove("context_estimate");
            fields.remove("edit_footprint");
        }
        meta
    }

    pub fn save_meta(&self, status: &str) -> Result<()> {
        ensure!(
            !self.checkpoint_failed,
            "Reopen the session after a failed checkpoint"
        );
        self.dir.write(
            ".state/meta.json",
            &serde_json::to_vec_pretty(&self.meta(status))?,
        )
    }
    pub(crate) fn trace(&self) -> Option<&std::sync::Arc<crate::trace::Trace>> {
        self.trace
            .get_or_init(|| {
                let turn = self.meter.meta()["turn"]
                    .as_u64()
                    .unwrap_or_default()
                    .saturating_add(1);
                match crate::trace::Trace::open(&self.dir.0, turn) {
                    Ok(trace) => Some(std::sync::Arc::new(trace)),
                    Err(error) => {
                        ui_eprintln!("Call trace unavailable: {error}");
                        None
                    }
                }
            })
            .as_ref()
    }

    fn edit(&mut self, when: &str, tail: usize) -> Result<Option<String>> {
        let raw = match files::read(&self.dir, TRANSCRIPT) {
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
        if let Some(trace) = self.trace()
            && let Err(error) = trace.edit(when, &old, &self.items)
        {
            ui_eprintln!("Could not trace context edit: {error}");
        }
        let before = old.len();
        let tokens = self
            .context_estimate
            .or(self.meter.context())
            .unwrap_or_default();
        let mut event = edits::event(&old, &self.items, when, tokens);
        event["bytes_before"] = json!(self.saved_bytes);
        event["bytes_after"] = json!(raw.len());
        event["tail"] = json!(tail);
        self.context_estimate = event["tokens_after_est"].as_u64();
        if self.rollback.is_none() {
            self.extra["accepted_items"] = json!(before);
            self.rollback = Some(old);
        }
        self.anthropic_ends.clear();
        self.edits = self.edits.saturating_add(1);
        self.repair_pairs()?;
        self.log(event.clone())?;
        crate::terminal::transcript_edit(self, &event);
        let kept = if tail == 0 {
            String::new()
        } else {
            format!(". Appended the {tail} items from the current turn")
        };
        Ok(Some(format!(
            "[harness] loaded your edited transcript.json ({before} -> {} items){kept}.",
            self.items.len()
        )))
    }

    /// Save a provider-native note without recording an extra user turn.
    pub(crate) fn progress_reminder(&mut self, route: &Route, count: u8) -> Result<()> {
        self.reminder(
            route,
            crate::progress::REMINDER,
            json!({"type":"progress_reminder","count":count}),
        )
    }

    pub(crate) fn reminder(&mut self, route: &Route, text: &str, event: Value) -> Result<()> {
        note(&mut self.items, route, text);
        if let Some(previous) = &mut self.rollback {
            note(previous, route, text);
        }
        self.log(event)?;
        self.save("running")
    }

    pub fn prepare(&mut self, route: &Route) -> Result<()> {
        self.prepare_edit(route, "between turns")
    }

    pub(crate) fn prepare_edit(&mut self, route: &Route, when: &str) -> Result<()> {
        if let Some(text) = self.edit(when, 0)? {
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

    pub fn remove_images(&mut self, route: &Route, status: u16) -> Result<bool> {
        fn strip(parts: &mut Value, provider: &str) -> usize {
            let mut removed = 0;
            for part in parts.as_array_mut().into_iter().flatten() {
                match crate::auth::field(part, "type") {
                    Some("image" | "input_image" | "image_url") => {
                        *part = json!({"type":if provider==RESPONSES{"input_text"}else{"text"},"text":"[harness] an attached image was removed because the API rejected it as invalid image data]"});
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
            .filter_map(|item| {
                let field = if route.provider == RESPONSES && item["type"] == "function_call_output"
                {
                    "output"
                } else if item["role"] == "user"
                    || item["role"] == "tool"
                    || route.provider == ANTHROPIC
                {
                    "content"
                } else {
                    return None;
                };
                item.get_mut(field)
            })
            .map(|parts| strip(parts, &route.provider))
            .sum();
        if removed == 0 {
            return Ok(false);
        }
        let reason = rejection_reason(status);
        note(
            &mut self.items,
            route,
            &format!(
                "[harness] Image removed after the API rejected an attachment ({reason}). Inspect the file before viewing it again."
            ),
        );
        self.log(json!({"type":"image_recovery","count":removed,"error":reason}))?;
        self.save("running")?;
        ui_eprintln!("The provider rejected image data. Retrying without {removed} image(s).");
        Ok(true)
    }

    pub fn restore(&mut self, route: &Route, status: u16) -> Result<bool> {
        let Some(previous) = self.rollback.take() else {
            return Ok(false);
        };
        self.items = previous;
        self.context_estimate = None;
        let reason = rejection_reason(status);
        note(
            &mut self.items,
            route,
            &format!(
                "[harness] The API rejected your edited transcript ({reason}). The last accepted transcript was restored with the current tool results."
            ),
        );
        self.log(json!({"type":"transcript_revert","error":reason}))?;
        self.save("running")?;
        Ok(true)
    }

    pub fn account(
        &mut self,
        route: &Route,
        usage: &Value,
        summary: Option<crate::usage::SummaryId>,
    ) -> Result<()> {
        self.recover_receipt()?;
        let before = self.meter.meta();
        let call = match summary {
            Some(id) => self
                .meter
                .record_summary(id, usage)
                .context("Stale or duplicate summary response")?,
            None => self.meter.record(usage, false),
        };
        let latency = self.meter.account_latency();
        let after = self.meter.meta();
        let delta = |k: &str| {
            after[k]
                .as_u64()
                .unwrap_or_default()
                .saturating_sub(before[k].as_u64().unwrap_or_default())
        };

        let mut event = json!({
            "type":"usage", "request_model":route.model, "model":route.model,
            "input_tokens":delta("input_tokens"), "output_tokens":delta("output_tokens"),
            "cache_measured": call.cache_measured, "cached_tokens":delta("cached_tokens"), "cache_write_tokens":delta("cache_write_tokens"),
            "input":delta("input_tokens"), "output":delta("output_tokens"),
            "usage_complete":call.complete, "cost_known":call.cost.is_some(),
            "auth":after["auth"],
            "cost_usd":call.cost, "turn":after["turn"]
        });
        if let Some(reported) = Meter::reported_cost(usage) {
            event["provider_cost_usd"] = json!(reported);
        }
        event["latency_s"] = json!(latency);
        event["reasoning_tokens"] = json!(delta("reasoning_tokens"));
        if let Some(Some(trace)) = self.trace.get() {
            event["request"] = json!(trace.account(after["turn"].as_u64().unwrap_or_default()));
        }
        if summary.is_some() {
            event["purpose"] = json!("compaction");
        } else if let Some(age) = self.extra["adaptive_age"].as_u64() {
            self.extra["adaptive_age"] = json!(age.saturating_add(1));
        }
        if let Some(goal) = &mut self.goal {
            goal.account(usage);
        }
        self.commit_charge(event)
    }

    pub fn replace_history(
        &mut self,
        items: Vec<Value>,
        before: u64,
        estimate: u64,
    ) -> Result<(std::path::PathBuf, String)> {
        ensure!(
            Sha256::digest(files::read(&self.dir, TRANSCRIPT)?)[..] == self.hash,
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
        if let Some(trace) = self.trace()
            && let Err(error) = trace.edit("compaction", &old, &self.items)
        {
            ui_eprintln!("Could not trace context edit: {error}");
        }
        if self.rollback.is_none() {
            self.extra["accepted_items"] = json!(old.len());
            self.rollback = Some(old);
        }
        self.anthropic_ends.clear();
        self.extra["compaction_usage"] = Value::Null;
        self.context_estimate = Some(estimate);
        let economics = self.meter.compacted(before, estimate);
        self.save("running")?;
        Ok((self.dir.0.join(path), economics))
    }

    pub fn finish_turn(
        &mut self,
        route: &Route,
        tail: Vec<Value>,
        usage: &Value,
        done: bool,
    ) -> Result<()> {
        self.account(route, usage, None)?;
        #[cfg(test)]
        crate::agent::tool_cut::boundary(crate::agent::tool_cut::Posted);
        self.merge_turn(route, tail, done, None)
    }

    fn merge_turn(
        &mut self,
        route: &Route,
        tail: Vec<Value>,
        done: bool,
        reopened: Option<edits::Footprint>,
    ) -> Result<()> {
        self.context_estimate = None;
        let notice = if let Some(before) = reopened {
            // The interrupted request accepted the pre-edit file. Keep its
            // rollback target until the provider sees the later edit.
            self.record_reopened_edit(before, "mid-turn", tail.len())?;
            None
        } else {
            self.rollback = None;
            self.edit("mid-turn", tail.len())?
        };
        if let Some(previous) = &mut self.rollback {
            previous.extend_from_slice(&tail);
        }
        let has_output = !tail.is_empty();
        self.items.extend(tail);
        if let Some(text) = notice {
            note(&mut self.items, route, &text);
        }
        let line = self.meter.line();
        if has_output && self.record.agent && self.status_line {
            note(&mut self.items, route, &line);
            if let Some(previous) = &mut self.rollback {
                note(previous, route, &line);
            }
        }
        if self.record.agent {
            ui_eprintln!("{line}");
        }
        self.save(if done { "done" } else { "running" })?;
        if self.dir.0.join(PENDING).try_exists()? {
            #[cfg(test)]
            crate::agent::tool_cut::boundary(crate::agent::tool_cut::Merged);
            fs::remove_file(self.dir.0.join(PENDING))?;
        }
        self.published = None;
        Ok(())
    }
}

impl Checkpoint {
    // A new question may be edited after transcript replacement but before
    // the rollback copy is refreshed. Only abandon this save if the entire
    // accepted history is still available and no answer is being replaced.
    fn edited_question(&self, dir: &Store, meta: &Value, raw: Option<&[u8]>) -> Result<bool> {
        let Some((question, prior)) = self.items.split_last() else {
            return Ok(false);
        };
        if self.migration.is_some()
            || self.rollback.is_some()
            || question["role"] != "user"
            || meta["transcript_edit_pending"] != false
            || meta["transcript_sha"] != hex(&self.previous_hash)
            || meta["generation"].as_u64().and_then(|g| g.checked_add(1)) != Some(self.generation)
            || meta["last_billing_id"] != self.meta["last_billing_id"]
            || dir.0.join(PENDING).try_exists()?
        {
            return Ok(false);
        }
        let Some(Edit::Snapshot { items } | Edit::List(items)) =
            raw.and_then(|bytes| serde_json::from_slice(bytes).ok())
        else {
            return Ok(false);
        };
        if !items.iter().all(Value::is_object) {
            return Ok(false);
        }
        let mut accepted = serde_json::to_vec_pretty(&Snapshot { items: prior })?;
        accepted.push(b'\n');
        Ok(
            <[u8; 32]>::from(Sha256::digest(&accepted)) == self.previous_hash
                && files::read(dir, GOOD)? == accepted,
        )
    }
}
