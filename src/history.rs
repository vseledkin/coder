//! Index and manage on-disk conversations without opening their credentials.

// Rust guideline compliant 2026-08-12

pub(crate) mod files;
mod playback;
mod selection;
mod timeline;
pub(crate) use timeline::{kind, pictures, timeline};

use crate::{auth::Store, config::Route, usage::evidence};
use anyhow::{Context, Result, ensure};
use clap::{Args, Subcommand};
use serde_json::{Value, json};
use std::{
    env, fs,
    io::Write,
    os::unix::fs::OpenOptionsExt,
    path::{Path, PathBuf},
};
use uuid::Uuid;

#[derive(Args)]
pub struct Options {
    /// Maximum number of rows returned by sessions or sessions list (default 30)
    #[arg(long, global = true)]
    limit: Option<usize>,
    /// Include sessions from all folders
    #[arg(long, global = true)]
    all: bool,
    /// Export a self-contained HTML page instead of Markdown
    #[arg(long, global = true)]
    html: bool,
    /// Export the editable JSON transcript instead of Markdown
    #[arg(long = "json", global = true)]
    export_json: bool,
    /// Export to a new file instead of stdout
    #[arg(short, long, global = true)]
    output: Option<PathBuf>,
    /// Skip confirmation for rm
    #[arg(short, long, global = true)]
    yes: bool,
    #[command(subcommand)]
    action: Option<Action>,
}
#[derive(Subcommand)]
enum Action {
    List,
    Export { id: String },
    Rename { id: String, name: String },
    Rm { id: String },
}

impl Options {
    // Global flags may appear on either side of a subcommand. Check the
    // combination before opening any session, especially for rm --yes.
    pub(crate) fn conflict(&self) -> Option<&'static str> {
        if (self.all || self.limit.is_some()) && !matches!(self.action, None | Some(Action::List)) {
            return Some("--all and --limit require sessions list");
        }
        if self.yes && !matches!(self.action, Some(Action::Rm { .. })) {
            return Some("--yes requires sessions rm");
        }
        if (self.html || self.export_json || self.output.is_some())
            && !matches!(self.action, Some(Action::Export { .. }))
        {
            return Some("--html, --json and --output require sessions export");
        }
        if self.html && self.export_json {
            return Some("Choose either --html or --json");
        }
        None
    }
}

#[derive(Clone)]
pub struct Record {
    pub id: String,
    pub cwd: PathBuf,
    pub project: PathBuf,
    pub title: String,
    pub info: Value,
    pub config: Value,
    pub updated: i64,
    active: bool,
    // Read alongside the activity timestamp, never written back to the live meter.
    model_calls: Option<u64>,
    input_tokens: Option<u64>,
    partial_usage: bool,
    pub agent: bool,
    pub route: Route,
}

pub(crate) fn clip_title(text: &str) -> String {
    let line = text.trim().lines().next().unwrap_or_default();
    if line.chars().count() <= 80 {
        return line.to_owned();
    }
    let mut cut: String = line.chars().take(79).collect();
    if let Some(i) = cut.rfind(' ')
        && cut[..i].chars().count() > 40
    {
        cut.truncate(i);
    }
    format!("{}…", cut.trim_end_matches([' ', ',', ';', ':', '-']))
}

fn first_title(dir: &Store) -> Option<String> {
    let transcript: Value = session_json(dir, "transcript.json", Value::Null).ok()?;
    let messages = transcript.get("items").unwrap_or(&transcript).as_array()?;
    let content = &messages.iter().find(|m| m["role"] == "user")?["content"];
    let text = match content.as_str() {
        Some(text) => text.to_owned(),
        None => content
            .as_array()?
            .iter()
            .filter_map(|p| p["text"].as_str())
            .collect(),
    };
    // Only a leading Freehand preamble is generated. The question itself
    // can discuss a literal closing tag, including after a real preamble.
    let question = text
        .strip_prefix("<context>")
        .and_then(|s| s.split_once("</context>"))
        .map_or(text.as_str(), |(_, rest)| rest);
    Some(clip_title(question))
}

// Optional files may be absent from older sessions. Never follow imported
// links or wait for a writer on a named pipe while listing their contents.
fn check_file(dir: &Store, name: &str) -> Result<()> {
    use std::os::unix::fs::MetadataExt;
    match fs::symlink_metadata(dir.0.join(name)) {
        Ok(meta) => {
            ensure!(meta.is_file(), "Expected a regular session file at {name}");
            if matches!(name, files::JOURNAL | "log/harness.log") {
                ensure!(
                    meta.nlink() == 1,
                    "Expected a private session log at {name}"
                );
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => return Err(e.into()),
    }
    Ok(())
}

/// Validate the layout under the session lock before creating outputs,
/// recovering state or copying any part of an imported session.
pub(crate) fn validate_layout(dir: &Store) -> Result<()> {
    for name in [".state", "log", "log/outputs"] {
        match fs::symlink_metadata(dir.0.join(name)) {
            Ok(meta) => ensure!(meta.is_dir(), "Invalid session directory at {name}"),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
            Err(e) => return Err(e.into()),
        }
    }
    for name in [
        "session.json",
        "config.json",
        "messages.json",
        "transcript.json",
        "prompt.md",
        "task.md",
        "snapshots.json",
        ".state/meta.json",
        ".state/pending.json",
        ".state/checkpoint.json",
        ".state/transcript.last_good.json",
        files::JOURNAL,
        "log/harness.log",
    ] {
        check_file(dir, name)?;
    }
    Ok(())
}

/// Read regular session settings or metadata without following replacement links.
pub(crate) fn session_json<T: serde::de::DeserializeOwned>(
    dir: &Store,
    name: &str,
    missing: T,
) -> Result<T> {
    read_json(dir, name, missing, false)
}

// Only optional display data can fall back on a malformed JSON document.
// File safety checks and I/O errors are enforced for every reader.
fn read_json<T: serde::de::DeserializeOwned>(
    dir: &Store,
    name: &str,
    missing: T,
    optional: bool,
) -> Result<T> {
    let file = match files::reader(dir, name) {
        Ok(file) => file,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(missing),
        Err(e) if e.raw_os_error() == Some(nix::libc::ELOOP) => {
            anyhow::bail!("Expected a regular session file at {name}")
        }
        Err(e) => return Err(e).with_context(|| format!("Cannot open {name}")),
    };
    match serde_json::from_reader(std::io::BufReader::new(file)) {
        Ok(value) => Ok(value),
        Err(error) if optional && !error.is_io() => Ok(missing),
        Err(error) => Err(anyhow::anyhow!(
            "{name} is not valid JSON (line {}, column {}). Fix it before continuing.",
            error.line(),
            error.column()
        )),
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Purpose {
    Resume,
    Archive,
}

impl Record {
    /// Only sessions marked as interactive belong in the local terminal picker.
    pub(crate) fn interactive(&self) -> bool {
        self.info["interactive"] == true
    }

    /// Read the saved per-prompt limit. Missing and null limits use the caller's default.
    pub(crate) fn turn_limit(&self) -> Option<u32> {
        self.config["max_turns"]
            .as_u64()
            .and_then(|n| u32::try_from(n).ok())
            .filter(|n| *n > 0)
    }

    pub(crate) fn display_title(&self) -> &str {
        if self.title.is_empty() {
            "(untitled)"
        } else {
            &self.title
        }
    }

    pub fn new(route: &Route, agent: bool, project: PathBuf, title: &str) -> Result<Self> {
        let now = chrono::Local::now();
        Ok(Self {
            id: format!(
                "{}-{}",
                now.format("%Y%m%d-%H%M%S"),
                &Uuid::new_v4().simple().to_string()[..6]
            ),
            cwd: env::current_dir()?.canonicalize()?,
            project,
            title: title.lines().next().unwrap_or_default().to_owned(),
            info: json!({"created":now.format("%Y-%m-%dT%H:%M:%S%z").to_string()}),
            config: json!({}),
            updated: now.timestamp_millis(),
            active: false,
            model_calls: None,
            input_tokens: None,
            partial_usage: false,
            agent,
            route: route.clone(),
        })
    }

    pub(crate) fn load(dir: &Store) -> Result<Self> {
        Self::read(dir, Purpose::Resume)
    }

    /// Inspect a saved conversation without requiring a usable provider.
    /// Never pass its display-only route to a model session.
    pub(crate) fn archive(dir: &Store) -> Result<Self> {
        Self::read(dir, Purpose::Archive)
    }

    fn read(dir: &Store, purpose: Purpose) -> Result<Self> {
        ensure!(
            !dir.0.is_symlink() && !dir.0.join(".state").is_symlink(),
            "Invalid session directory"
        );
        for name in [
            "session.json",
            "config.json",
            "messages.json",
            ".state/meta.json",
            "transcript.json",
        ] {
            check_file(dir, name)?;
        }
        let mut info = session_json(dir, "session.json", Value::Null)?;
        let id = info["id"]
            .as_str()
            .context("Missing session ID")?
            .to_owned();
        let cwd = PathBuf::from(info["cwd"].as_str().context("Missing cwd")?);
        let project = info["project"]
            .as_str()
            .map(PathBuf::from)
            .unwrap_or_else(|| cwd.clone());
        let config = read_json(dir, "config.json", json!({}), purpose == Purpose::Archive)?;
        let route = if let Some(model) = config["model"].as_str() {
            let provider = config["provider"]
                .as_str()
                .unwrap_or(crate::config::RESPONSES);
            let (default_base, _, _) = crate::config::defaults(provider);
            Route {
                gateway: config["gateway"].clone(),
                model: model.into(),
                provider: provider.into(),
                base: config["api_base"]
                    .as_str()
                    .unwrap_or(default_base)
                    .trim_end_matches('/')
                    .into(),
                effort: config["reasoning_effort"].as_str().unwrap_or("high").into(),
                key: config["api_key_env"].as_str().map(String::from),
                mode: config["auth"].as_str().unwrap_or("auto").into(),
            }
        } else {
            match serde_json::from_value(info["route"].take()) {
                Ok(route) => route,
                Err(_) if purpose == Purpose::Archive => Route {
                    model: "?".into(),
                    provider: "?".into(),
                    effort: "?".into(),
                    base: String::new(),
                    mode: String::new(),
                    key: None,
                    gateway: Value::Null,
                },
                Err(error) => {
                    return Err(error).context("Missing or invalid session model settings");
                }
            }
        };
        let messages: Vec<Value> = session_json(dir, "messages.json", vec![]).unwrap_or_default();
        let asked = messages.last().and_then(|v| {
            v["time"]
                .as_f64()
                .or_else(|| v["time"].as_str()?.parse().ok())
                .filter(|t| t.is_finite())
        });
        let meta: Value = session_json(dir, ".state/meta.json", Value::Null).unwrap_or_default();
        let active = asked.is_some() || meta["turn"].as_u64().unwrap_or_default() > 0;
        let updated = asked
            .filter(|t| *t != 0.0)
            .map(|v| (v * 1000.0) as i64)
            .or_else(|| info["updated"].as_i64())
            .or_else(|| {
                let file = if meta.as_object().is_some_and(|v| !v.is_empty()) {
                    ".state/meta.json"
                } else {
                    "session.json"
                };
                fs::metadata(dir.0.join(file))
                    .ok()?
                    .modified()
                    .ok()?
                    .duration_since(std::time::UNIX_EPOCH)
                    .ok()
                    .map(|t| t.as_millis() as i64)
            })
            .unwrap_or_default();
        let title = info["title"]
            .as_str()
            .filter(|s| !s.trim().is_empty())
            // Only generated first-message titles are clipped. Keep a saved
            // name intact, including a branch suffix beyond column 80.
            .map(|s| s.lines().next().unwrap_or_default().to_owned())
            .or_else(|| first_title(dir))
            .unwrap_or_default();
        let agent = info["agent"].as_bool().unwrap_or(true);
        Ok(Self {
            id,
            info,
            config,
            route,
            cwd,
            project,
            title,
            updated,
            active,
            model_calls: meta["model_calls"].as_u64(),
            input_tokens: meta["input_tokens"].as_u64(),
            partial_usage: meta.get("usage_complete").is_some_and(|v| v != true),
            agent,
        })
    }

    pub fn save(&self, dir: &Store) -> Result<()> {
        let mut cfg = self.config.clone();
        let r = &self.route;
        cfg["provider"] = json!(r.provider);
        cfg["model"] = json!(r.model);
        cfg["gateway"] = r.gateway.clone();
        cfg["auth"] = json!(r.mode);
        cfg["api_base"] = json!(r.base);
        cfg["api_key_env"] = json!(r.key);
        cfg["reasoning_effort"] = json!(r.effort);
        cfg["workdir"] = json!(self.cwd);
        dir.write("config.json", &serde_json::to_vec_pretty(&cfg)?)?;
        self.save_info(dir)
    }

    /// A message changes activity and title, never the user's saved preferences.
    pub(crate) fn save_info(&self, dir: &Store) -> Result<()> {
        let mut info = self.info.clone();
        if info["created"].is_number() {
            let dt = chrono::DateTime::from_timestamp_millis(
                info["created"].as_i64().unwrap_or_default(),
            )
            .unwrap_or_default();
            info["created"] = json!(dt.format("%Y-%m-%dT%H:%M:%S%z").to_string());
        }
        if info.get("project").is_none() {
            info["project"] = json!(self.project);
        }
        info["id"] = json!(self.id);
        info["cwd"] = json!(self.cwd);
        info["agent"] = json!(self.agent);
        info["title"] = json!(self.title);
        info["updated"] = json!(self.updated);
        info.as_object_mut()
            .context("Invalid session info")?
            .remove("route");
        dir.write("session.json", &serde_json::to_vec_pretty(&info)?)
    }
}

/// A refresh can replace the session while retaining the same lock. Share
/// one release action between the old and new session, even on error.
#[derive(Clone)]
pub(crate) struct SessionLock(std::sync::Arc<Lease>);

struct Lease {
    file: fs::File,
}

impl SessionLock {
    pub(crate) fn file(&self) -> &fs::File {
        &self.0.file
    }
}

impl Drop for Lease {
    fn drop(&mut self) {
        // Closing our descriptor alone can leave the lock held in an
        // unrelated child between fork and exec. Closing is still the
        // fallback if an explicit unlock fails during teardown.
        let _ = self.file.unlock();
    }
}

pub(crate) fn open_lock(dir: &Store, name: &str) -> Result<fs::File> {
    ensure!(!dir.0.is_symlink(), "Invalid session directory");
    // A session selected before another process removed it must stay removed.
    let state = dir.0.join(".state");
    match fs::create_dir(&state) {
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
            ensure!(
                fs::symlink_metadata(&state)?.is_dir(),
                "Invalid session state directory"
            );
        }
        result => result?,
    }
    let file = fs::OpenOptions::new()
        .create(true)
        .append(true)
        .mode(0o600)
        .custom_flags(nix::libc::O_NOFOLLOW | nix::libc::O_NONBLOCK)
        .open(state.join(name))?;
    ensure!(file.metadata()?.is_file(), "Invalid session lock");
    Ok(file)
}

pub(crate) fn lock(dir: &Store) -> Result<SessionLock> {
    let file = open_lock(dir, "session.lock")?;
    file.try_lock()
        .context("Session is already in use or cannot be locked")?;
    Ok(SessionLock(std::sync::Arc::new(Lease { file })))
}

pub fn journal(dir: &Store, event: &Value) -> Result<()> {
    let mut file = files::append(dir, files::JOURNAL)?;
    let mut line = serde_json::to_vec(event)?;
    line.push(b'\n');
    file.write_all(&line)?;
    Ok(())
}

pub fn entries(store: &Store, all: bool) -> Result<Vec<Record>> {
    entries_for(store, all, Purpose::Resume)
}

fn entries_for(store: &Store, all: bool, purpose: Purpose) -> Result<Vec<Record>> {
    let cwd = env::current_dir()?.canonicalize()?;
    let root = store.sessions()?;
    let mut found = Vec::new();
    if !root.is_dir() {
        return Ok(found);
    }
    for entry in fs::read_dir(root)? {
        let entry = entry?;
        if !entry.file_type()?.is_dir() {
            continue;
        }
        let Ok(record) = Record::read(&Store(entry.path()), purpose) else {
            continue;
        };
        if record.active
            && entry.file_name() == record.id.as_str()
            // Continuing from a parent checkout also accepts its linked
            // worktrees. Local listings and traces use the actual cwd.
            && (all || record.cwd == cwd || purpose == Purpose::Resume && record.project == cwd)
        {
            found.push(record);
        }
    }
    found.sort_by_key(|r| std::cmp::Reverse(r.updated));
    Ok(found)
}

/// Recall typed text without previous clipboard captures or shell output.
pub(crate) fn recall(event: &Value, text: &str) -> String {
    if let Some(typed) = event["recall_text"].as_str() {
        return typed.to_owned();
    }
    if let Some(tags) = event["clipboard_images"].as_array() {
        crate::images::recall(text, |marker| tags.iter().any(|tag| tag == marker))
    } else {
        text.to_owned()
    }
}

/// Load prior inputs, with this directory most recent in the recall order.
pub(crate) fn inputs(store: &Store, current: &Record) -> Vec<String> {
    let mut old = entries(store, true).unwrap_or_default();
    old.retain(|r| r.id != current.id);
    old.sort_by_key(|r| (r.cwd != current.cwd, std::cmp::Reverse(r.updated)));
    let mut lines = vec![];
    for record in old {
        let dir = Store(store.0.join("sessions").join(record.id));
        let messages: Vec<Value> = session_json(&dir, "messages.json", vec![]).unwrap_or_default();
        for m in messages.iter().rev() {
            if let Some(text) = m["text"].as_str().filter(|s| !s.is_empty()) {
                let recalled = crate::terminal::clean(&recall(m, text));
                if recalled.trim().is_empty() {
                    continue;
                }
                lines.push(recalled);
                if lines.len() >= 1000 {
                    break;
                }
            }
        }
        if lines.len() >= 1000 {
            break;
        }
    }
    lines.reverse();
    lines
}

pub fn find(store: &Store, prefix: Option<&str>) -> Result<Option<Record>> {
    let Some(id) = prefix else {
        return Ok(entries(store, false)?.into_iter().next());
    };
    // Explicit IDs can still address unused sessions, including for removal.
    selection::select(store, id, Record::load).map(Some)
}

pub(crate) fn archive(store: &Store, prefix: Option<&str>) -> Result<Record> {
    if let Some(id) = prefix {
        return selection::select(store, id, Record::archive);
    }
    entries_for(store, false, Purpose::Archive)?
        .into_iter()
        .next()
        .context("No session here")
}

pub fn list(store: &Store, all: bool) -> Result<()> {
    list_limit(store, all, usize::MAX)
}

// Saved metadata can contain terminal controls and a path can span lines.
pub(crate) fn single_line(text: &str) -> String {
    crate::terminal::clean(text).replace(['\n', '\t', '\u{2028}', '\u{2029}'], " ")
}

fn list_limit(store: &Store, all: bool, limit: usize) -> Result<()> {
    let entries = entries_for(store, all, Purpose::Archive)?;
    if entries.is_empty() {
        ui_println!("No saved sessions.");
    }
    for r in entries.into_iter().take(limit) {
        let date = chrono::DateTime::from_timestamp_millis(r.updated)
            .unwrap_or_default()
            .with_timezone(&chrono::Local);
        let calls = match r.model_calls {
            Some(1) => "1 call".to_owned(),
            Some(n) => format!("{n} calls"),
            None => "? calls".to_owned(),
        };
        let input = match r.input_tokens {
            Some(n) if r.partial_usage => format!("{n} input tokens (partial)"),
            Some(n) => format!("{n} input tokens"),
            None => "? input tokens".to_owned(),
        };
        ui_println!(
            "{}  {}  {calls}  {input}  {}  {}  {}",
            single_line(&r.id),
            date.format("%Y-%m-%d %H:%M"),
            single_line(&r.route.model),
            single_line(&r.cwd.to_string_lossy()),
            single_line(r.display_title())
        );
    }
    Ok(())
}

pub(crate) fn trash(store: &Store, record: &Record, dir: &Store) -> Result<()> {
    let traces = store.0.join("trace");
    let trace = traces.join(&record.id);
    ensure!(
        !traces.is_symlink() && !trace.is_symlink(),
        "Invalid trace directory"
    );
    let trash = store.0.join("trash");
    fs::create_dir_all(&trash)?;
    ensure!(!trash.is_symlink(), "Invalid trash folder");
    let target = trash.join(&record.id);
    ensure!(
        !target.is_symlink() && !target.try_exists()?,
        "Session already in trash"
    );
    dir.write(".trashed-at", b"")?;
    fs::rename(&dir.0, &target)?;
    if trace.is_dir() {
        // Keep the private trace outside the editable transcript, even in trash.
        let saved = target.join(".archived-trace");
        if saved.is_symlink() || saved.exists() || fs::rename(trace, &saved).is_err() {
            ui_eprintln!("The session moved to trash but its trace stayed in the trace directory.");
        }
    }
    Ok(())
}

/// Change only the title under the session lock. Another process may have
/// switched models between listing the sessions and choosing the entry.
pub(crate) fn rename(dir: &Store, title: &str, expected: Option<&str>) -> Result<bool> {
    ensure!(!title.trim().is_empty(), "Enter a title");
    let mut info = session_json(dir, "session.json", Value::Null)?;
    ensure!(info.is_object(), "Missing session");
    if expected.is_some() && info["title"].as_str() != expected {
        return Ok(false);
    }
    info["title"] = json!(title.trim());
    dir.write("session.json", &serde_json::to_vec_pretty(&info)?)?;
    Ok(true)
}

/// Change a picker entry under its session lock after explicit confirmation.
pub(crate) fn manage(store: &Store, id: &str, title: Option<&str>) -> Result<()> {
    let record = archive(store, Some(id))?;
    ensure!(record.id == id, "Session changed");
    let dir = Store(store.sessions()?.join(id));
    let _lock = lock(&dir)?;
    if let Some(title) = title {
        rename(&dir, title, None)?;
        Ok(())
    } else {
        trash(store, &record, &dir)
    }
}

pub fn command(store: &Store, options: Options) -> Result<()> {
    let Some(action) = options.action else {
        return list_limit(store, options.all, options.limit.unwrap_or(30));
    };
    let id = match &action {
        Action::List => return list_limit(store, options.all, options.limit.unwrap_or(30)),
        Action::Export { id } | Action::Rename { id, .. } | Action::Rm { id } => id,
    };
    let record = archive(store, Some(id))?;
    let dir = Store(store.sessions()?.join(&record.id));
    let _lock = lock(&dir)?;
    match action {
        Action::Export { .. } => {
            let output = options.output.as_deref();
            let format = if options.html {
                Format::Html
            } else if options.export_json {
                Format::Json
            } else {
                Format::infer(output)
            };
            export_format(&dir, output, format)?;
        }
        Action::Rename { name, .. } => {
            rename(&dir, &name, None)?;
        }
        Action::Rm { .. } => {
            if !options.yes {
                eprint!(
                    "Move {} ({}) to trash? [y/N] ",
                    single_line(&record.id),
                    single_line(&record.title)
                );
                std::io::stderr().flush()?;
                let mut line = String::new();
                std::io::stdin().read_line(&mut line)?;
                ensure!(line.trim().eq_ignore_ascii_case("y"), "Cancelled");
            }
            trash(store, &record, &dir)?;
            ui_println!("Moved {} to trash.", single_line(&record.id));
        }
        Action::List => unreachable!("handled above"),
    }
    Ok(())
}

/// Remove the generated project preamble from Freehand's first journal entry.
pub(crate) fn user_text(event: &Value) -> &str {
    let text = event["text"].as_str().unwrap_or_default();
    // Coder records the user's exact text, including literal context tags.
    if event.get("type").is_none() && text.starts_with("<context>") {
        text.split_once("</context>")
            .map_or("", |(_, rest)| rest.trim())
    } else {
        text
    }
}

/// A bounded read of a saved command. Once we skipped bytes, it is no
/// longer possible to give an exact count of omitted Unicode characters.
pub(crate) struct ToolLog {
    pub text: String,
    pub clipped: bool,
}

fn artifact(dir: &Store, name: &str) -> Option<fs::File> {
    use std::os::unix::fs::MetadataExt;
    let file = files::reader(dir, name).ok()?;
    (file.metadata().ok()?.nlink() == 1).then_some(file)
}

pub(crate) fn tool_log(dir: &Store, raw: &Path, command: Option<&str>) -> Option<ToolLog> {
    use std::io::{Read, Seek, SeekFrom};
    const MAX_BYTES: u64 = 4_000_000;
    // Imported sessions can have stale absolute paths. Never follow them outside the session.
    if raw.extension()? != "txt" {
        return None;
    }
    let name = raw.file_name()?.to_str()?;
    let mut file = artifact(dir, &format!("log/outputs/{name}"))?;
    let size = file.metadata().ok()?.len();
    let clipped = size > MAX_BYTES;
    let mut bytes = Vec::new();
    let chunk = if clipped { MAX_BYTES / 2 } else { size };
    (&mut file).take(chunk).read_to_end(&mut bytes).ok()?;
    if clipped {
        bytes.extend_from_slice(format!("\n…[{} bytes omitted]…\n", size - MAX_BYTES).as_bytes());
        file.seek(SeekFrom::Start(size - chunk)).ok()?;
        file.take(chunk).read_to_end(&mut bytes).ok()?;
    }
    let text = String::from_utf8_lossy(&bytes);
    let body =
        if let Some(content) = command.and_then(|cmd| text.strip_prefix(&format!("$ {cmd}\n"))) {
            content
        } else if text.starts_with("$ ") {
            text.split_once('\n').map_or("", |(_, s)| s)
        } else {
            &text
        };
    Some(ToolLog {
        text: body.trim_end_matches('\n').to_owned(),
        clipped,
    })
}

/// Resolve journal output from Coder or a Freehand session's own outputs directory.
pub(crate) fn tool_result<'a>(
    dir: &Store,
    event: &'a Value,
    command: Option<&str>,
) -> std::borrow::Cow<'a, str> {
    use std::borrow::Cow;
    let Some(raw) = event["output"].as_str() else {
        return Cow::Borrowed(event["result"].as_str().unwrap_or_default());
    };
    // Coder journals the preview sent to the model. Recover clipped output
    // from this session's log before applying the reader's own line limit.
    let mut text = if let Some(result) = event["result"].as_str() {
        let location = format!("; full output: {raw}]…");
        if !result.split_once(&location).is_some_and(|(head, _)| {
            head.ends_with(" chars truncated") || head.ends_with(" bytes omitted here")
        }) {
            return Cow::Borrowed(result);
        }
        let Some(log) = tool_log(dir, Path::new(raw), command) else {
            return Cow::Owned(result.replace(&location, "]…"));
        };
        log.text
    } else {
        tool_log(dir, Path::new(raw), command)
            .map_or_else(|| "[Tool output unavailable]".into(), |log| log.text)
    };
    if let Some(code) = event["exit_code"].as_i64() {
        if !text.is_empty() {
            text.push('\n');
        }
        let status = if event["killed"] == true {
            "killed (timeout)".to_owned()
        } else {
            format!("exit {code}")
        };
        let seconds = event["duration_s"].as_f64().unwrap_or_default();
        text.push_str(&format!("[{status}, {seconds:.1}s]"));
    }
    Cow::Owned(text)
}

/// Both exports reserve the last line for the exit status, separately
/// from their head and tail budgets for the command's actual output.
pub(crate) fn output_preview<'a>(
    event: &Value,
    result: &'a str,
    half: usize,
) -> (usize, std::borrow::Cow<'a, str>) {
    use std::borrow::Cow;
    let status = event["exit_code"].is_i64()
        && result
            .lines()
            .next_back()
            .is_some_and(|line| line.starts_with("[exit ") || line.starts_with("[killed "));
    let count = result.lines().count() - usize::from(status);
    if count <= 2 * half {
        return (count, Cow::Borrowed(result));
    }
    let skipped = count - 2 * half;
    let note = format!("… {skipped} lines omitted …");
    let preview = result
        .lines()
        .take(half)
        .chain([note.as_str()])
        .chain(result.lines().skip(count - half))
        .collect::<Vec<_>>()
        .join("\n");
    (count, Cow::Owned(preview))
}

/// A file printed by a command can contain Markdown fences of its own.
/// Keep those lines inside the code block and the next reply outside it.
fn code_block(
    output: &mut impl Write,
    language: &str,
    command: Option<&str>,
    body: &str,
) -> Result<()> {
    let width = command
        .into_iter()
        .chain([body])
        .flat_map(|line| line.split(['\r', '\n']))
        .map(|line| line.trim_start().bytes().take_while(|&c| c == b'`').count())
        .max()
        .unwrap_or_default();
    let fence = "`".repeat((width + 1).max(4));
    writeln!(output, "{fence}{language}")?;
    if let Some(cmd) = command {
        writeln!(output, "$ {cmd}")?;
    }
    for line in body.lines() {
        writeln!(output, "{line}")?;
    }
    writeln!(output, "{fence}\n")?;
    Ok(())
}

fn export_markdown(dir: &Store, output: &mut impl Write) -> Result<()> {
    let record = Record::archive(dir)?;
    let title = if record.title.is_empty() {
        &record.id
    } else {
        &record.title
    };
    writeln!(
        output,
        "# {title}\n\nCoder session `{}` · {} · {} {}\n",
        record.id,
        record.cwd.display(),
        record.route.provider,
        record.route.model
    )?;
    let mut command: Option<String> = None;
    for event in timeline(dir)? {
        let text = event["text"].as_str().unwrap_or_default();
        let kind = kind(&event);
        if matches!(
            kind,
            Some(
                "user"
                    | "assistant"
                    | "tool_call"
                    | "tool_start"
                    | "transcript_edit"
                    | "interrupt"
                    | "finish"
            )
        ) && let Some(cmd) = command.take()
        {
            code_block(output, "console", Some(&cmd), "")?;
        }
        match kind {
            Some("user") if event["context_only"] == true => {
                writeln!(output, "## You (shared)\n")?;
                code_block(output, "text", None, text)?;
            }
            Some("user") => {
                let text = user_text(&event);
                let label = if event["queued"] == true {
                    " (queued while the model worked)"
                } else {
                    ""
                };
                writeln!(output, "## You{label}\n\n{text}\n")?;
            }
            Some("assistant") if !text.is_empty() => writeln!(output, "## Model\n\n{text}\n")?,
            Some("tool_start" | "tool_call") => {
                let args = event["args"]
                    .as_str()
                    .and_then(|s| serde_json::from_str::<Value>(s).ok())
                    .unwrap_or_else(|| event["args"].clone());
                let name = event["tool"].as_str().or_else(|| event["name"].as_str());
                if let Some(cmd) = args["command"].as_str() {
                    command = Some(cmd.to_owned());
                } else if name == Some("apply_patch")
                    && let Some(patch) = args["patch"].as_str()
                {
                    code_block(output, "diff", None, patch)?;
                } else if name == Some("finish")
                    && let Some(summary) = args["summary"].as_str()
                {
                    writeln!(output, "**Finished:** {summary}\n")?;
                } else {
                    code_block(output, "json", None, &args.to_string())?;
                }
            }
            Some("tool_result" | "tool_end") => {
                let cmd = command.take();
                let result = tool_result(dir, &event, cmd.as_deref());
                let (_, preview) = output_preview(&event, &result, 30);
                code_block(output, "console", cmd.as_deref(), &preview)?;
            }
            Some("compaction" | "compaction_failed") => {
                writeln!(output, "*{}*\n", compaction_note(&event))?
            }
            Some("transcript_edit") => writeln!(output, "*{}*\n", edit_note(&event))?,
            Some("interrupt") => writeln!(output, "> Interrupted\n")?,
            _ => {}
        }
    }
    if let Some(cmd) = command {
        code_block(output, "console", Some(&cmd), "")?;
    }
    if let Some(summary) = usage_summary(dir)? {
        writeln!(output, "---\n\n{summary}")?;
    }
    Ok(())
}

pub(crate) fn usage_summary(dir: &Store) -> Result<Option<String>> {
    let meta = read_json(dir, ".state/meta.json", Value::Null, true)?;
    if meta.is_object() {
        let n = |k: &str| meta[k].as_u64().unwrap_or_default();
        let cached = crate::usage::saved_cache_ratio(&meta)
            .map(|r| format!(" ({r} cached)"))
            .unwrap_or_default();
        let tokens = if crate::usage::complete(&meta, false) {
            format!(
                "input {} tokens{cached} · output {}",
                grouped(n("input_tokens")),
                grouped(n("output_tokens"))
            )
        } else {
            "total tokens unknown".into()
        };
        let price = evidence::amount(&meta["cost_usd"])
            .filter(|_| meta["summary_submission"].is_null() && evidence::priced(&meta, false))
            .map(|usd| crate::usage::display_cost(usd, meta["auth"] == "chatgpt"))
            .unwrap_or_else(|| "cost unknown".into());
        Ok(Some(format!(
            "{} model calls · {} tool calls · {tokens} · {price}",
            n("model_calls"),
            n("tool_calls")
        )))
    } else {
        Ok(None)
    }
}

fn short_tokens(count: u64) -> String {
    match count {
        0..1000 => count.to_string(),
        1000..1_000_000 => format!("{:.1}K", count as f64 / 1000.),
        _ => format!("{:.1}M", count as f64 / 1_000_000.),
    }
}

pub(crate) fn edit_note(event: &Value) -> String {
    let tokens = event["tokens_before"]
        .as_u64()
        .filter(|&n| n > 0)
        .zip(event["tokens_after_est"].as_u64());
    if let Some(images) = event["viewed"].as_array().filter(|a| !a.is_empty()) {
        let mut sizes = images
            .iter()
            .take(3)
            .map(|image| {
                let kb = image["kb"].as_u64().unwrap_or_default();
                match (image["w"].as_u64(), image["h"].as_u64()) {
                    (Some(w), Some(h)) if w > 0 && h > 0 => format!("{w}×{h}"),
                    _ => format!("{kb} KB"),
                }
            })
            .collect::<Vec<_>>()
            .join(", ");
        if images.len() > 3 {
            sizes.push_str(&format!(", +{}", images.len() - 3));
        }
        let plural = if images.len() == 1 { "" } else { "s" };
        let mut note = format!("Viewed {} image{plural} · {sizes}", images.len());
        if let Some((before, after)) = tokens {
            let sign = if after >= before { '+' } else { '-' };
            let delta = short_tokens(before.abs_diff(after));
            note.push_str(&format!(" · ≈{sign}{delta} tokens"));
        }
        return note;
    }
    let counts = match tokens {
        Some((before, after)) => format!(
            "{} → ≈{} tokens ({:+.0}%)",
            short_tokens(before),
            short_tokens(after),
            100. * (after as f64 - before as f64) / before as f64
        ),
        _ => {
            let (Some(before), Some(after)) = (
                event["items_before"]
                    .as_u64()
                    .or_else(|| event["before"].as_u64()),
                event["items_after"]
                    .as_u64()
                    .or_else(|| event["after"].as_u64()),
            ) else {
                return "Context edited".into();
            };
            format!("{} → {} items", grouped(before), grouped(after))
        }
    };
    let images = event["images_after"]
        .as_i64()
        .unwrap_or_default()
        .saturating_sub(event["images_before"].as_i64().unwrap_or_default());
    let delta = match images {
        0 => String::new(),
        1 | -1 => format!(" · {images:+} image"),
        _ => format!(" · {images:+} images"),
    };
    format!("Context edited · {counts}{delta}")
}

pub(crate) fn compaction_note(event: &Value) -> String {
    let tokens = |key: &str| grouped(event[key].as_u64().unwrap_or_default());
    let detail = event["economics"]
        .as_str()
        // Older compaction events appended a speculative next-step estimate.
        .map(|s| s.split_once(" · Est. ").map_or(s, |(expense, _)| expense))
        .map(|s| format!(" · {s}"))
        .unwrap_or_default();
    if let Some(error) = event["error"].as_str() {
        return format!("Context compaction failed{detail} — {error}");
    }
    format!(
        "Context compacted: {} → ~{} tokens · transcript archived{detail}",
        tokens("tokens_before"),
        tokens("estimated_tokens_after")
    )
}

pub(crate) fn grouped(n: u64) -> String {
    let mut text = n.to_string();
    for i in (1..text.len()).rev().skip(2).step_by(3) {
        text.insert(i, ',');
    }
    text
}

enum Format {
    Markdown,
    Html,
    Json,
}
impl Format {
    fn infer(path: Option<&Path>) -> Self {
        let ext = path
            .and_then(Path::extension)
            .and_then(|s| s.to_str())
            .unwrap_or_default();
        match ext.to_ascii_lowercase().as_str() {
            "htm" | "html" => Self::Html,
            "json" => Self::Json,
            _ => Self::Markdown,
        }
    }
}

pub fn export(dir: &Store, path: Option<&Path>) -> Result<()> {
    export_format(dir, path, Format::infer(path))
}
fn export_format(dir: &Store, path: Option<&Path>, format: Format) -> Result<()> {
    let Some(path) = path else {
        return render_export(dir, format, &mut std::io::stdout().lock());
    };
    // Do not leave a partial export at its final name or overwrite a file
    // that another writer published while rendering.
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let mut tmp = tempfile::NamedTempFile::new_in(parent)?;
    render_export(dir, format, tmp.as_file_mut())?;
    tmp.persist_noclobber(path).map_err(|e| e.error)?;
    Ok(())
}

fn render_export(dir: &Store, format: Format, output: &mut impl Write) -> Result<()> {
    if !matches!(format, Format::Json) {
        ensure!(
            !dir.0.join("log").is_symlink(),
            "Invalid session log directory"
        );
        check_file(dir, "log/journal.jsonl")?;
    }
    match format {
        Format::Markdown => export_markdown(dir, output)?,
        Format::Html => crate::html::export(output, dir)?,
        Format::Json => {
            let mut transcript = files::reader(dir, "transcript.json")?;
            std::io::copy(&mut transcript, output)?;
        }
    }
    output.flush()?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    // A duplicate FD models a descriptor held across fork, before exec.
    // Only managed session references participate in the ownership count.
    #[test]
    fn session_lock_ends_with_the_last_owner() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = Store(tmp.path().to_owned());
        let mut rows = Vec::new();
        for owners in 1..=4 {
            for copies in 0..=3 {
                let guard = lock(&dir).unwrap();
                let inherited: Vec<_> = (0..copies)
                    .map(|_| guard.file().try_clone().unwrap())
                    .collect();
                let mut active = vec![guard; owners];
                let probe = || match lock(&dir) {
                    Ok(_) => 1,
                    Err(e)
                        if matches!(
                            e.downcast_ref::<fs::TryLockError>(),
                            Some(fs::TryLockError::WouldBlock)
                        ) =>
                    {
                        0
                    }
                    Err(e) => panic!("{e:#}"),
                };
                let mut row = vec![owners, copies];
                while !active.is_empty() {
                    row.push(probe());
                    assert_eq!(row.last(), Some(&0));
                    active.pop();
                }
                row.push(probe());
                assert_eq!(row.last(), Some(&1), "owners={owners} copies={copies}");
                let next = lock(&dir).unwrap();
                drop(inherited);
                row.push(probe());
                assert_eq!(row.last(), Some(&0));
                drop(next);
                row.push(probe());
                assert_eq!(row.last(), Some(&1));
                rows.push(row);
            }
        }
        crate::receipts::observe("ownership.json", &rows);
    }

    #[test]
    fn edit_notes_bound_image_lists_and_keep_the_token_delta() {
        let image = serde_json::json!({"w":1400,"h":954,"kb":420});
        let mut edit = serde_json::json!({"viewed":[image,image], "tokens_before":5232,"tokens_after_est":22000});
        assert_eq!(
            edit_note(&edit),
            "Viewed 2 images · 1400×954, 1400×954 · ≈+16.8K tokens"
        );
        edit["viewed"] = serde_json::json!([image,image,{"kb":10},image,image]);
        edit["tokens_after_est"] = serde_json::json!(4232);
        assert_eq!(
            edit_note(&edit),
            "Viewed 5 images · 1400×954, 1400×954, 10 KB, +2 · ≈-1.0K tokens"
        );
        edit["viewed"] = Value::Null;
        edit["tokens_before"] = serde_json::json!(7800);
        edit["tokens_after_est"] = serde_json::json!(1560);
        assert_eq!(
            edit_note(&edit),
            "Context edited · 7.8K → ≈1.6K tokens (-80%)"
        );
    }

    #[test]
    fn history_prefers_the_active_folder_and_keeps_complete_pastes() {
        let temp = tempfile::tempdir().unwrap();
        let store = Store(temp.path().to_owned());
        let route = Route {
            gateway: Value::Null,
            provider: crate::config::RESPONSES.into(),
            base: String::new(),
            model: "fixture".into(),
            mode: "none".into(),
            key: None,
            effort: "low".into(),
        };
        let current = Record::new(&route, false, store.0.clone(), "").unwrap();
        let long = "λ".repeat(5000);
        for (name, time, local, text) in [
            ("local", 1, true, long.as_str()),
            ("away", 2, false, "elsewhere"),
            (&current.id, 3, true, "current draft"),
        ] {
            let mut record = current.clone();
            record.id = name.into();
            if !local {
                record.cwd = store.0.clone();
            }
            let dir = Store(store.0.join("sessions").join(name));
            fs::create_dir_all(&dir.0).unwrap();
            record.save(&dir).unwrap();
            dir.write(
                "messages.json",
                json!([{"text":text,"time":time}]).to_string().as_bytes(),
            )
            .unwrap();
        }
        assert_eq!(inputs(&store, &current), vec!["elsewhere", long.as_str()]);
    }
}
