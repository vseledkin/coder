//! Index and manage on-disk conversations without opening their credentials.

// Rust guideline compliant 2026-08-12

use crate::{auth::Store, config::Route};
use anyhow::{Context, Result, ensure};
use chrono::Utc;
use clap::{Args, Subcommand};
use serde_json::{Value, json};
use std::{
    env, fs,
    io::{BufRead, BufReader, Write},
    os::unix::fs::OpenOptionsExt,
    path::{Path, PathBuf},
};
use uuid::Uuid;

#[derive(Args)]
pub struct Options {
    /// Maximum number of rows returned by sessions or sessions list
    #[arg(long, global = true, default_value_t = 30)]
    limit: usize,
    #[arg(long)]
    all: bool,
    #[command(subcommand)]
    action: Option<Action>,
}
#[derive(Subcommand)]
enum Action {
    List {
        #[arg(long)]
        all: bool,
    },
    Export {
        id: String,
        /// Export a self-contained HTML page instead of Markdown
        #[arg(long, conflicts_with = "json")]
        html: bool,
        /// Export the editable JSON transcript instead of Markdown
        #[arg(long)]
        json: bool,
        #[arg(short, long)]
        output: Option<PathBuf>,
    },
    Rename {
        id: String,
        name: String,
    },
    Rm {
        id: String,
        /// Skip the confirmation prompt
        #[arg(short, long)]
        yes: bool,
    },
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
    let transcript: Value = dir.read("transcript.json", Value::Null).ok()?;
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
    Some(clip_title(
        text.rsplit("</context>").next().unwrap_or_default(),
    ))
}

impl Record {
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
            title: title
                .lines()
                .next()
                .unwrap_or_default()
                .chars()
                .take(80)
                .collect(),
            info: json!({"created":now.format("%Y-%m-%dT%H:%M:%S%z").to_string()}),
            config: json!({}),
            updated: now.timestamp_millis(),
            agent,
            route: route.clone(),
        })
    }

    pub(crate) fn load(dir: &Store) -> Result<Self> {
        let mut info: Value = dir.read("session.json", Value::Null)?;
        let id = info["id"]
            .as_str()
            .context("Missing session ID")?
            .to_owned();
        let cwd = PathBuf::from(info["cwd"].as_str().context("Missing cwd")?);
        let project = info["project"]
            .as_str()
            .map(PathBuf::from)
            .unwrap_or_else(|| cwd.clone());
        let config: Value = dir.read("config.json", json!({}))?;
        let route = if let Some(model) = config["model"].as_str() {
            let provider = config["provider"]
                .as_str()
                .unwrap_or(crate::config::RESPONSES);
            let (default_base, _, _) = crate::config::defaults(provider);
            Route {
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
            serde_json::from_value(info["route"].take())?
        };
        let messages: Vec<Value> = dir.read("messages.json", vec![]).unwrap_or_default();
        let updated = messages
            .last()
            .and_then(|v| v["time"].as_f64())
            .map(|v| (v * 1000.0) as i64)
            .or_else(|| info["updated"].as_i64())
            .or_else(|| {
                fs::metadata(dir.0.join(".state/meta.json"))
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
            .map(|s| {
                s.lines()
                    .next()
                    .unwrap_or_default()
                    .chars()
                    .take(80)
                    .collect()
            })
            .or_else(|| first_title(dir))
            .or_else(|| messages.first()?["text"].as_str().map(clip_title))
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
            agent,
        })
    }

    pub fn save(&self, dir: &Store) -> Result<()> {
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
        let mut cfg = self.config.clone();
        let r = &self.route;
        cfg["provider"] = json!(r.provider);
        cfg["model"] = json!(r.model);
        cfg["auth"] = json!(r.mode);
        cfg["api_base"] = json!(r.base);
        cfg["api_key_env"] = json!(r.key);
        cfg["reasoning_effort"] = json!(r.effort);
        cfg["workdir"] = json!(self.cwd);
        dir.write("config.json", &serde_json::to_vec_pretty(&cfg)?)?;
        dir.write("session.json", &serde_json::to_vec_pretty(&info)?)
    }
}

pub fn lock(dir: &Store) -> Result<fs::File> {
    fs::create_dir_all(dir.0.join(".state"))?;
    let file = fs::OpenOptions::new()
        .create(true)
        .append(true)
        .mode(0o600)
        .open(dir.0.join(".state/session.lock"))?;
    file.try_lock()
        .context("Session is already in use or cannot be locked")?;
    Ok(file)
}

pub fn journal(dir: &Store, event: &Value) -> Result<()> {
    let mut file = fs::OpenOptions::new()
        .create(true)
        .append(true)
        .mode(0o600)
        .open(dir.0.join("log/journal.jsonl"))?;
    let mut line = serde_json::to_vec(event)?;
    line.push(b'\n');
    file.write_all(&line)?;
    Ok(())
}

pub fn entries(store: &Store, all: bool) -> Result<Vec<Record>> {
    let cwd = env::current_dir()?.canonicalize()?;
    let root = store.0.join("sessions");
    let mut found = Vec::new();
    if !root.is_dir() {
        return Ok(found);
    }
    for entry in fs::read_dir(root)? {
        let entry = entry?;
        if !entry.file_type()?.is_dir() {
            continue;
        }
        let Ok(record) = Record::load(&Store(entry.path())) else {
            continue;
        };
        if entry.file_name() == record.id.as_str()
            && (all || record.cwd == cwd || record.project == cwd)
        {
            found.push(record);
        }
    }
    found.sort_by_key(|r| std::cmp::Reverse(r.updated));
    Ok(found)
}

/// Load prior inputs, with this directory most recent in the recall order.
pub(crate) fn inputs(store: &Store, current: &Record) -> Vec<String> {
    let mut old = entries(store, true).unwrap_or_default();
    old.retain(|r| r.id != current.id);
    old.sort_by_key(|r| (r.cwd != current.cwd, std::cmp::Reverse(r.updated)));
    let mut lines = vec![];
    for record in old {
        let dir = Store(store.0.join("sessions").join(record.id));
        let messages: Vec<Value> = dir.read("messages.json", vec![]).unwrap_or_default();
        for m in messages.iter().rev() {
            if let Some(text) = m["text"].as_str().filter(|s| !s.is_empty()) {
                lines.push(crate::terminal::clean(text));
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
    let records = entries(store, prefix.is_some())?;
    let Some(id) = prefix else {
        return Ok(records.into_iter().find(|r| {
            let dir = store.0.join("sessions").join(&r.id);
            dir.join("task.md").is_file()
                || dir.join("messages.json").is_file()
                || fs::metadata(dir.join("transcript.json")).is_ok_and(|m| m.len() > 32)
        }));
    };
    let mut matches = records.into_iter().filter(|r| r.id.starts_with(id));
    let first = matches.next().context("No session with that ID")?;
    ensure!(
        matches.next().is_none(),
        "Ambiguous session ID. Supply more characters."
    );
    Ok(Some(first))
}

pub fn list(store: &Store, all: bool) -> Result<()> {
    list_limit(store, all, usize::MAX)
}
fn list_limit(store: &Store, all: bool, limit: usize) -> Result<()> {
    let entries = entries(store, all)?;
    if entries.is_empty() {
        ui_println!("No saved sessions.");
    }
    for r in entries.into_iter().take(limit) {
        let date = chrono::DateTime::from_timestamp_millis(r.updated)
            .unwrap_or_default()
            .with_timezone(&chrono::Local);
        ui_println!(
            "{}  {}  {}  {}  {}",
            r.id,
            date.format("%Y-%m-%d %H:%M"),
            r.route.model,
            r.cwd.display(),
            r.title.escape_default()
        );
    }
    Ok(())
}

fn trash(store: &Store, record: &Record, dir: &Store) -> Result<()> {
    let trash = store.0.join("trash");
    fs::create_dir_all(&trash)?;
    ensure!(!trash.is_symlink(), "Invalid trash folder");
    let target = trash.join(&record.id);
    ensure!(!target.try_exists()?, "Session already in trash");
    dir.write(".trashed-at", b"")?;
    fs::rename(&dir.0, target)?;
    Ok(())
}

/// Change a picker entry under its session lock after explicit confirmation.
pub(crate) fn manage(store: &Store, id: &str, title: Option<&str>) -> Result<()> {
    let mut record = find(store, Some(id))?.context("Missing session")?;
    ensure!(record.id == id, "Session changed");
    let dir = Store(store.0.join("sessions").join(id));
    let _lock = lock(&dir)?;
    if let Some(title) = title {
        ensure!(!title.trim().is_empty(), "Enter a title");
        record.title = title.trim().to_owned();
        record.save(&dir)
    } else {
        trash(store, &record, &dir)
    }
}

pub fn command(store: &Store, options: Options) -> Result<()> {
    let Some(action) = options.action else {
        return list_limit(store, options.all, options.limit);
    };
    let id = match &action {
        Action::List { all } => return list_limit(store, *all || options.all, options.limit),
        Action::Export { id, .. } | Action::Rename { id, .. } | Action::Rm { id, .. } => id,
    };
    let mut record = find(store, Some(id))?.context("No session")?;
    let dir = Store(store.0.join("sessions").join(&record.id));
    let _lock = lock(&dir)?;
    match action {
        Action::Export {
            output, html, json, ..
        } => {
            let format = if html {
                Format::Html
            } else if json {
                Format::Json
            } else {
                Format::infer(output.as_deref())
            };
            export_format(&dir, output.as_deref(), format)?;
        }
        Action::Rename { name, .. } => {
            record.title = name;
            record.save(&dir)?;
        }
        Action::Rm { yes, .. } => {
            if !yes {
                eprint!(
                    "Move {} ({}) to trash? [y/N] ",
                    record.id,
                    crate::terminal::clean(&record.title)
                );
                std::io::stderr().flush()?;
                let mut line = String::new();
                std::io::stdin().read_line(&mut line)?;
                ensure!(line.trim().eq_ignore_ascii_case("y"), "Cancelled");
            }
            trash(store, &record, &dir)?;
            ui_println!("Moved {} to trash.", record.id);
        }
        Action::List { .. } => unreachable!("handled above"),
    }
    Ok(())
}

/// Resolve journal output from Coder or a Freehand session's own outputs directory.
pub(crate) fn tool_result<'a>(dir: &Store, event: &'a Value) -> std::borrow::Cow<'a, str> {
    use std::{borrow::Cow, io::Read};
    if let Some(result) = event["result"].as_str() {
        return Cow::Borrowed(result);
    }
    let Some(raw) = event["output"].as_str() else {
        return Cow::Borrowed("");
    };
    // Imported sessions can have stale absolute paths. Never follow them outside the session.
    let read = || -> Option<String> {
        let file = Path::new(raw).file_name()?;
        let root = dir.0.canonicalize().ok()?.join("log/outputs");
        let path = root.join(file);
        if path.extension()? != "txt" || path.canonicalize().ok()? != path || !path.is_file() {
            return None;
        }
        let mut bytes = Vec::new();
        fs::File::open(path)
            .ok()?
            .take(4_000_000)
            .read_to_end(&mut bytes)
            .ok()?;
        let text = String::from_utf8_lossy(&bytes);
        let body = if text.starts_with("$ ") {
            text.split_once('\n').map_or("", |(_, s)| s)
        } else {
            &text
        };
        Some(body.trim_end_matches('\n').to_owned())
    };
    let mut text = read().unwrap_or_else(|| "[Tool output unavailable]".into());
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

fn export_markdown(dir: &Store, output: &mut impl Write) -> Result<()> {
    let record = Record::load(dir)?;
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
    let file = match fs::File::open(dir.0.join("log/journal.jsonl")) {
        Ok(file) => Some(file),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        Err(e) => return Err(e.into()),
    };
    let mut console = false;
    for raw in file.into_iter().flat_map(|f| BufReader::new(f).lines()) {
        let Ok(event) = serde_json::from_str::<Value>(&raw?) else {
            continue;
        };
        let text = event["text"].as_str().unwrap_or_default();
        let kind = event["kind"].as_str().or_else(|| event["type"].as_str());
        if console
            && matches!(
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
            )
        {
            writeln!(output, "````\n")?;
            console = false;
        }
        match kind {
            Some("user") => {
                let label = if event["context_only"] == true {
                    " (shared)"
                } else if event["queued"] == true {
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
                if let Some(cmd) = args["command"].as_str() {
                    writeln!(output, "````console\n$ {cmd}")?;
                    console = true;
                } else {
                    writeln!(output, "````json\n{args}\n````\n")?;
                }
            }
            Some("tool_result" | "tool_end") => {
                let result = tool_result(dir, &event);
                if !console {
                    writeln!(output, "````console")?;
                }
                console = false;
                let count = result.lines().count();
                if count > 60 {
                    for line in result.lines().take(30) {
                        writeln!(output, "{line}")?;
                    }
                    writeln!(output, "… {} lines …", count - 60)?;
                    for line in result.lines().skip(count - 30) {
                        writeln!(output, "{line}")?;
                    }
                } else {
                    for line in result.lines() {
                        writeln!(output, "{line}")?;
                    }
                }
                writeln!(output, "````\n")?;
            }
            Some("transcript_edit") => writeln!(output, "*Context edited*\n")?,
            Some("interrupt") => writeln!(output, "> Interrupted\n")?,
            _ => {}
        }
    }
    if console {
        writeln!(output, "````\n")?;
    }
    let meta = dir.read(".state/meta.json", Value::Null)?;
    if meta.is_object() {
        let n = |k: &str| meta[k].as_u64().unwrap_or_default();
        let input = n("input_tokens");
        let cached = 100.0 * n("cached_tokens") as f64 / input.max(1) as f64;
        let price = match meta["cost_usd"].as_f64() {
            Some(cost) if meta["cost_known"] != false => format!("${cost:.2} at API prices"),
            _ => "cost unknown".into(),
        };
        writeln!(
            output,
            "---\n\n{} model calls · {} tool calls · input {} tokens ({cached:.0}% cached) · output {} · {price}",
            n("model_calls"),
            n("tool_calls"),
            grouped(input),
            grouped(n("output_tokens"))
        )?;
    }
    Ok(())
}

fn grouped(n: u64) -> String {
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
    let mut output: Box<dyn Write> = if let Some(path) = path {
        Box::new(
            fs::OpenOptions::new()
                .create_new(true)
                .write(true)
                .mode(0o600)
                .open(path)?,
        )
    } else {
        Box::new(std::io::stdout().lock())
    };
    match format {
        Format::Markdown => export_markdown(dir, &mut output)?,
        Format::Html => crate::html::export(
            &mut output,
            &serde_json::from_slice(&fs::read(dir.0.join("transcript.json"))?)?,
        )?,
        Format::Json => {
            std::io::copy(
                &mut fs::File::open(dir.0.join("transcript.json"))?,
                &mut output,
            )?;
        }
    }
    output.flush()?;
    Ok(())
}

pub fn stats(store: &Store, days: u32, by_model: bool) -> Result<()> {
    let since = Utc::now().timestamp() - i64::from(days) * 86400;
    #[derive(Default)]
    struct Total {
        calls: u64,
        input: u64,
        output: u64,
        cost: f64,
        unknown: u64,
    }
    let mut totals = std::collections::BTreeMap::<String, Total>::new();
    for record in entries(store, true)? {
        let Ok(file) = fs::File::open(
            store
                .0
                .join("sessions")
                .join(record.id)
                .join("log/journal.jsonl"),
        ) else {
            continue;
        };
        let mut local = std::collections::BTreeMap::<String, Total>::new();
        for line in BufReader::new(file).lines() {
            let Ok(v) = serde_json::from_str::<Value>(&line?) else {
                continue;
            };
            if v["type"] == "fork_origin" {
                local.clear();
                continue;
            }
            if (v["type"] != "usage" && v["kind"] != "model_call")
                || v["time"]
                    .as_i64()
                    .or_else(|| v["ts"].as_f64().map(|n| n as i64))
                    .unwrap_or_default()
                    < since
            {
                continue;
            }
            let model = if by_model {
                v["request_model"]
                    .as_str()
                    .or_else(|| v["model"].as_str())
                    .unwrap_or(&record.route.model)
            } else {
                ""
            };
            let total = local.entry(model.to_owned()).or_default();
            total.calls += 1;
            total.input += v["input"]
                .as_u64()
                .or_else(|| v["input_tokens"].as_u64())
                .unwrap_or_default();
            total.output += v["output"]
                .as_u64()
                .or_else(|| v["output_tokens"].as_u64())
                .unwrap_or_default();
            if let Some(n) = v["cost_usd"].as_f64() {
                total.cost += n;
            } else {
                total.unknown += 1;
            }
        }
        for (model, row) in local {
            let sum = totals.entry(model).or_default();
            sum.calls += row.calls;
            sum.input += row.input;
            sum.output += row.output;
            sum.cost += row.cost;
            sum.unknown += row.unknown;
        }
    }
    if totals.is_empty() {
        totals.insert(String::new(), Total::default());
    }
    for (
        model,
        Total {
            calls,
            input,
            output,
            cost,
            unknown,
        },
    ) in totals
    {
        let name = if model.is_empty() {
            "Coder".into()
        } else {
            format!("Coder · {}", crate::terminal::clean(&model))
        };
        ui_println!(
            "{name} · {days} days · {calls} calls · {input} input · {output} output · ${cost:.6} known cost · {unknown} unpriced"
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn history_prefers_the_active_folder_and_keeps_complete_pastes() {
        let temp = tempfile::tempdir().unwrap();
        let store = Store(temp.path().to_owned());
        let route = Route {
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
