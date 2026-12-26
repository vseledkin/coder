//! Runs one phone job in a dedicated process and native conversation.

// Rust guideline compliant 2026-08-12

use crate::{
    Cli,
    acp::{Prompt, Sink, Stream, Turn},
    auth::Store,
    config::Route,
    control::Control,
    history::{self, Record},
    session::{OpenMode, RunOptions, Session},
};
use anyhow::{Result, ensure};
use reqwest::blocking::Client;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{
    collections::VecDeque,
    fs::{self, File},
    io::{self, BufRead, Read, Write},
    os::{
        fd::AsFd,
        unix::fs::{DirBuilderExt, MetadataExt},
    },
    path::{Path, PathBuf},
    sync::{
        Arc, LazyLock, Mutex,
        atomic::{AtomicBool, Ordering},
    },
    time::{Duration, Instant},
};
use uuid::Uuid;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    session: String,
    job: String,
    text: String,
    title: String,
    dev: u64,
    ino: u64,
}

impl Request {
    fn cwd(&self) -> Result<PathBuf> {
        let here = fs::metadata(".")?;
        ensure!(
            (here.dev(), here.ino()) == (self.dev, self.ino),
            "Wrong workspace"
        );
        let path = std::env::current_dir()?.canonicalize()?;
        let target = path.symlink_metadata()?;
        ensure!(
            target.is_dir() && (target.dev(), target.ino()) == (self.dev, self.ino),
            "Workspace changed"
        );
        Ok(path)
    }

    fn open(
        &self,
        cli: &Cli,
        store: &Store,
        settings: &Value,
        cwd: &Path,
    ) -> Result<(Session, File)> {
        let mut route = Route::new(cli, settings)?;
        if cli.effort.is_some() {
            ensure!(
                crate::catalog::efforts(store, &route).contains(&route.effort.as_str()),
                "Unsupported effort"
            );
        } else {
            crate::catalog::fit(store, &mut route);
        }
        let root = store.sessions()?;
        let bindings = Store(store.0.join("phone-bindings"));
        for path in [&root, &bindings.0] {
            fs::DirBuilder::new()
                .recursive(true)
                .mode(0o700)
                .create(path)?;
            ensure!(
                path.symlink_metadata()?.is_dir(),
                "Invalid storage directory"
            );
        }
        let dir = Store(root.join(&self.session));
        let binding = bindings.0.join(&self.session);
        // Keep the reservation outside editable history: deleting a conversation
        // must not cause a later job to silently start over with the same ID.
        let resume = binding.try_exists()?;
        if !resume {
            fs::DirBuilder::new().mode(0o700).create(&dir.0)?;
        }
        let identity = || -> Result<String> {
            let meta = dir.0.symlink_metadata()?;
            ensure!(meta.is_dir(), "Invalid session directory");
            Ok(format!(
                "{}:{}:{}:{}",
                self.dev,
                self.ino,
                meta.dev(),
                meta.ino()
            ))
        };
        let key = identity()?;
        let load = || -> Result<Record> {
            ensure!(
                history::files::text(&bindings, &self.session)? == key,
                "Session replaced"
            );
            let record = Record::load(&dir)?;
            ensure!(
                record.id == self.session
                    && record.cwd == cwd
                    && record.config["workdir"].as_str().map(Path::new) == Some(cwd)
                    && route.permits_refresh(&record.route),
                "Session changed"
            );
            Ok(record)
        };
        let (record, mode) = if resume {
            (load()?, OpenMode::Resume)
        } else {
            let mut record = Record::new(&route, cli.allow_bash, cwd.to_owned(), &self.title)?;
            ensure!(record.cwd == cwd, "Workspace changed");
            record.id.clone_from(&self.session);
            record.info["interactive"] = json!(true);
            record.config["max_turns"] = json!(cli.max_turns.map(|n| n.get()));
            (record, OpenMode::New)
        };
        let lease = history::open_lock(&dir, "acp.lock")?;
        lease.try_lock()?;
        ensure!(
            identity()? == key && self.cwd()? == cwd,
            "Directory changed"
        );
        let saved_config = resume.then(|| record.config.clone());
        let mut session = Session::open(store, settings, record, mode, false)?;
        ensure!(identity()? == key, "Session changed");
        if resume {
            // Validate again under both the editor lease and native writer lock.
            ensure!(
                Some(load()?.config) == saved_config,
                "Session settings changed"
            );
            session.apply_run_options(
                store,
                RunOptions {
                    model: cli.model.clone(),
                    effort: cli.effort.clone(),
                },
            )?;
        } else {
            let mut file = File::create_new(binding)?;
            file.write_all(key.as_bytes())?;
            file.sync_all()?;
        }
        session.set_bash(cli.allow_bash)?;
        Ok((session, lease))
    }
}

// Route names may include private deployments, accounts, or credentials. Only
// display underlying names recognized by a shipped catalog, never a local cache.
fn model_label(slug: &str) -> &str {
    static MODELS: LazyLock<Value> = LazyLock::new(|| {
        serde_json::from_str(include_str!("../models.json")).expect("valid bundled model metadata")
    });
    static EFFORTS: LazyLock<Value> = LazyLock::new(|| {
        serde_json::from_str(include_str!("../efforts.json")).expect("valid bundled efforts")
    });
    if MODELS.get(slug).is_some()
        || EFFORTS
            .as_object()
            .is_some_and(|services| services.values().any(|models| models.get(slug).is_some()))
    {
        slug
    } else {
        "Custom model"
    }
}

fn status(session: &Session) -> String {
    let route = &session.record.route;
    let slug = crate::chat::slug(route);
    let effort = match route.effort.as_str() {
        level @ ("none" | "low" | "medium" | "high" | "xhigh" | "max") => level,
        _ => "default",
    };
    let meter = &session.meter;
    let mut totals = meter.token_status(true);
    // token_status omits cost until the first call.
    if meter.calls() == 0 {
        totals.push_str(" · ");
        totals.push_str(&meter.known_cost().map_or_else(
            || "cost unknown".to_owned(),
            |usd| crate::usage::display_cost(usd, meter.plan_pricing()),
        ));
    }
    format!(
        "{} · {effort} · Session {totals} · Context {}",
        model_label(&slug),
        meter.context_status(session.context_estimate),
    )
}

// Keep incomplete terminal controls out of every snapshot, even when an OSC
// payload or its two-character terminator spans multiple provider deltas.
#[derive(Clone, Copy, Default)]
enum Escape {
    #[default]
    Text,
    Start,
    Intermediate,
    Csi,
    Payload,
    Terminator,
}

#[derive(Default)]
struct Answer {
    text: String,
    escape: Escape,
}

pub(super) fn display_answer(text: &str) -> String {
    let mut answer = Answer::default();
    answer.push(text);
    answer.text
}

impl Answer {
    fn push(&mut self, delta: &str) {
        use Escape::{Csi, Intermediate, Payload, Start, Terminator, Text};
        for ch in delta.chars() {
            self.escape = match (self.escape, ch) {
                (Terminator, '\\') | (Payload | Terminator, '\x07' | '\u{9c}') => Text,
                (Payload | Terminator, '\x1b') => Terminator,
                (Payload | Terminator, _) => Payload,
                (_, '\x1b') => Start,
                (_, '\u{9b}') | (Start, '[') => Csi,
                (_, '\u{90}' | '\u{98}' | '\u{9d}'..='\u{9f}')
                | (Start, 'P' | 'X' | ']' | '^' | '_') => Payload,
                (Start | Intermediate, ' '..='/') => Intermediate,
                (Start | Intermediate, '0'..='~') | (Csi, '@'..='~') => Text,
                (Csi, ' '..='?') => Csi,
                (state, c) if c.is_control() && !matches!((state, c), (Text, '\n' | '\t')) => state,
                _ => {
                    self.text.push(ch);
                    Text
                }
            };
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
enum State {
    Running,
    Done,
    Failed,
    Stopped,
}

#[derive(Serialize)]
struct Tool {
    name: &'static str,
    state: State,
}

#[derive(Default, Serialize)]
struct Tools(VecDeque<Tool>);

impl Tools {
    fn start(&mut self, name: &'static str) {
        // Calls execute serially. Keep only the phone's most recent 16 calls.
        self.finish(State::Stopped);
        if self.0.len() == 16 {
            self.0.pop_front();
        }
        self.0.push_back(Tool {
            name,
            state: State::Running,
        });
    }

    fn complete(&mut self, success: bool, cancelled: bool) {
        self.finish(if cancelled {
            State::Stopped
        } else if success {
            State::Done
        } else {
            State::Failed
        });
    }

    fn finish(&mut self, state: State) {
        if let Some(tool) = self
            .0
            .back_mut()
            .filter(|tool| tool.state == State::Running)
        {
            tool.state = state;
        }
    }
}

struct Output {
    pipe: File,
    answer: Answer,
    activity: &'static str,
    status: String,
    tools: Tools,
    last: Instant,
}

impl Output {
    fn send(&mut self, kind: &str, activity: &'static str) -> io::Result<()> {
        self.activity = activity;
        self.last = Instant::now();
        let frame = json!({"type":kind,"answer":self.answer.text,"activity":activity,
            "status":self.status,"tools":self.tools});
        writeln!(self.pipe, "{frame}")
    }

    fn progress(&mut self, event: Stream<'_>, cancelled: bool) -> io::Result<()> {
        let activity = match event {
            Stream::Text(text) => {
                self.answer.push(text);
                "Writing"
            }
            Stream::Thinking => "Thinking",
            Stream::ToolStarted(name) => {
                self.tools.start(name);
                "Running tool"
            }
            Stream::ToolFinished { success } => {
                self.tools.complete(success, cancelled);
                if cancelled { "Stopping" } else { "Thinking" }
            }
            Stream::Retry => {
                self.answer = Answer::default();
                "Retrying"
            }
        };
        // Coalesce token bursts, but publish each activity transition immediately.
        if self.activity != activity
            || (activity == "Writing" && self.last.elapsed() >= Duration::from_millis(50))
        {
            self.send("progress", activity)?;
        }
        Ok(())
    }
}

fn run(
    mut cli: Cli,
    store: Store,
    client: Client,
    output: Arc<Mutex<Output>>,
) -> Result<(&'static str, String)> {
    // One bounded JSON line leaves buffered cancellation bytes on the same stdin.
    let mut line = String::new();
    io::stdin().lock().take(65_536).read_line(&mut line)?;
    ensure!(line.ends_with('\n'), "Incomplete job");
    let request: Request = serde_json::from_str(&line)?;
    let cwd = request.cwd()?;
    ensure!(
        Uuid::parse_str(&request.session)?.to_string() == request.session,
        "Invalid session"
    );
    Uuid::parse_str(&request.job)?;
    ensure!(
        !request.text.trim().is_empty()
            && request.text.len() <= 8192
            && !request.text.contains('\0'),
        "Invalid prompt"
    );

    // Only the private, close-on-exec pipe may carry worker frames. Native
    // diagnostics and inherited subprocess output must never reach the host.
    let null = File::options().write(true).open("/dev/null")?;
    nix::unistd::dup2_stderr(&null)?;
    nix::unistd::dup2_stdout(&null)?;
    cli.json = false;
    let cancel = Arc::new(AtomicBool::new(false));
    let disconnected = Arc::clone(&cancel);
    let stream = Arc::clone(&output);
    let sink = Sink::local(cwd.clone(), move |event| {
        if stream
            .lock()
            .expect("worker output poisoned")
            .progress(event, disconnected.load(Ordering::Relaxed))
            .is_err()
        {
            disconnected.store(true, Ordering::Relaxed);
        }
    });
    let mut control = Control::detached(&cli, sink, Arc::clone(&cancel))?;
    control.begin();
    std::thread::Builder::new().spawn(move || {
        // The only valid follow-up is cancel. Fail closed on EOF or malformed input.
        let mut command = String::new();
        let _ = io::stdin().lock().take(8).read_line(&mut command);
        cancel.store(true, Ordering::Relaxed);
    })?;
    let settings = crate::config::settings(&store)?;
    let (mut session, _lease) = request.open(&cli, &store, &settings, &cwd)?;
    ensure!(request.cwd()? == cwd, "Workspace changed");
    output.lock().expect("worker output poisoned").status = status(&session);
    let limit = cli
        .max_turns
        .map(|n| n.get())
        .or_else(|| session.record.turn_limit())
        .unwrap_or(u32::MAX);
    let outcome = Turn {
        store,
        client,
        settings,
        refresh: session.resumed,
        limit,
    }
    .run(
        &mut control,
        &mut session,
        Prompt {
            text: request.text,
            images: vec![],
        },
        Some((&request.job, &cli)),
    );
    // Usage is accounted after streaming, including on interrupted turns.
    output.lock().expect("worker output poisoned").status = status(&session);
    outcome
}

/// Executes one host job, reporting only safe snapshots to the parent.
///
/// # Errors
/// Returns an error if the parent output pipe cannot be opened or written.
pub(super) fn entry(cli: Cli, store: Store, client: Client) -> Result<()> {
    let pipe = File::from(io::stdout().as_fd().try_clone_to_owned()?);
    let output = Arc::new(Mutex::new(Output {
        pipe,
        answer: Answer::default(),
        status: String::new(),
        tools: Tools::default(),
        activity: "",
        last: Instant::now(),
    }));
    let outcome = run(cli, store, client, Arc::clone(&output));
    let mut output = output.lock().expect("worker output poisoned");
    // A failure before finish_tool must not leave a running call on the phone.
    output
        .tools
        .complete(false, matches!(&outcome, Ok(("cancelled", _))));
    match outcome {
        Ok(("end_turn", answer)) => {
            output.answer = Answer::default();
            output.answer.push(&answer);
            output.send("done", "Done")?;
        }
        Ok(("cancelled", _)) => output.send("stopped", "Stopped")?,
        _ => output.send("failed", "Failed")?,
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{Answer, Tools, model_label};
    use serde_json::json;

    #[test]
    fn split_controls_never_enter_answer_snapshots() {
        let markdown = "## Café 🧑‍💻\n\t`[31m` **世界**";
        let mut answer = Answer::default();
        answer.push(markdown);
        for ch in "\x1b[31m\x1b]8;;hidden\x1b\\\u{9b}0m\u{9d}hidden\x07\x1b(B".chars() {
            answer.push(&ch.to_string());
            assert_eq!(answer.text, markdown);
        }
        answer.push("!\x1b]unfinished");
        assert_eq!(answer.text, format!("{markdown}!"));
    }

    #[test]
    fn recent_tools_preserve_completed_states_on_cancellation() {
        let mut tools = Tools::default();
        tools.start("MCP");
        for _ in 0..14 {
            tools.start("Bash");
            tools.complete(true, false);
        }
        tools.start("MCP");
        tools.complete(false, false);
        tools.start("Bash");
        assert_eq!(json!(tools)[15]["state"], "running");
        tools.complete(false, true);
        tools.complete(false, false);
        let rows = json!(tools);
        assert_eq!(rows.as_array().unwrap().len(), 16);
        assert_eq!(rows[0], json!({"name":"Bash","state":"done"}));
        assert_eq!(rows[14], json!({"name":"MCP","state":"failed"}));
        assert_eq!(rows[15], json!({"name":"Bash","state":"stopped"}));
    }

    #[test]
    fn model_labels_require_a_bundled_name() {
        assert_eq!(model_label("gpt-6.3-astra"), "gpt-6.3-astra");
        assert_eq!(model_label("private-deployment"), "Custom model");
        assert_eq!(model_label("gpt-6.3-astra\x1b[0m"), "Custom model");
    }
}
