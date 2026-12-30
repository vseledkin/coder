//! Run a standalone task in its original directory without installing a Python runtime.

// Rust guideline compliant 2026-08-12

use super::{OpenMode, Session, message};
use crate::{
    Cli, agent,
    auth::Store,
    config::Route,
    control::Control,
    history::{self, Record},
    oauth::OpenAi,
};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    fs,
    io::Write,
    path::{Path, PathBuf},
    process::ExitCode,
    sync::atomic::Ordering,
};

pub(crate) struct Runtime {
    pub home: PathBuf,
    pub workdir: PathBuf,
    pub message: bool,
    log: fs::File,
}

impl Runtime {
    /// Keep the task log independent of the user's stdout and provider response bodies.
    pub(crate) fn log(&self, message: std::fmt::Arguments<'_>) -> Result<()> {
        writeln!(
            &self.log,
            "{} {message}",
            chrono::Local::now().format("%H:%M:%S")
        )?;
        Ok(())
    }
}

/// A trusted task supplies its own prompt and provider settings. Credentials and
/// executable hooks always come from the invoking user's home.
pub(crate) fn run(
    cli: &Cli,
    home: &Store,
    oauth: &OpenAi,
    path: &Path,
    prompt: Option<&str>,
) -> Result<ExitCode> {
    ensure!(
        cli.first.is_empty()
            && cli.prompt.is_none()
            && cli.resume.is_none()
            && !cli.cont
            && !cli.fork
            && cli.worktree.is_none(),
        "run-session reads its task and state from the given directory"
    );
    let dir = Store(path.canonicalize()?);
    ensure!(
        prompt.is_none_or(|text| !text.trim().is_empty()),
        "Provide a nonempty message"
    );
    // Keep our copy of the lease through every diagnostic, including errors
    // before a Session can be constructed. A losing runner never writes.
    let lock = match history::lock(&dir) {
        Ok(lock) => lock,
        Err(error) => {
            crate::report_startup_error(cli.json, &error);
            return Ok(
                if matches!(
                    error.downcast_ref::<fs::TryLockError>(),
                    Some(fs::TryLockError::WouldBlock)
                ) {
                    ExitCode::from(2)
                } else {
                    ExitCode::FAILURE
                },
            );
        }
    };
    match start(cli, home, oauth, &dir, prompt, &lock) {
        Ok(status) => Ok(status),
        Err(error) => {
            if let Err(write) = dir.write(".state/last_error.txt", error.to_string().as_bytes()) {
                ui_eprintln!("Could not save the task diagnostic: {write}");
            }
            crate::report_startup_error(cli.json, &error);
            Ok(ExitCode::FAILURE)
        }
    }
}

fn start(
    cli: &Cli,
    home: &Store,
    oauth: &OpenAi,
    dir: &Store,
    prompt: Option<&str>,
    lock: &history::SessionLock,
) -> Result<ExitCode> {
    // Validate home settings for user hooks, but take the route from the task.
    crate::config::settings(home)?;
    let mut settings: Value = history::session_json(dir, "config.json", Value::Null)?;
    ensure!(
        settings.is_object(),
        "Expected a config.json object in the task directory"
    );
    let workdir = dir.0.join(settings["workdir"].as_str().unwrap_or("/app"));
    let route = Route::new(cli, &settings)?;
    crate::program::check_profile(cli, &route, &settings)?;
    let mut record = Record::new(&route, cli.allow_bash, workdir.clone(), "")?;
    record.cwd = workdir.clone();
    record.id = dir
        .0
        .file_name()
        .context("Missing task directory name")?
        .to_string_lossy()
        .into_owned();
    record.info["interactive"] = json!(false);
    settings["project_instructions"] = json!(false);
    record.config = settings;
    let mut session = Session::open_locked(
        home,
        &Value::Null,
        record,
        OpenMode::Task(&dir.0),
        cli.json,
        Some(lock.clone()),
    )?;
    execute(cli, home, oauth, &mut session, prompt, workdir).inspect_err(|_| {
        // Only record failure after the prior state has loaded successfully.
        // Never replace an unreadable transcript or reset usage counters.
        let crashes = session.extra["crashes"].as_u64().unwrap_or_default();
        session.extra["crashes"] = json!(crashes.saturating_add(1));
        session.extra["finish_summary"] = json!("Task failed. See .state/last_error.txt");
        if let Err(write) = session.save_meta("error") {
            ui_eprintln!("Could not save failure status: {write}");
        }
    })
}

fn execute(
    cli: &Cli,
    home: &Store,
    oauth: &OpenAi,
    session: &mut Session,
    prompt: Option<&str>,
    workdir: PathBuf,
) -> Result<ExitCode> {
    let dir = &session.dir;
    let route = session.record.route.clone();
    let settings = &session.record.config;
    let limit = match (cli.max_turns, settings.get("max_turns")) {
        (Some(n), _) => n.get(),
        (_, None) => 1000,
        (_, Some(Value::Null)) => u32::MAX,
        (_, Some(v)) => v
            .as_u64()
            .and_then(|n| u32::try_from(n).ok())
            .or_else(|| v.as_str()?.trim().parse::<u32>().ok())
            .context("Invalid max_turns. Expected a nonnegative integer or null.")?,
    };
    // Native tasks can request zero turns. The reviewed graph requires a
    // positive budget; reject zero before hooks or prompt publication.
    ensure!(
        cli.session_program.is_none() || limit > 0,
        "Sigil tasks require a positive max_turns"
    );
    let mut control = Control::task(cli)?;
    control.configure(cli, settings)?;
    let runtime = Runtime {
        home: home.0.clone(),
        workdir,
        message: prompt.is_some(),
        log: history::files::append(dir, "log/harness.log")?,
    };
    let action = if session.resumed {
        "resumed"
    } else {
        "started"
    };
    runtime.log(format_args!(
        "{action} at turn {}",
        session.meter.meta()["turn"]
    ))?;
    control.task = Some(runtime);
    crate::hooks::start(session, Some(&control));
    let started = std::time::Instant::now();
    let answer = match agent::check_cost(session, &control) {
        Err(error) => Err(error),
        Ok(()) => {
            if let Some(text) = prompt {
                append_prompt(session, &route, text)?;
            } else if !session.resumed {
                let task = history::files::text(dir, "task.md").context("Cannot read task.md")?;
                session.items.push(message(&route.provider, "user", &task));
                session.save("running")?;
            }
            control.begin();
            crate::program::run_turn(home, &Value::Null, &route, oauth, session, limit, &control)
        }
    };
    let (status, summary) = match answer {
        Ok(answer) if prompt.is_some() => ("replied", answer),
        Ok(answer) => ("done", answer),
        Err(error) => {
            let status = if control.cancelled.load(Ordering::Relaxed) {
                "interrupted"
            } else {
                agent::stop_status(&error)
            };
            session.stopped(&route, &control, status)?;
            let summary = match error.downcast_ref::<agent::Limit>() {
                Some(agent::Limit::Turns(n)) => format!("max_turns={n} reached"),
                Some(agent::Limit::Cost(cap)) => format!("max_cost_usd={cap} reached"),
                None => error.to_string(),
            };
            (status, summary)
        }
    };
    crate::hooks::finish(session, status, started, Some(&control));
    session.result(status, &summary, prompt.is_some())?;
    if let Some(task) = &control.task {
        task.log(format_args!(
            "finished {status} after {} turns",
            session.meter.meta()["turn"]
        ))?;
    }
    session.log(
        json!({"type":"result","status":status,"summary":summary,"usage":session.meter.meta()}),
    )?;
    if !cli.json {
        if matches!(status, "done" | "replied") {
            ui_println!("{summary}");
        } else {
            ui_eprintln!("{summary}");
        }
    }
    Ok(match status {
        "interrupted" => ExitCode::from(130),
        "error" | "stopped_usage_limit" => ExitCode::FAILURE,
        _ => ExitCode::SUCCESS,
    })
}

/// Persist the task input under the session lease before any request.
pub(crate) fn append_prompt(session: &mut Session, route: &Route, text: &str) -> Result<()> {
    let item = message(&route.provider, "user", text);
    if let Some(previous) = &mut session.rollback {
        previous.push(item.clone());
    }
    session.items.push(item);
    session.log(json!({"type":"user","text":text,"images":0}))?;
    session.save("running")?;
    Ok(())
}
