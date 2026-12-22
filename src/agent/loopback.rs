//! Run graph-selected Full text turns against a local Responses fixture.
//!
//! No credentials, tools, hooks, user settings, ambient provider or caller URL.
//! The adapter retains opaque messages and usage until the graph settles them.

// Rust guideline compliant 2026-08-12

use super::{ProviderReply, Refusal, Turn};
use crate::{
    Cli,
    auth::Store,
    config::{RESPONSES, Route},
    control::Control,
    history::Record,
    oauth::OpenAi,
    session::{OpenMode, Session, task},
    transport::Transport,
};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use sigil_lang::Program;
use sigil_runtime::text::{self, Action, Adapter, Observation};
use std::{fs, num::NonZeroU16, os::unix::fs::DirBuilderExt, path::Path, process::ExitCode};

const MARKER: &str = ".sigil-loopback-v1";

// Refuse ordinary task directories, including empty pre-existing directories.
// This is a trusted local fixture path, not a filesystem sandbox.
fn directory(path: &Path) -> Result<std::path::PathBuf> {
    match fs::DirBuilder::new().mode(0o700).create(path) {
        Ok(()) => {
            fs::File::create_new(path.join(MARKER))?;
        }
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
            ensure!(
                path.symlink_metadata()?.is_dir()
                    && path
                        .join(MARKER)
                        .symlink_metadata()
                        .is_ok_and(|m| m.is_file()),
                "Expected a dedicated Sigil fixture directory"
            );
        }
        Err(e) => return Err(e.into()),
    }
    path.canonicalize().map_err(Into::into)
}

// These are preconditions for individual effects, not graph successors.
// In particular, settling a rejected reply cannot re-arm the same turn.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    Idle,
    Begun,
    Edited,
    Checked,
    Measured,
    Admitted,
    Prepared,
    Received,
    Refusal,
    Unusable,
    Decoded,
    Accepted,
    Closed,
}

struct Local<'a> {
    path: &'a Path,
    prompt: &'a str,
    settings: Value,
    control: &'a Control,
    http: Transport<'a>,
    session: Option<Session>,
    checkpoint: Option<Value>,
    received: Option<ProviderReply>,
    turn: Option<Turn>,
    usage: Option<Value>,
    phase: Phase,
    answer: Option<String>,
}

impl Local<'_> {
    fn open(&mut self, prompt: &str) -> Result<()> {
        ensure!(
            prompt == self.prompt && self.session.is_none(),
            "Invalid task binding"
        );
        let dir = directory(self.path)?;
        let route = self.http.route;
        let mut record = Record::new(route, false, dir.clone(), "")?;
        record.cwd = dir.clone();
        record.id = dir
            .file_name()
            .context("Missing task name")?
            .to_string_lossy()
            .into_owned();
        record.info["interactive"] = json!(false);
        record.config = self.settings.clone();
        let mut s = Session::open(
            self.http.store,
            &Value::Null,
            record,
            OpenMode::Task(&dir),
            false,
        )?;
        self.http.configure_session(&s)?;
        super::check_cost(&s, self.control)?;
        task::append_prompt(&mut s, route, prompt)?;
        self.session = Some(s);
        self.control.begin();
        Ok(())
    }

    // A changed graph may exit between SendAttempt and FinishTurn. Preserve
    // the receipt even then. Taking it before settlement prevents a second
    // accounting attempt on an I/O error.
    fn account_pending(&mut self) -> Result<()> {
        if let Some(usage) = self.usage.take() {
            let s = self.session.as_mut().context("Session not open")?;
            s.account(self.http.route, &usage, None)?;
            s.save_meta("running")?;
        }
        Ok(())
    }

    fn apply(&mut self, action: Action<'_>) -> Result<Observation> {
        if let Action::Open(prompt) = action {
            self.open(prompt)?;
            return Ok(Observation::Ready);
        }
        let s = self.session.as_mut().context("Session not open")?;
        let route = self.http.route;
        match (self.phase, action) {
            (Phase::Idle, Action::Begin) => {
                self.control.check()?;
                self.phase = Phase::Begun;
            }
            (Phase::Begun, Action::PrepareEdit) => {
                s.prepare_edit(route, "before the call")?;
                self.phase = Phase::Edited;
            }
            (Phase::Edited | Phase::Measured, Action::CheckCost) => {
                super::check_cost(s, self.control)?;
                self.phase = if self.phase == Phase::Edited {
                    Phase::Checked
                } else {
                    Phase::Admitted
                };
            }
            (Phase::Checked, Action::Measure) => {
                ensure!(
                    crate::compaction::full_fits(s, route, &[])?,
                    "Summary required outside loopback text profile"
                );
                self.phase = Phase::Measured;
            }
            (Phase::Admitted, Action::Prepare) => {
                self.checkpoint = Some(crate::compaction::checkpoint(s, route, &[]));
                self.phase = Phase::Prepared;
            }
            (Phase::Prepared, Action::Send) => {
                self.control.check()?;
                ensure!(self.usage.is_none(), "Unsettled response");
                s.log(json!({"type":"model_call","turn":s.meter.meta()["turn"].as_u64().unwrap_or(0)+1,"model":route.model}))?;
                let result = super::request(
                    &self.http,
                    &s.items,
                    &s.instructions,
                    &[],
                    &s.record.cwd,
                    &s.anthropic_ends,
                );
                s.meter.observe(self.http.timing.take());
                let reply = result?;
                self.usage = Some(reply.usage().clone());
                self.received = Some(reply);
                self.phase = Phase::Received;
            }
            (Phase::Received, Action::Decode) => {
                let reply = self.received.take().context("No new response")?;
                let (category, discarded) = reply.refusal_metadata();
                let turn = match reply.decode(&s.items, &mut s.anthropic_ends) {
                    Ok(t) if t.calls.is_empty() => t,
                    Err(e) if e.is::<Refusal>() => {
                        s.log(json!({"type":"refusal","category":category,"discarded_blocks":discarded}))?;
                        self.phase = Phase::Refusal;
                        return Ok(Observation::Refusal);
                    }
                    // An unsolicited tool call must never reach the shell.
                    _ => {
                        self.phase = Phase::Unusable;
                        return Ok(Observation::Unusable);
                    }
                };
                let observed = if turn.cutoff.is_some() {
                    Observation::Cutoff
                } else if crate::progress::visible(&turn.text) {
                    Observation::Final
                } else {
                    Observation::Empty
                };
                self.turn = Some(turn);
                self.phase = Phase::Decoded;
                return Ok(observed);
            }
            (Phase::Refusal, Action::RecordRefusal) => {
                self.phase = Phase::Closed;
                let usage = self.usage.take().context("Missing refusal receipt")?;
                s.finish_turn(route, vec![], &usage, false)?;
            }
            (Phase::Unusable, Action::AccountUnusable) => {
                self.phase = Phase::Closed;
                self.account_pending()?;
            }
            (Phase::Decoded, Action::Accept) => {
                let turn = self.turn.as_ref().context("Missing reply")?;
                let mut checkpoint = self.checkpoint.take().context("No checkpoint")?;
                checkpoint["tokens"] = json!(crate::usage::context_input(&turn.usage));
                s.extra["compaction_usage"] = checkpoint;
                self.phase = Phase::Accepted;
            }
            (Phase::Accepted, Action::Finish) => {
                let mut turn = self.turn.take().context("Missing turn")?;
                let visible = crate::progress::visible(&turn.text);
                let done = turn.cutoff.is_none() && visible;
                if visible {
                    s.log(json!({"type":"assistant","text":turn.text}))?;
                }
                if turn.cutoff.is_none() && !visible {
                    turn.items.retain(|item| item["role"] == "user");
                }
                turn.record_cutoff(route)?;
                let usage = self.usage.take().context("Missing receipt")?;
                s.finish_turn(route, turn.items, &usage, done)?;
                self.control.check()?;
                if done {
                    self.phase = Phase::Closed;
                    self.answer = Some(turn.text.clone());
                    return Ok(Observation::Answer(turn.text));
                }
                self.phase = Phase::Idle;
            }
            _ => bail!("Out-of-order loopback operation"),
        }
        Ok(Observation::Ready)
    }
}

impl Adapter for Local<'_> {
    fn perform(&mut self, action: Action<'_>) -> Result<Observation, &'static str> {
        self.apply(action).map_err(|_| "LoopbackFailure")
    }
}

pub(crate) fn run(
    program: &Program,
    path: &Path,
    port: NonZeroU16,
    limit: u32,
    prompt: &str,
) -> Result<ExitCode> {
    ensure!(!prompt.trim().is_empty(), "Provide a nonempty message");
    let isolated = tempfile::tempdir()?;
    let store = Store(isolated.path().to_owned());
    let settings = json!({
        "provider":RESPONSES, "api_base":format!("http://127.0.0.1:{port}"),
        "auth":"none", "model":"local", "stream":false, "project_instructions":false,
        "mid_turn_steering":false, "max_turns":limit, "request_max_retries":0,
        "stream_max_retries":0, "unbounded_connection_retries":false
    });
    let cli = Cli {
        timeout_s: Some(15),
        ..Cli::default()
    };
    let route = Route::new(&cli, &settings)?;
    ensure!(
        route.provider == RESPONSES && route.mode == "none" && route.base == settings["api_base"],
        "Invalid loopback route"
    );
    let mut control = Control::task(&cli)?;
    control.configure(&cli, &settings)?;
    let client = reqwest::blocking::Client::builder()
        .no_proxy()
        .redirect(reqwest::redirect::Policy::none())
        .build()?;
    let oauth = OpenAi::new(&client);
    let http = Transport::new(&store, &route, &oauth, Some(&control))?;
    let mut local = Local {
        path,
        prompt,
        settings,
        control: &control,
        http,
        session: None,
        checkpoint: None,
        received: None,
        turn: None,
        usage: None,
        phase: Phase::Idle,
        answer: None,
    };
    let report = text::execute(program, "Coder", prompt.to_owned(), limit, &mut local);
    let pending = local.usage.is_some();
    local.account_pending()?;
    let Some(session) = local.session.as_mut() else {
        bail!("Loopback entry rejected before session startup");
    };
    let (status, summary) = match report.exit() {
        "success" if report.succeeded() && !pending && local.answer.is_some() => (
            "replied",
            local.answer.take().context("Missing final answer")?,
        ),
        "TurnLimit" if local.phase == Phase::Idle && !pending => {
            ("stopped_max_turns", format!("max_turns={limit} reached"))
        }
        "EmptyReply" if !pending => (
            "error",
            "The model returned 3 consecutive responses with no final answer or tool calls.".into(),
        ),
        "Refused" if local.phase == Phase::Closed && local.answer.is_none() && !pending => {
            ("stopped_refusal", "Model declined the task".into())
        }
        _ => ("error", "Loopback text task failed".into()),
    };
    if status != "replied" {
        session.stopped(&route, &control, status)?;
    }
    session.result(status, &summary, true)?;
    let result =
        json!({"type":"result","status":status,"summary":summary,"usage":session.meter.meta()});
    session.log(result.clone())?;
    let mut output = result;
    output["graph"] = serde_json::to_value(report)?;
    ui_println!("{output}");
    Ok(if status == "error" {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    })
}
