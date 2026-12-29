//! Run graph-selected Coder turns on a fixture or an open provider session.
//!
//! Only isolated fixtures can open tasks or use fixture tools. Manual summary
//! authority comes from a distinct caller binding, never a model response.
//! The adapter retains opaque messages and usage until the graph settles them.

// Rust guideline compliant 2026-08-12

#[cfg(test)]
pub(super) mod foreground;

use super::{ProviderReply, Refusal, Turn};
use crate::{
    Cli,
    auth::Store,
    config::{RESPONSES, Route},
    control::Control,
    history::Record,
    oauth::OpenAi,
    progress::Reminder,
    session::{OpenMode, Session, task},
    transport::Transport,
};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use sigil_lang::Program;
use sigil_runtime::text::{self, Action, Adapter, Observation, SummaryOp, ToolGrant};
use std::{
    fs, num::NonZeroU16, os::unix::fs::DirBuilderExt, path::Path, process::ExitCode, time::Instant,
};

#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Fixture {
    Manual,
    Text,
    Tools,
    Steering,
    SteeredTools,
}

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
    Unopened,
    Idle,
    Begun,
    Edited,
    Checked,
    SteeringDrained,
    Compacting,
    Rejected,
    Reasoning,
    Unresolved,
    Image(u16),
    Input(u16),
    RepairImage(u16),
    RestoreInput(u16),
    Overflow,
    Replaced,
    Measured,
    Admitted,
    Polled,
    Prepared,
    Guarded,
    Restoring,
    Received,
    Drained,
    Refusal,
    Unusable,
    Decoded,
    Accepted,
    Reserved,
    Performed,
    Closed,
}

#[derive(Default)]
struct Progress(Option<Reminder>);

impl Progress {
    fn new(s: &Session) -> Self {
        Self(
            (s.record.agent && s.record.config["progress_updates"] == true)
                .then(|| Reminder::new(Instant::now())),
        )
    }

    fn queued(&mut self, now: Instant) {
        if let Some(reminder) = &mut self.0 {
            *reminder = Reminder::new(now);
        }
    }

    fn due(&mut self, now: Instant) -> Option<u8> {
        self.0.as_mut()?.due(now)
    }

    fn observe(&mut self, visible: bool, now: Instant) {
        if let Some(reminder) = &mut self.0 {
            reminder.observe(visible, now);
        }
    }
}

enum Binding<'a> {
    Fixture {
        path: &'a Path,
        prompt: &'a str,
        settings: &'a Value,
    },
    Owned(Box<Session>),
    Borrowed(&'a mut Session),
    Manual(&'a mut Session),
}

impl Binding<'_> {
    fn session(&mut self) -> Option<&mut Session> {
        match self {
            Self::Fixture { .. } => None,
            Self::Owned(s) => Some(s),
            Self::Borrowed(s) | Self::Manual(s) => Some(s),
        }
    }
}

struct Local<'a> {
    binding: Binding<'a>,
    settings: &'a Value,
    control: &'a Control,
    http: Transport<'a>,
    checkpoint: Option<Value>,
    received: Option<ProviderReply>,
    turn: Option<Turn>,
    usage: Option<Value>,
    phase: Phase,
    progress: Progress,
    answer: Option<String>,
    batch: crate::compaction::graph::Batch,
    latched: bool,
    resent: bool,
    recall: bool,
    recalled: bool,
    view: Option<super::context::View>,
    note: Option<String>,
    finalization: Option<(usize, bool, Value)>,
    // Recoverable provider errors stay local until the graph chooses an exit.
    rejection: Option<anyhow::Error>,
    fault: Option<anyhow::Error>,
    grant: ToolGrant,
    tools: Vec<Value>,
    seen: std::collections::HashSet<String>,
    reservation: Option<super::Reservation>,
    invalid: Option<&'static str>,
}

impl<'a> Local<'a> {
    fn new(
        binding: Binding<'a>,
        settings: &'a Value,
        control: &'a Control,
        http: Transport<'a>,
        grant: ToolGrant,
    ) -> Self {
        let mut tools = match grant {
            ToolGrant::Denied | ToolGrant::Goal => vec![],
            ToolGrant::Fixture | ToolGrant::Workspace | ToolGrant::WorkspaceGoal => {
                vec![crate::shell::spec()]
            }
        };
        if grant.has_goal() {
            tools.extend(crate::goal::tools());
        }
        Self {
            binding,
            settings,
            control,
            http,
            checkpoint: None,
            received: None,
            turn: None,
            usage: None,
            phase: Phase::Unopened,
            progress: Progress::default(),
            answer: None,
            batch: Default::default(),
            latched: false,
            resent: false,
            recall: false,
            recalled: false,
            view: None,
            note: None,
            finalization: None,
            rejection: None,
            fault: None,
            grant,
            tools,
            seen: Default::default(),
            reservation: None,
            invalid: None,
        }
    }

    // Check the existing session binding at each effect. A goal cannot
    // change the shell grant seen by the workspace validator or Scope.
    fn permissions(control: &Control, route: &Route, s: &Session) -> Result<ToolGrant> {
        let grant = crate::program::check_session(control, route, s)?;
        Ok(if s.goal.as_ref().is_some_and(crate::goal::Goal::active) {
            ensure!(
                control.interactive && control.acp.is_none(),
                "Goals require a terminal session"
            );
            grant.with_goal()
        } else {
            grant
        })
    }

    fn open(&mut self, prompt: &str, manual: bool) -> Result<()> {
        ensure!(self.phase == Phase::Unopened, "Invalid task binding");
        let (path, settings) = match &mut self.binding {
            Binding::Manual(s)
                if manual && prompt.is_empty() && self.grant == ToolGrant::Denied =>
            {
                // Measure the next main turn with its schema. The summary
                // child itself has neither a tool offer nor a dispatcher.
                if s.record.agent {
                    self.tools = vec![crate::shell::spec()];
                }
                // /compact already prepared the transcript and configured transport.
                self.batch = crate::compaction::graph::Batch::manual();
                self.phase = Phase::Compacting;
                return Ok(());
            }
            Binding::Borrowed(s) => {
                // The caller already started control and submitted the prompt.
                ensure!(
                    !manual
                        && prompt.is_empty()
                        && self.grant == Self::permissions(self.control, self.http.route, s)?,
                    "Invalid native session binding"
                );
                self.http.configure_session(s)?;
                super::prepare_context(s, self.control.context_policy);
                if self.grant.has_goal() {
                    self.http.configure_steering(&Value::Bool(false));
                } else {
                    self.http
                        .configure_steering(&s.record.config["mid_turn_steering"]);
                }
                self.progress = Progress::new(s);
                self.phase = Phase::Idle;
                return Ok(());
            }
            Binding::Fixture {
                path,
                prompt: expected,
                settings,
            } if prompt == *expected && self.grant != ToolGrant::Workspace => (*path, *settings),
            _ => bail!("Invalid task binding"),
        };
        if manual {
            ensure!(
                path.join(MARKER)
                    .symlink_metadata()
                    .is_ok_and(|m| m.is_file()),
                "Manual fixture requires a marked task"
            );
        }
        let dir = directory(path)?;
        let route = self.http.route;
        let mut record = Record::new(route, !self.tools.is_empty(), dir.clone(), "")?;
        record.cwd = dir.clone();
        record.id = dir
            .file_name()
            .context("Missing task name")?
            .to_string_lossy()
            .into_owned();
        record.info["interactive"] = json!(false);
        record.config = settings.clone();
        let mut s = Session::open(
            self.http.store,
            &Value::Null,
            record,
            OpenMode::Task(&dir),
            false,
        )?;
        self.http.configure_session(&s)?;
        self.http.configure_steering(&settings["mid_turn_steering"]);
        if manual {
            ensure!(s.resumed, "Manual fixture requires a saved session");
            s.prepare(route)?;
            self.batch = crate::compaction::graph::Batch::manual();
            self.phase = Phase::Compacting;
        } else {
            super::check_cost(&s, self.control)?;
            task::append_prompt(&mut s, route, prompt)?;
            super::prepare_context(&mut s, self.control.context_policy);
            self.progress = Progress::new(&s);
            self.phase = Phase::Idle;
        }
        self.binding = Binding::Owned(Box::new(s));
        self.control.begin();
        Ok(())
    }

    // Persist only batches released by a completed socket exchange. The
    // transport owns the acknowledgement order and returns unconsumed inputs.
    fn drain_continuations(&mut self) -> Result<()> {
        let native = matches!(self.binding, Binding::Borrowed(_));
        let s = self.binding.session().context("Session not open")?;
        let route = self.http.route;
        for (mut prior, inputs) in self.http.continued.take() {
            if native && s.record.config["keep_reasoning_items"] == false {
                super::omit_reasoning(&mut prior.items, &route.provider);
            }
            s.record_summaries(self.control)?;
            s.log(json!({"type":"assistant","text":prior.text}))?;
            prior.record_cutoff(route)?;
            s.finish_turn(route, prior.items, &prior.usage, false)?;
            for input in inputs {
                s.submit_queued(self.http.store, self.settings, route, &input, true)?;
            }
            self.progress.queued(Instant::now());
            s.log(json!({"type":"model_call","steered":true}))?;
        }
        if native {
            s.meter.observe(self.http.timing.take());
        }
        Ok(())
    }

    // A changed graph may exit between SendAttempt and FinishTurn. Preserve
    // the receipt even then. Taking it before settlement prevents a second
    // accounting attempt on an I/O error.
    fn account_pending(&mut self) -> Result<()> {
        if !self.http.continued.borrow().is_empty() {
            self.drain_continuations()?;
        }
        if self.reservation.is_some() {
            // Perform takes the reservation before dispatch. If we still own
            // it, no tool ran. Settle the original interrupted placeholders
            // before the console parks the goal, or passive recovery would
            // charge the session but miss the now-inactive goal.
            if self.grant.has_goal() && matches!(self.binding, Binding::Borrowed(_)) {
                let s = self.binding.session().context("Session not open")?;
                let turn = self.turn.take().context("Missing reserved turn")?;
                let usage = self.usage.take().context("Missing reserved receipt")?;
                self.reservation = None;
                s.check_pending_owner()?;
                s.finish_turn(self.http.route, turn.items, &usage, false)?;
            } else if self.control.interactive
                && self.control.acp.is_none()
                && let Binding::Borrowed(s) = &mut self.binding
            {
                s.check_pending_owner()?;
                s.defer_unperformed()?;
            }
            // Non-goal reservations retain the existing recovery path.
            return Ok(());
        }
        if let Some(usage) = self.usage.take() {
            let s = self.binding.session().context("Session not open")?;
            s.account(self.http.route, &usage, None)?;
            s.save_meta("running")?;
        }
        Ok(())
    }

    fn apply(&mut self, action: Action<'_>) -> Result<Observation> {
        if let Action::Open(prompt) = action {
            self.open(prompt, false)?;
            return Ok(Observation::Ready);
        }
        if matches!(action, Action::OpenManual) {
            self.open("", true)?;
            return Ok(Observation::Ready);
        }
        let native = matches!(self.binding, Binding::Borrowed(_) | Binding::Manual(_));
        let s = self.binding.session().context("Session not open")?;
        let route = self.http.route;
        let policy = self.control.context_policy;
        let pinned = policy.pinned(self.recall);
        if let Action::Send { grant } | Action::Reserve { grant } | Action::Perform { grant } =
            &action
        {
            ensure!(*grant == self.grant, "Unexpected Sigil tool grant");
            if native {
                ensure!(
                    *grant == Self::permissions(self.control, route, s)?,
                    "Sigil session grant changed"
                );
            }
        }
        match (self.phase, action) {
            (Phase::Idle, Action::Begin) => {
                ensure!(
                    self.finalization.is_none(),
                    "Previous projection not finalized"
                );
                self.control.check()?;
                self.resent = false;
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
            (Phase::Checked, Action::DrainSteering { first }) => {
                if !first
                    && super::deliver_queue(self.control, s, self.http.store, self.settings, route)?
                {
                    self.progress.queued(Instant::now());
                }
                self.phase = Phase::SteeringDrained;
            }
            (Phase::SteeringDrained, Action::AutomaticGate) if self.latched || pinned => {
                self.phase = Phase::Admitted;
                return Ok(Observation::Skip);
            }
            (Phase::Overflow, Action::OverflowGate) if pinned => {
                return Ok(Observation::Pinned);
            }
            (Phase::Overflow, Action::OverflowGate) if self.latched => {
                return Ok(Observation::Skip);
            }
            (Phase::SteeringDrained, Action::AutomaticGate)
            | (Phase::Overflow, Action::OverflowGate) => {
                self.batch = crate::compaction::graph::Batch::new(self.phase == Phase::Overflow);
                self.phase = Phase::Compacting;
            }
            (Phase::Compacting, Action::Summary(op)) => {
                if native && matches!(op, SummaryOp::Failure) {
                    crate::terminal::compacting(false);
                }
                let result =
                    match self
                        .batch
                        .perform(op, s, &mut self.http, self.control, &self.tools)
                    {
                        Ok(observation) => observation,
                        Err(error) if matches!(op, SummaryOp::Failure) => {
                            self.fault = Some(error);
                            self.phase = Phase::Closed;
                            return Ok(Observation::Blocked);
                        }
                        Err(error) => return Err(error),
                    };
                if native && matches!((op, &result), (SummaryOp::Plan, Observation::Ready)) {
                    ui_eprintln!("Compacting context…");
                    crate::terminal::compacting(true);
                }
                match (op, &result) {
                    (SummaryOp::Commit, Observation::Ready) if self.batch.forced() => {
                        self.phase = Phase::Replaced
                    }
                    (SummaryOp::Measure | SummaryOp::Plan, Observation::Blocked)
                    | (SummaryOp::Commit | SummaryOp::Failure, Observation::Ready) => {
                        self.phase = Phase::Measured
                    }
                    _ => {}
                }
                return Ok(result);
            }
            (Phase::Replaced, Action::Recover) => {
                self.latched = true;
                self.rejection = None;
                self.checkpoint = None;
                self.phase = Phase::Idle;
            }
            (Phase::Admitted, Action::BeforeRequest) => {
                if let Some(count) = self.progress.due(Instant::now()) {
                    s.progress_reminder(route, count)?;
                }
                if native {
                    self.control.summaries.borrow_mut().clear();
                    crate::terminal::status(s, route, self.http.store);
                }
                self.phase = Phase::Polled;
            }
            (Phase::Polled, Action::Prepare) => {
                if !self.resent {
                    s.log(json!({"type":"model_call","turn":s.meter.meta()["turn"].as_u64().unwrap_or(0)+1,"model":route.model}))?;
                }

                self.view = (policy != super::context::Policy::Full)
                    .then(|| super::context::View::new(s, route, policy, self.recall));
                self.checkpoint = Some(if self.view.is_some() {
                    Value::Null
                } else {
                    crate::compaction::checkpoint(s, route, &self.tools)
                });
                self.phase = Phase::Prepared;
            }
            (Phase::Prepared, Action::ProjectionGuard) => {
                if pinned
                    && let Some(limit) =
                        crate::compaction::Policy::checked_projection_limit(s, route)?
                    && !self
                        .view
                        .as_ref()
                        .context("Missing pinned view")?
                        .fits(&self.tools, limit)
                {
                    self.phase = Phase::Closed;
                    return Ok(Observation::Pinned);
                }
                self.phase = Phase::Guarded;
            }
            (Phase::Guarded, Action::Send { .. }) => {
                self.control.check()?;
                ensure!(self.usage.is_none(), "Unsettled response");
                let (items, instructions, ends) = match &self.view {
                    Some(view) => (&view.items, &view.instructions, &[][..]),
                    None => (&s.items, &s.instructions, s.anthropic_ends.as_slice()),
                };
                #[cfg(test)]
                foreground::before_request(s, &self.http, items, instructions, &self.tools);
                let result = super::request(
                    &self.http,
                    items,
                    instructions,
                    &self.tools,
                    &s.record.cwd,
                    ends,
                );
                // Native continuations are accounted before the final request timing.
                if !native {
                    s.meter.observe(self.http.timing.take());
                }
                let reply = match result {
                    Ok(reply) => reply,
                    Err(e) if e.is::<crate::transport::Reported>() => {
                        self.phase = Phase::Closed;
                        if native {
                            self.drain_continuations()?;
                        }
                        let s = self.binding.session().context("Session not open")?;
                        return super::failed_request(s, route, self.control, e);
                    }
                    Err(e) if e.is::<crate::transport::InvalidReasoning>() => {
                        self.rejection = Some(e);
                        self.phase = Phase::Reasoning;
                        return Ok(Observation::BadReasoning);
                    }
                    Err(e) => {
                        let status = crate::transport::failure_status(&e).unwrap_or(200);
                        self.phase = if e.is::<crate::transport::Overflow>() {
                            Phase::Rejected
                        } else if e.is::<crate::transport::InvalidImage>() {
                            Phase::Image(status)
                        } else if e.is::<crate::transport::InvalidInput>() {
                            Phase::Input(status)
                        } else {
                            if native {
                                self.drain_continuations()?;
                                if let Some(refusal) = e.downcast_ref::<Refusal>() {
                                    let s = self.binding.session().context("Session not open")?;
                                    s.finish_turn(route, vec![], &refusal.0, false)?;
                                }
                            }
                            return Err(e);
                        };
                        self.rejection = Some(e);
                        return Ok(Observation::Ready);
                    }
                };
                self.usage = Some(reply.usage().clone());
                self.received = Some(reply);
                self.phase = Phase::Received;
            }
            (Phase::Reasoning, Action::RepairReasoning) => {
                if self.resent || !s.discard_rejected_reasoning(&route.provider)? {
                    self.phase = Phase::Unresolved;
                    return Ok(Observation::Blocked);
                }
                self.control.discard_stream();
                self.rejection = None;
                self.resent = true;
                // Rebuild the view in the same turn without polling again.
                self.phase = Phase::Polled;
            }
            (Phase::Unresolved, Action::Decode) => {
                return Err(self
                    .rejection
                    .take()
                    .context("Missing reasoning rejection")?);
            }
            (Phase::Image(status), Action::Decode) => {
                self.phase = Phase::RepairImage(status);
                return Ok(Observation::BadImage);
            }
            (Phase::Input(status), Action::Decode) => {
                self.phase = Phase::RestoreInput(status);
                return Ok(Observation::BadInput);
            }
            (Phase::RepairImage(status), Action::RepairImage)
            | (Phase::RestoreInput(status), Action::RestoreAccepted) => {
                let image = matches!(self.phase, Phase::RepairImage(_));
                let restored = (!image || status == 400) && s.restore(route, status)?;
                if !restored && !(image && s.remove_images(route, status)?) {
                    self.phase = Phase::Closed;
                    return Ok(Observation::Blocked);
                }
                self.control.discard_stream();
                self.rejection = None;
                self.phase = Phase::Idle;
            }
            (Phase::Rejected, Action::Decode) => {
                if native {
                    self.control.discard_stream();
                }
                self.phase = Phase::Overflow;
                return Ok(Observation::Overflow);
            }
            (Phase::Received, Action::DrainContinuations) => {
                self.drain_continuations()?;
                self.phase = Phase::Drained;
            }
            (
                Phase::Unresolved | Phase::Rejected | Phase::Image(_) | Phase::Input(_),
                Action::DrainContinuations,
            ) => {
                self.drain_continuations()?;
            }
            (Phase::Drained, Action::Decode) => {
                let reply = self.received.take().context("No new response")?;
                let (category, discarded) = reply.refusal_metadata();
                let mut turn = match reply.decode(&s.items, &mut s.anthropic_ends) {
                    Ok(t)
                        if t.calls.is_empty()
                            || (!self.tools.is_empty()
                                && (self.grant != ToolGrant::Goal
                                    || t.calls.iter().all(|c| {
                                        matches!(c.name.as_str(), "get_goal" | "update_goal")
                                    }))) =>
                    {
                        if t.calls.iter().any(|c| !self.seen.insert(c.id.clone())) {
                            let message = "Duplicate tool call ID";
                            self.invalid = Some(message);
                            self.rejection = Some(anyhow::anyhow!(message));
                            self.phase = Phase::Unusable;
                            return Ok(Observation::Unusable);
                        }
                        t
                    }
                    Err(e) if e.is::<Refusal>() => {
                        if native {
                            self.control.reset_stream();
                            if let Some(trace) = s.trace()
                                && let Err(error) = trace.refusal(category.as_deref(), discarded)
                            {
                                ui_eprintln!("Could not record refusal: {error}");
                            }
                        }
                        self.rejection = Some(e);
                        s.log(json!({"type":"refusal","category":category,"discarded_blocks":discarded}))?;
                        self.phase = Phase::Refusal;
                        return Ok(Observation::Refusal);
                    }
                    Err(e) => {
                        if e.to_string() == "Missing message content" {
                            self.invalid = Some("Missing message content");
                        }
                        self.rejection = Some(e);
                        self.phase = Phase::Unusable;
                        return Ok(Observation::Unusable);
                    }
                    // An unsolicited tool call must never reach the shell.
                    Ok(_) => {
                        self.rejection = Some(anyhow::anyhow!("Unexpected tool call"));
                        self.phase = Phase::Unusable;
                        return Ok(Observation::Unusable);
                    }
                };
                if native {
                    if s.record.config["keep_reasoning_items"] == false {
                        super::omit_reasoning(&mut turn.items, &route.provider);
                    }
                    s.record_summaries(self.control)?;
                }
                self.recall = false;
                let complete = turn.cutoff.is_none() && !turn.calls.iter().any(|c| c.incomplete);
                let restoring = complete
                    && turn.calls.is_empty()
                    && !self.recalled
                    && self.view.as_ref().is_some_and(|v| v.recall(&turn.text));
                self.note = self
                    .view
                    .as_ref()
                    .filter(|_| complete && !restoring)
                    .and_then(|v| v.extract(&mut turn.text));
                let observed = if restoring {
                    Observation::Recall
                } else if !turn.calls.is_empty() {
                    Observation::Tools
                } else if turn.cutoff.is_some() {
                    Observation::Cutoff
                } else if crate::progress::visible(&turn.text) {
                    Observation::Final
                } else {
                    Observation::Empty
                };
                self.latched = false;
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
                if self.view.is_none() {
                    checkpoint["tokens"] = json!(crate::usage::context_input(&turn.usage));
                }
                s.extra["compaction_usage"] = checkpoint;
                self.phase = Phase::Accepted;
            }
            (Phase::Accepted, Action::Restore) => {
                let turn = self.turn.as_ref().context("Missing recall turn")?;
                ensure!(
                    !self.recalled
                        && turn.calls.is_empty()
                        && turn.cutoff.is_none()
                        && self.view.as_ref().is_some_and(|v| v.recall(&turn.text)),
                    "Unexpected recall"
                );
                self.phase = Phase::Restoring;
            }
            (Phase::Restoring, Action::Finish) => {
                let turn = self.turn.take().context("Missing recall turn")?;
                s.log(json!({"type":"context_recall"}))?;
                let usage = self.usage.take().context("Missing recall receipt")?;
                s.finish_turn(route, turn.items, &usage, false)?;
                self.control.reset_stream();
                self.recalled = true;
                self.recall = true;
                self.phase = Phase::Idle;
            }
            (Phase::Idle | Phase::Closed, Action::FinishView) => {
                if let Some((end, done, usage)) = self.finalization.take() {
                    let view = self.view.take().context("Missing projection")?;
                    view.finish(s, end, self.note.take(), done, &usage)?;
                }
                self.control.check()?;
            }
            (Phase::Closed, Action::DeliverNext) if self.answer.is_some() => {
                if self.grant.has_goal() {
                    if !super::continue_goal(s, route, self.control)? {
                        return Ok(Observation::Skip);
                    }
                } else if self.control.queue().is_some()
                    || !super::deliver_queue(
                        self.control,
                        s,
                        self.http.store,
                        self.settings,
                        route,
                    )?
                {
                    return Ok(Observation::Skip);
                }
                // The visible final answer already reset the progress interval.
                self.answer = None;
                self.phase = Phase::Idle;
                return Ok(Observation::Delivered);
            }
            (Phase::Accepted, Action::Reserve { .. }) if !self.tools.is_empty() => {
                let turn = self.turn.as_mut().context("No tool turn")?;
                ensure!(!turn.calls.is_empty(), "Missing tool calls");
                let visible = crate::progress::visible(&turn.text);
                if visible {
                    s.log(json!({"type":"assistant","text":turn.text}))?;
                    if native {
                        self.control.complete(&turn.text);
                    }
                } else if native {
                    self.control.reset_stream();
                }
                self.progress.observe(visible, Instant::now());
                self.reservation = Some(super::reserve(s, route, turn)?);
                self.phase = Phase::Reserved;
            }
            (Phase::Reserved, Action::Perform { grant }) => {
                let dispatch = match grant {
                    ToolGrant::Fixture if !native => crate::shell::fixture,
                    ToolGrant::Workspace | ToolGrant::WorkspaceGoal if native => crate::shell::call,
                    ToolGrant::Goal if native => {
                        |_: &str, _: &str, _: Option<&Path>, _: &Control, _: Option<&Path>| {
                            crate::shell::Outcome::skipped("No workspace grant".into())
                        }
                    }
                    _ => bail!("No dispatcher for this Sigil tool grant"),
                };
                let token = self.reservation.take().context("No durable reservation")?;
                let turn = self.turn.as_mut().context("No tool turn")?;
                if let Err(error) = super::perform(token, s, route, self.control, turn, dispatch) {
                    // Reservation persisted usage and its billing ID before the
                    // first launch. Recovery, not error cleanup, settles this tail.
                    self.usage = None;
                    return Err(error);
                }
                self.phase = Phase::Performed;
            }
            (Phase::Accepted | Phase::Performed, Action::Finish) => {
                let mut turn = self.turn.take().context("Missing turn")?;
                let visible = crate::progress::visible(&turn.text);
                ensure!(
                    turn.calls.is_empty() == (self.phase == Phase::Accepted),
                    "Tool batch not completed"
                );
                let complete = turn.calls.is_empty() && turn.cutoff.is_none();
                let done = complete && visible;
                if visible && turn.calls.is_empty() {
                    s.log(json!({"type":"assistant","text":turn.text}))?;
                    if native {
                        self.control.complete(&turn.text);
                    }
                } else if native && turn.calls.is_empty() {
                    self.control.reset_stream();
                }
                if complete && !visible {
                    turn.items.retain(|item| item["role"] == "user");
                } else if turn.calls.is_empty() {
                    // Tool replies were observed before reservation. Empty retries don't count.
                    self.progress.observe(visible, Instant::now());
                }
                turn.record_cutoff(route)?;
                let usage = self.usage.take().context("Missing receipt")?;
                let end = s.items.len() + if done { turn.items.len() } else { 0 };
                let finalize = self.view.is_some()
                    && turn.cutoff.is_none()
                    && !turn.calls.iter().any(|c| c.incomplete)
                    && (!complete || visible);
                s.finish_turn(route, turn.items, &usage, done)?;
                self.finalization = finalize.then_some((end, done, usage));
                if self.grant.has_goal()
                    && !done
                    && !s.goal.as_ref().is_some_and(crate::goal::Goal::active)
                {
                    self.phase = Phase::Closed;
                    self.answer = Some(turn.text.clone());
                    return Ok(Observation::GoalStopped(turn.text));
                }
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
    fn tool_grant(&self) -> ToolGrant {
        self.grant
    }
    fn perform(&mut self, action: Action<'_>) -> Result<Observation, &'static str> {
        self.apply(action).map_err(|error| {
            self.fault = Some(error);
            "LoopbackFailure"
        })
    }
}

/// Run only the summary child for an explicit terminal command.
pub(crate) fn compact_session(
    program: &Program,
    http: Transport<'_>,
    session: &mut Session,
    control: &Control,
) -> Result<bool> {
    let route = http.route;
    let mut local = Local::new(
        Binding::Manual(session),
        &Value::Null,
        control,
        http,
        ToolGrant::Denied,
    );
    let report = text::compact(program, &mut local);
    if local.phase == Phase::Compacting {
        crate::terminal::compacting(false);
    }
    let s = local.binding.session().context("Session not open")?;
    local.batch.close(s, route)?;
    let status = ManualStatus::resolve(report.succeeded() && local.fault.is_none(), local.phase);
    s.log(json!({"type":"sigil_graph","entry":"CompactContext", "revision":crate::program::FULL_REVISION,
        "exit":report.exit(), "status":status}))?;
    if let Some(error) = local.fault {
        return Err(error);
    }
    ensure!(
        status != ManualStatus::Error,
        "Manual compaction graph failed: {}",
        report.exit()
    );
    Ok(status == ManualStatus::Compacted)
}

#[derive(PartialEq, Eq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
enum ManualStatus {
    Compacted,
    Unchanged,
    Error,
}

impl ManualStatus {
    fn resolve(succeeded: bool, phase: Phase) -> Self {
        match phase {
            Phase::Replaced if succeeded => Self::Compacted,
            Phase::Measured if succeeded => Self::Unchanged,
            _ => Self::Error,
        }
    }
}

/// Run the validated Coder graph on the caller's Responses session.
///
/// The caller begins control, submits the prompt, and records the final status.
///
/// # Errors
/// Returns native provider, session, cancellation, and limit errors, or a graph failure.
#[expect(
    clippy::too_many_arguments,
    reason = "Native turn arguments plus the validated graph"
)]
pub(crate) fn run_session(
    program: &Program,
    store: &Store,
    settings: &Value,
    route: &Route,
    oauth: &OpenAi,
    session: &mut Session,
    limit: u32,
    control: &Control,
) -> Result<String> {
    ensure!(!route.model.is_empty(), "Set --model");
    ensure!(
        control.session_program.is_some(),
        "Missing Sigil session controller"
    );
    let grant = crate::program::check_session(control, route, session)?;
    // Match the bounded Coder graph's turn range in program.rs.
    ensure!(
        (1..=text::MAX_TURNS).contains(&limit),
        "Expected 1 to {} Coder turns",
        text::MAX_TURNS
    );
    let http = Transport::new(store, route, oauth, Some(control))?;
    let tap = control.scope.as_ref().filter(|tap| {
        tap.permits(
            &session.record.id,
            store,
            control
                .session_program
                .as_ref()
                .is_some_and(|p| p.terminal_bound()),
            grant,
        )
    });
    let grant = Local::permissions(control, route, session)?;
    let mut local = Local::new(Binding::Borrowed(session), settings, control, http, grant);
    // OpenSession binds the existing transcript. No prompt data enters the graph.
    let report = match tap {
        Some(tap) => tap.observe(program, limit, &mut local),
        #[cfg(test)]
        None if foreground::armed() => foreground::execute(program, limit, &mut local),
        None => text::execute(program, "Coder", String::new(), limit, &mut local),
    };
    if local.phase == Phase::Compacting {
        crate::terminal::compacting(false);
    }
    let pending = local.usage.is_some();
    local.account_pending()?;
    let s = local.binding.session().context("Session not open")?;
    local.batch.close(s, route)?;
    if let Some(tap) = tap {
        tap.totals(&s.meter);
    }
    // Persist only the controller identity and outcome, never graph inputs.
    s.log(
        json!({"type":"sigil_graph","revision":crate::program::FULL_REVISION,"exit":report.exit()}),
    )?;
    if let Some(error) = local.fault {
        return Err(error);
    }
    ensure!(!pending, "Graph exited with an unsettled reply");
    match report.exit() {
        "success" if report.succeeded() && local.phase == Phase::Closed => {
            local.answer.context("Missing final answer")
        }
        "TurnLimit" if local.phase == Phase::Idle => Err(super::Limit::Turns(limit).into()),
        "EmptyReply" => {
            bail!("The model returned 3 consecutive responses with no final answer or tool calls.")
        }
        "ContextFull" => Err(local
            .rejection
            .context("Missing overflow rejection")?
            .context(super::context_full(s))),
        "Refused" | "InvalidReply" | "InvalidImage" | "InvalidInput" => {
            Err(local.rejection.context("Missing provider rejection")?)
        }
        _ => bail!("Coder graph failed: {}", report.exit()),
    }
}

pub(crate) fn run(
    program: &Program,
    path: &Path,
    port: NonZeroU16,
    limit: u32,
    fixture: Fixture,
    policy: serde_json::Map<String, Value>,
    prompt: &str,
) -> Result<ExitCode> {
    let manual = fixture == Fixture::Manual;
    let steering = matches!(fixture, Fixture::Steering | Fixture::SteeredTools);
    let fixed_tools = matches!(fixture, Fixture::Tools | Fixture::SteeredTools);
    ensure!(
        if manual {
            prompt.is_empty()
        } else {
            !prompt.trim().is_empty()
        },
        "Invalid loopback prompt"
    );
    let isolated = tempfile::tempdir()?;
    let store = Store(isolated.path().to_owned());
    let mut settings = json!({
        "provider":RESPONSES, "api_base":format!("http://127.0.0.1:{port}"),
        "auth":"none", "model":"local", "stream":false, "project_instructions":false,
        "mid_turn_steering":false, "max_turns":limit, "request_max_retries":0,
        "stream_max_retries":0, "unbounded_connection_retries":false
    });
    for (key, value) in policy {
        ensure!(
            matches!(
                key.as_str(),
                "compaction"
                    | "context_policy"
                    | "context_window"
                    | "max_output_tokens"
                    | "max_cost_usd"
                    | "pricing_per_token"
            ) || (key == "progress_updates" && fixture == Fixture::Tools && value.is_boolean()),
            "Unsupported loopback policy setting"
        );
        settings[key] = value;
    }
    if steering {
        settings["mid_turn_steering"] = json!(true);
        // Match plain mode if a lost socket falls back to HTTP.
        settings["stream"] = json!(true);
    }
    if fixture == Fixture::SteeredTools {
        // Steering fixtures do not accept policy files. Match the interactive agent.
        settings["progress_updates"] = json!(true);
    }
    let grant = if fixed_tools {
        ensure!(
            program
                .agents()
                .get("Coder")
                .is_some_and(|a| a.needs.get("workspace.shell") == Some(&true)),
            "Missing optional shell declaration"
        );
        settings["status_line"] = json!(false);
        ToolGrant::Fixture
    } else {
        ToolGrant::Denied
    };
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
    if steering {
        control.fixture_notes();
    }
    let client = reqwest::blocking::Client::builder()
        .no_proxy()
        .redirect(reqwest::redirect::Policy::none())
        .build()?;
    let oauth = OpenAi::new(&client);
    let http = Transport::new(&store, &route, &oauth, Some(&control))?;
    let binding = Binding::Fixture {
        path,
        prompt,
        settings: &settings,
    };
    let mut local = Local::new(binding, &Value::Null, &control, http, grant);
    let report = if manual {
        text::compact(program, &mut local)
    } else {
        text::execute(program, "Coder", prompt.to_owned(), limit, &mut local)
    };
    let pending = local.usage.is_some();
    local.account_pending()?;
    let Some(session) = local.binding.session() else {
        // Match run-session's busy exit. The contender owns no session and
        // must not write a task diagnostic or publish a graph result.
        if let Some(error) = &local.fault
            && matches!(
                error.downcast_ref::<fs::TryLockError>(),
                Some(fs::TryLockError::WouldBlock)
            )
        {
            crate::report_startup_error(true, error);
            return Ok(ExitCode::from(2));
        }
        bail!("Loopback entry rejected before session startup");
    };
    if let Err(error) = local.batch.close(session, &route) {
        local.fault = Some(error);
    }
    if manual {
        let status =
            ManualStatus::resolve(report.succeeded() && local.fault.is_none(), local.phase);
        let ok = status != ManualStatus::Error;
        let output =
            json!({"type":"result","status":status,"usage":session.meter.meta(),"graph":report});
        ui_println!("{output}");
        return Ok(if ok {
            ExitCode::SUCCESS
        } else {
            ExitCode::FAILURE
        });
    }
    let (status, summary) = match report.exit() {
        _ if local.fault.is_some()
            && control.cancelled.load(std::sync::atomic::Ordering::Relaxed) =>
        {
            ("interrupted", "Interrupted".into())
        }
        _ if local.fault.is_some() => {
            let error = local.fault.as_ref().context("Missing host fault")?;
            let summary = match error.downcast_ref::<super::Limit>() {
                Some(super::Limit::Cost(cap)) => format!("max_cost_usd={cap} reached"),
                _ if error.is::<crate::transport::InvalidReasoning>() => error.to_string(),
                _ => "Loopback text task failed".into(),
            };
            (super::stop_status(error), summary)
        }
        "InvalidImage" if local.phase == Phase::Closed && !pending => {
            ("error", "The provider rejected image data".into())
        }
        "InvalidReply" if !pending => (
            "error",
            local.invalid.unwrap_or("Loopback text task failed").into(),
        ),
        "PinnedOverflow" if !pending && local.phase == Phase::Closed => (
            "context_full",
            "No safe projection fits the configured input limit".into(),
        ),
        "PinnedOverflow" if !pending && local.phase == Phase::Overflow => {
            ("context_full", crate::transport::Overflow.to_string())
        }
        "ContextFull" if !pending => ("context_full", super::context_full(session)),
        "success"
            if report.succeeded()
                && !pending
                && local.answer.is_some()
                && local.finalization.is_none() =>
        {
            (
                "replied",
                local.answer.take().context("Missing final answer")?,
            )
        }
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
    if steering {
        // The fixture has no editor. Return its remaining fixed notes to
        // the caller, not to the transcript or the next provider request.
        output["pending_notes"] = json!(
            control
                .steering()
                .into_iter()
                .map(|line| line.text)
                .collect::<Vec<_>>()
        );
    }
    ui_println!("{output}");
    Ok(if status == "interrupted" {
        ExitCode::from(130)
    } else if matches!(status, "error" | "stopped_usage_limit") {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    })
}

#[test]
fn progress_clock() {
    let start = Instant::now();
    let at = |seconds| start + std::time::Duration::from_secs(seconds);
    let mut progress = Progress(Some(Reminder::new(start)));
    let mut row = Vec::new();
    let mut poll = |progress: &mut Progress, seconds| {
        row.push(progress.due(at(seconds)).unwrap_or(0));
    };
    poll(&mut progress, 60);
    progress.observe(false, at(60));
    poll(&mut progress, 60);
    progress.observe(false, at(61));
    poll(&mut progress, 119);
    poll(&mut progress, 120);
    progress.observe(false, at(121));
    progress.queued(at(122));
    poll(&mut progress, 122);
    progress.observe(false, at(123));
    // The pre-delivery interval expired at 180; the new interval has not.
    poll(&mut progress, 180);
    poll(&mut progress, 182);
    assert_eq!(row, [0, 1, 0, 2, 0, 0, 1]);
    crate::receipts::observe("sigilClock.json", &[row]);
}
