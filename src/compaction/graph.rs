//! Host-owned state for one graph-selected Full summary batch.
//!
//! The interpreter checks handle and phase identity. Only these operations
//! touch provider data or the session. No operation advances the graph.

// Rust guideline compliant 2026-08-12

use super::{Candidate, Measurement, Plan, Request, SYSTEM, admit, failed, label, plan};
use crate::{
    agent::{SummaryAttempt, SummaryReply},
    control::Control,
    session::Session,
    transport::Transport,
};
use anyhow::{Context, Result, ensure};
use sigil_runtime::text::{Observation, SummaryOp};

#[derive(Default)]
pub(crate) struct Batch {
    force: Option<&'static str>,
    measurement: Option<Measurement>,
    plan: Option<Plan>,
    hashes: Vec<String>,
    request: Option<Request>,
    attempt: Option<SummaryAttempt>,
    reply: Option<SummaryReply>,
    parts: Vec<String>,
    candidate: Option<Candidate>,
    failure: Option<anyhow::Error>,
}

impl Batch {
    pub(crate) fn new(forced: bool) -> Self {
        Self {
            force: forced.then_some("overflow"),
            ..Self::default()
        }
    }

    pub(crate) fn manual() -> Self {
        Self {
            force: Some("manual"),
            ..Self::default()
        }
    }

    pub(crate) fn forced(&self) -> bool {
        self.force.is_some()
    }

    /// A graph may terminate or exhaust fuel between submission and settlement.
    /// Never drop a completed response or retry an ambiguous submission.
    pub(crate) fn close(&mut self, s: &mut Session, r: &crate::config::Route) -> Result<()> {
        if let Some(attempt) = self.attempt.take() {
            attempt.settle(s, r)?;
        }
        Ok(())
    }

    pub(crate) fn perform(
        &mut self,
        op: SummaryOp,
        s: &mut Session,
        http: &mut Transport<'_>,
        control: &Control,
        tools: &[serde_json::Value],
    ) -> Result<Observation> {
        let r = http.route;
        if matches!(op, SummaryOp::Failure) {
            let error = self.failure.take().context("Missing summary failure")?;
            failed(s, r, control, self.force, error)?;
            return Ok(Observation::Ready);
        }
        if matches!(op, SummaryOp::Settle) && self.failure.is_some() {
            // Submission intent could not be persisted. Nothing was sent.
            return Ok(Observation::Blocked);
        }
        ensure!(self.failure.is_none(), "Unresolved summary failure");
        let reported = matches!(op, SummaryOp::Settle)
            && self.attempt.as_ref().is_some_and(SummaryAttempt::reported);
        match self.apply(op, s, http, control, tools) {
            Ok(true) => Ok(Observation::Ready),
            Ok(false) => Ok(Observation::Blocked),
            Err(error) if matches!(op, SummaryOp::Measure | SummaryOp::Plan) => Err(error),
            Err(error) => {
                self.failure = Some(error);
                Ok(if reported {
                    Observation::ReportedFailure
                } else {
                    Observation::Blocked
                })
            }
        }
    }

    fn apply(
        &mut self,
        op: SummaryOp,
        s: &mut Session,
        http: &mut Transport<'_>,
        control: &Control,
        tools: &[serde_json::Value],
    ) -> Result<bool> {
        let r = http.route;
        let manual = self.force == Some("manual");
        if matches!(op, SummaryOp::Measure) {
            let measured = Measurement::new(s, r, tools)?;
            let policy = control.context_policy;
            let required = if self.forced() {
                true
            } else if measured.fits() {
                false
            } else if policy != crate::agent::context::Policy::Full
                && let Some(limit) = measured.policy.limit
            {
                !crate::agent::context::View::new(s, r, policy, false).fits(tools, limit)
            } else {
                true
            };
            self.measurement = Some(measured);
            return Ok(required);
        }
        let measured = self.measurement.as_ref().context("Missing measurement")?;
        let policy = &measured.policy;
        let reason = measured.reason(self.force);
        let ceiling = policy.price_ceiling.filter(|_| !manual);
        if matches!(op, SummaryOp::Plan) {
            self.plan = plan(&r.provider, &s.items, policy.keep, ceiling);
            if self.plan.is_none() {
                return Ok(false);
            }
            measured.start(s, reason)?;
            return Ok(true);
        }
        let work = self.plan.as_ref().context("Missing plan")?;
        let i = self.parts.len();
        let part = || work.tasks.get(i).context("Missing summary part");
        match op {
            SummaryOp::Preflight => {
                s.save_meta("running")?;
                self.hashes = work.preflight(s, manual)?;
            }
            SummaryOp::Next => return Ok(i < work.tasks.len()),
            SummaryOp::Admit => {
                self.request = Some(admit(
                    http,
                    s,
                    control,
                    &part()?.0,
                    ceiling.or(policy.window),
                )?);
            }
            SummaryOp::Send => {
                let req = self.request.as_ref().context("Missing admission")?;
                let hash = self.hashes.get(i).context("Missing preflight")?;
                let attempt = SummaryAttempt::send(http, s, &req.input, SYSTEM, req.cap, hash)?;
                let sent = attempt.sent();
                self.attempt = Some(attempt);
                return Ok(sent);
            }
            SummaryOp::Settle => {
                let attempt = self.attempt.take().context("Missing summary attempt")?;
                self.reply = Some(attempt.settle(s, r)?);
            }
            SummaryOp::Append => {
                let req = self.request.take().context("Missing summary input")?;
                let reply = self.reply.take().context("Missing summary receipt")?;
                self.parts.push(label(reply.decode(&req.input)?, part()?.1));
            }
            SummaryOp::Validate => {
                control.check()?;
                ensure!(i == work.tasks.len(), "Incomplete summary");
                self.candidate = Some(measured.validate(s, r, tools, &self.parts, work.cut)?);
            }
            SummaryOp::Commit => {
                let candidate = self.candidate.take().context("Missing candidate")?;
                let event = measured.commit(s, candidate, reason)?;
                if control.session_program.is_some() {
                    crate::terminal::compacting(false);
                    crate::terminal::context_edit(s, &event);
                }
                s.log(event)?;
            }
            _ => anyhow::bail!("Invalid compaction phase"),
        }
        Ok(true)
    }
}
