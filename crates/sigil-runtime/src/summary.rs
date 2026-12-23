//! One ordered summary batch per trigger. Scripted and loopback adapters
//! share the same phase checks and opaque handles. The graph chooses all
//! successors, including whether to invoke the failure handler.

// Rust guideline compliant 2026-08-12

use super::{Action, Fields, Host, Observation, Step, Value, text::SummaryOp};
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
enum Part {
    Ok,
    Pending,
    Denied,
    Lost,
    Invalid,
}

/// The script cannot provide host handles, an archive or a success verdict.
#[derive(Default, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Probe {
    over_limit: bool,
    pub(super) projection_fits: bool,
    parts: Vec<Part>,
    smaller: bool,
    transcript_matches: bool,
}

#[derive(Default, Debug, Serialize)]
pub(super) struct Counts {
    sent: usize,
    reported: usize,
    archives: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, Default)]
enum Phase {
    #[default]
    Fresh,
    Trigger,
    Measured,
    Planned,
    Ready,
    Selected,
    Admitted,
    Sent,
    Reported,
    Complete,
    Validated,
    Failed,
    Finished,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Handle {
    Trigger,
    Measurement,
    Batch,
    Part(usize),
    Request(usize),
    Attempt(usize),
    Reply(usize),
    Candidate,
    Report(bool),
}

#[derive(Default)]
pub(super) struct Batch {
    phase: Phase,
    turn: u64,
    generation: u64,
    session: usize,
    index: usize,
    pub counts: Counts,
}

pub(super) fn supports(kind: &str) -> bool {
    matches!(
        kind,
        "AutomaticGate"
            | "OverflowGate"
            | "MeasureContext"
            | "PlanSummary"
            | "PreflightBatch"
            | "NextChunk"
            | "AdmitSummary"
            | "SummarizePart"
            | "SettleSummary"
            | "AppendSummary"
            | "ValidateReplacement"
            | "ArchiveAndReplace"
            | "HandleSummaryFailure"
            | "RecoveryResult"
    )
}

impl Probe {
    fn observe(&self, op: SummaryOp, index: usize) -> Step<Observation> {
        let part = || self.parts.get(index).copied().ok_or("SG103");
        let ready = match op {
            SummaryOp::Measure => self.over_limit && !self.projection_fits,
            SummaryOp::Plan => !self.parts.is_empty(),
            SummaryOp::Preflight => !self.parts.contains(&Part::Pending),
            SummaryOp::Next => index < self.parts.len(),
            SummaryOp::Admit => part()? != Part::Denied,
            SummaryOp::Send | SummaryOp::Failure => true,
            SummaryOp::Settle => part()? != Part::Lost,
            SummaryOp::Append => part()? == Part::Ok,
            SummaryOp::Validate => self.smaller,
            SummaryOp::Commit => self.transcript_matches,
        };
        Ok(if ready {
            Observation::Ready
        } else {
            Observation::Blocked
        })
    }
}

impl Host<'_> {
    fn gate(&mut self, forced: bool, session: usize) -> Step<(&'static str, Fields<'static>)> {
        let batch = &mut self.batch;
        if !matches!(batch.phase, Phase::Finished | Phase::Fresh)
            || (batch.turn == self.turns && !forced)
        {
            return Err("SG103");
        }
        if let Some(host) = self.adapter.as_deref_mut() {
            match host.perform(if forced {
                Action::OverflowGate
            } else {
                Action::AutomaticGate
            })? {
                Observation::Pinned if forced => return Ok(("pinned", Fields::new())),
                Observation::Skip => {
                    return Ok((if forced { "repeat" } else { "skip" }, Fields::new()));
                }
                Observation::Ready => {}
                _ => return Err("UnexpectedObservation"),
            }
        } else if forced {
            return Err("SG302");
        } else if batch.phase == Phase::Finished
            && self.script.summary.as_ref().is_some_and(|s| s.over_limit)
        {
            return Err("ScriptExhausted");
        }
        batch.generation += 1;
        batch.turn = self.turns;
        batch.session = session;
        batch.phase = Phase::Trigger;
        batch.index = 0;
        Ok((
            if forced { "recover" } else { "probe" },
            Fields::from([("trigger", Value::Summary(batch.generation, Handle::Trigger))]),
        ))
    }

    pub(super) fn summary_step(
        &mut self,
        kind: &str,
        args: Fields<'_>,
        granted: bool,
    ) -> Step<(&'static str, Fields<'static>)> {
        let probe = self.script.summary.as_ref().ok_or("SG302")?;
        let session = self.active.ok_or("SG103")?;
        if matches!(kind, "AutomaticGate" | "OverflowGate") {
            return self.gate(kind == "OverflowGate", session);
        }
        let batch = &mut self.batch;
        if batch.turn != self.turns
            || batch.session != session
            || args
                .get("session")
                .is_some_and(|v| !matches!(v,Value::Session(id) if *id==session))
        {
            return Err("SG103");
        }
        let generation = batch.generation;
        let i = batch.index;
        let bound = |name: &str, h: Handle| matches!(args.get(name),Some(Value::Summary(g,k)) if *g==generation && *k==h);
        let mut out = Fields::new();
        let mut put = |name, h| {
            out.insert(name, Value::Summary(generation, h));
        };
        let mut ready = |op| -> Step<bool> {
            let observation = match self.adapter.as_deref_mut() {
                Some(host) => host.perform(Action::Summary(op))?,
                None => probe.observe(op, i)?,
            };
            match observation {
                Observation::Ready => Ok(true),
                Observation::Blocked => Ok(false),
                Observation::ReportedFailure if matches!(op, SummaryOp::Settle) => {
                    batch.counts.reported += 1;
                    Ok(false)
                }
                _ => Err("UnexpectedObservation"),
            }
        };
        let (next, label) = match (kind, batch.phase) {
            ("MeasureContext", Phase::Trigger) if bound("trigger", Handle::Trigger) => {
                if ready(SummaryOp::Measure)? {
                    put("result", Handle::Measurement);
                    (Phase::Measured, "required")
                } else {
                    put("report", Handle::Report(false));
                    (Phase::Finished, "fits")
                }
            }
            ("PlanSummary", Phase::Measured) if bound("measurement", Handle::Measurement) => {
                if ready(SummaryOp::Plan)? {
                    put("batch", Handle::Batch);
                    (Phase::Planned, "ready")
                } else {
                    put("report", Handle::Report(false));
                    (Phase::Finished, "noCut")
                }
            }
            ("PreflightBatch", Phase::Planned) if bound("batch", Handle::Batch) => {
                if ready(SummaryOp::Preflight)? {
                    (Phase::Ready, "clear")
                } else {
                    (Phase::Failed, "pending")
                }
            }
            ("NextChunk", Phase::Ready) if bound("batch", Handle::Batch) => {
                if ready(SummaryOp::Next)? {
                    put("part", Handle::Part(i));
                    (Phase::Selected, "available")
                } else {
                    (Phase::Complete, "complete")
                }
            }
            ("AdmitSummary", Phase::Selected) if bound("part", Handle::Part(i)) => {
                if ready(SummaryOp::Admit)? {
                    put("request", Handle::Request(i));
                    (Phase::Admitted, "ready")
                } else {
                    (Phase::Failed, "failed")
                }
            }
            ("SummarizePart", Phase::Admitted) if bound("request", Handle::Request(i)) => {
                if !granted {
                    return Err("SG301");
                }
                if ready(SummaryOp::Send)? {
                    batch.counts.sent += 1;
                }
                put("attempt", Handle::Attempt(i));
                (Phase::Sent, "returned")
            }
            ("SettleSummary", Phase::Sent)
                if bound("part", Handle::Part(i)) && bound("attempt", Handle::Attempt(i)) =>
            {
                if ready(SummaryOp::Settle)? {
                    batch.counts.reported += 1;
                    put("reply", Handle::Reply(i));
                    (Phase::Reported, "reported")
                } else {
                    (Phase::Failed, "failed")
                }
            }
            ("AppendSummary", Phase::Reported)
                if bound("batch", Handle::Batch) && bound("reply", Handle::Reply(i)) =>
            {
                if ready(SummaryOp::Append)? {
                    batch.index += 1;
                    (Phase::Ready, "valid")
                } else {
                    (Phase::Failed, "invalid")
                }
            }
            ("ValidateReplacement", Phase::Complete) if bound("batch", Handle::Batch) => {
                if ready(SummaryOp::Validate)? {
                    put("candidate", Handle::Candidate);
                    (Phase::Validated, "ready")
                } else {
                    (Phase::Failed, "invalid")
                }
            }
            ("ArchiveAndReplace", Phase::Validated) if bound("candidate", Handle::Candidate) => {
                if ready(SummaryOp::Commit)? {
                    batch.counts.archives += 1;
                    put("report", Handle::Report(true));
                    (Phase::Finished, "saved")
                } else {
                    (Phase::Failed, "failed")
                }
            }
            ("HandleSummaryFailure", Phase::Failed) if bound("batch", Handle::Batch) => {
                if ready(SummaryOp::Failure)? {
                    put("report", Handle::Report(false));
                    (Phase::Finished, "unchanged")
                } else {
                    (Phase::Finished, "propagate")
                }
            }
            ("RecoveryResult", Phase::Finished) if bound("report", Handle::Report(true)) => {
                if let Some(host) = self.adapter.as_deref_mut() {
                    if !matches!(host.perform(Action::Recover)?, Observation::Ready) {
                        return Err("UnexpectedObservation");
                    }
                    self.active = None;
                }
                (Phase::Finished, "replaced")
            }
            ("RecoveryResult", Phase::Finished) if bound("report", Handle::Report(false)) => {
                (Phase::Finished, "unchanged")
            }
            _ => return Err("SG103"),
        };
        batch.phase = next;
        Ok((label, out))
    }
}

impl<'a> super::Run<'a, '_> {
    /// Manual authority enters through this API, never an edge, script or
    /// input binding. Only the closed batch vocabulary is available here.
    pub(super) fn manual(
        &mut self,
    ) -> Result<std::collections::BTreeMap<String, super::Scalar>, &'a str> {
        let (name, entry) = self
            .program
            .agents()
            .get_key_value("CompactContext")
            .ok_or("SG101")?;
        if entry.inputs.len() != 2
            || !entry.inputs.get("session").is_some_and(|t| t == "Session")
            || !entry
                .inputs
                .get("trigger")
                .is_some_and(|t| t == "CompactionTrigger")
            || entry.outputs.len() != 1
            || !entry
                .outputs
                .get("report")
                .is_some_and(|t| t == "CompactionReport")
            || entry.needs.len() != 1
            || entry.needs.get("model") != Some(&false)
            || entry.nodes.values().any(|n| {
                !supports(&n.kind)
                    || matches!(
                        n.kind.as_str(),
                        "AutomaticGate" | "OverflowGate" | "RecoveryResult"
                    )
            })
        {
            return Err("SG302");
        }
        self.host.notify(Action::OpenManual)?;
        self.host.active = Some(0);
        self.host.batch = Batch {
            generation: 1,
            phase: Phase::Trigger,
            ..Default::default()
        };
        let args = Fields::from([
            ("session", Value::Session(0)),
            ("trigger", Value::Summary(1, Handle::Trigger)),
        ]);
        let result = self.invoke(
            name,
            0,
            args,
            super::Grants {
                model: true,
                tools: super::ToolGrant::Denied,
            },
        )?;
        if self.host.batch.phase != Phase::Finished
            || !matches!(
                result.get("report"),
                Some(Value::Summary(1, Handle::Report(_)))
            )
        {
            return Err("SG103");
        }
        Ok(Default::default())
    }
}
