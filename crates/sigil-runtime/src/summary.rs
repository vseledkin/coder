//! One synthetic automatic compaction probe, with no storage or transport.
//!
//! The script supplies already measured facts and one observation per part.
//! The host enforces sequencing and identity; only graph edges choose where
//! to go next. A lost response is not a report or a free request.

// Rust guideline compliant 2026-08-12

use super::{Fields, Step, Value};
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

// Since there is at most one automatic batch per script, a part index
// identifies one immutable observation. Never reuse a consumed part.
#[derive(Default)]
pub(super) struct Batch {
    phase: Phase,
    turn: u64,
    session: usize,
    index: usize,
    pub counts: Counts,
}

pub(super) fn supports(kind: &str) -> bool {
    matches!(
        kind,
        "AutomaticGate"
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

impl Batch {
    pub fn step(
        &mut self,
        kind: &str,
        args: Fields<'_>,
        probe: &Probe,
        turn: u64,
        active: Option<usize>,
        granted: bool,
    ) -> Step<(&'static str, Fields<'static>)> {
        // Repeated below-threshold checks are independent probes. Never
        // replay a supplied nonempty batch on a later turn.
        if kind == "AutomaticGate" && self.phase == Phase::Finished && self.turn != turn {
            if probe.over_limit {
                return Err("ScriptExhausted");
            }
            self.phase = Phase::Fresh;
        }
        let mut out = Fields::new();
        let session = active.ok_or("SG103")?;
        if kind != "AutomaticGate" && (self.turn != turn || self.session != session) {
            return Err("SG103");
        }
        if let Some(Value::Session(id)) = args.get("session")
            && *id != session
        {
            return Err("SG103");
        }
        let part = || probe.parts.get(self.index).copied().ok_or("SG103");
        let (next, label) = match (kind, self.phase) {
            ("AutomaticGate", Phase::Fresh) => {
                self.turn = turn;
                self.session = session;
                out.insert("trigger", Value::Trigger);
                (Phase::Trigger, "probe")
            }
            ("MeasureContext", Phase::Trigger) => {
                if !probe.over_limit || probe.projection_fits {
                    out.insert("report", Value::Report(false));
                    (Phase::Finished, "fits")
                } else {
                    out.insert("result", Value::Measurement);
                    (Phase::Measured, "required")
                }
            }
            ("PlanSummary", Phase::Measured) => {
                if probe.parts.is_empty() {
                    out.insert("report", Value::Report(false));
                    (Phase::Finished, "noCut")
                } else {
                    out.insert("batch", Value::Batch);
                    (Phase::Planned, "ready")
                }
            }
            ("PreflightBatch", Phase::Planned) => {
                if probe.parts.contains(&Part::Pending) {
                    (Phase::Failed, "pending")
                } else {
                    (Phase::Ready, "clear")
                }
            }
            ("NextChunk", Phase::Ready) => {
                if self.index == probe.parts.len() {
                    (Phase::Complete, "complete")
                } else {
                    out.insert("part", Value::Part(self.index));
                    (Phase::Selected, "available")
                }
            }
            ("AdmitSummary", Phase::Selected) if matches!(args["part"],Value::Part(i) if i==self.index) => {
                if part()? == Part::Denied {
                    (Phase::Failed, "failed")
                } else {
                    out.insert("request", Value::Request(self.index));
                    (Phase::Admitted, "ready")
                }
            }
            ("SummarizePart", Phase::Admitted) if matches!(args["request"],Value::Request(i) if i==self.index) =>
            {
                if !granted {
                    return Err("SG301");
                }
                self.counts.sent += 1;
                out.insert("attempt", Value::Attempt(self.index));
                (Phase::Sent, "returned")
            }
            ("SettleSummary", Phase::Sent) if matches!((&args["part"],&args["attempt"]),(Value::Part(i),Value::Attempt(j)) if *i==self.index && i==j) =>
            {
                if part()? == Part::Lost {
                    (Phase::Failed, "failed")
                } else {
                    // Preserve the report even if decoding later fails.
                    self.counts.reported += 1;
                    out.insert("reply", Value::SummaryReply(self.index));
                    (Phase::Reported, "reported")
                }
            }
            ("AppendSummary", Phase::Reported) if matches!(args["reply"],Value::SummaryReply(i) if i==self.index) => {
                if part()? != Part::Ok {
                    (Phase::Failed, "invalid")
                } else {
                    self.index += 1;
                    (Phase::Ready, "valid")
                }
            }
            ("ValidateReplacement", Phase::Complete) => {
                if !probe.smaller {
                    (Phase::Failed, "invalid")
                } else {
                    out.insert("candidate", Value::Candidate);
                    (Phase::Validated, "ready")
                }
            }
            ("ArchiveAndReplace", Phase::Validated) => {
                if !probe.transcript_matches {
                    (Phase::Failed, "failed")
                } else {
                    self.counts.archives += 1;
                    out.insert("report", Value::Report(true));
                    (Phase::Finished, "saved")
                }
            }
            ("HandleSummaryFailure", Phase::Failed) => {
                out.insert("report", Value::Report(false));
                (Phase::Finished, "unchanged")
            }
            ("RecoveryResult", Phase::Finished) => match args["report"] {
                Value::Report(true) => (Phase::Finished, "replaced"),
                Value::Report(false) => (Phase::Finished, "unchanged"),
                _ => return Err("SG103"),
            },
            _ => return Err("SG103"),
        };
        self.phase = next;
        Ok((label, out))
    }
}
