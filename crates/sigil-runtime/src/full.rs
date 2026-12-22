//! Full text turns with scripted observations or a caller-provided adapter.
//!
//! Only the host sees raw responses or performs accounting. Recognize
//! the remaining coding contracts for validation but fail closed if a graph
//! actually visits an unavailable operation. The graph chooses all successors.

// Rust guideline compliant 2026-08-12

use super::{Action, Fields, Host, Observation, Reply, Step, Value};

pub(super) fn supports(kind: &str) -> bool {
    matches!(
        kind,
        "PrepareEdit"
            | "CheckCost"
            | "DrainSteering"
            | "BeforeRequest"
            | "ProjectionGuard"
            | "SendAttempt"
            | "DrainContinuations"
            | "DecodeBatch"
            | "AcceptReply"
            | "Classify"
            | "FinishView"
            | "DeliverNext"
            | "RepairReasoning"
            | "RecordRefusal"
            | "AccountUnusable"
            | "RepairImage"
            | "RestoreAccepted"
            | "OverflowGate"
            | "Restore"
            | "ReserveBatch"
            | "PerformOrdered"
    )
}

impl Host<'_> {
    pub(super) fn full_step(
        &mut self,
        kind: &str,
        args: Fields<'_>,
        granted: bool,
    ) -> Step<(&'static str, Fields<'static>)> {
        let mut out = Fields::new();
        let turn = self.turns;
        if let Some(view) = args.get("view")
            && !matches!(view,Value::View(t) if *t==turn)
        {
            return Err("SG103");
        }
        if let Some(attempt) = args.get("attempt")
            && !matches!(attempt,Value::MainAttempt(t,_) if *t==turn)
        {
            return Err("SG103");
        }
        let label = match kind {
            // Neither profile has queued input, steering or projected views.
            "PrepareEdit" => {
                self.notify(Action::PrepareEdit)?;
                "ready"
            }
            "DrainSteering" | "BeforeRequest" | "ProjectionGuard" => "ready",
            "CheckCost" => {
                self.notify(Action::CheckCost)?;
                "allowed"
            }
            "SendAttempt" => {
                let scripted = if self.adapter.is_some() {
                    if !granted {
                        return Err("SG301");
                    }
                    self.notify(Action::Send)?;
                    self.calls += 1;
                    None
                } else {
                    let Value::Reply(_, reply) = self.ask(&args["view"], granted)? else {
                        return Err("SG103");
                    };
                    Some(reply)
                };
                out.insert("attempt", Value::MainAttempt(turn, scripted));
                "returned"
            }
            "DrainContinuations" => "drained",
            "DecodeBatch" => {
                let Value::MainAttempt(t, reply) = args["attempt"] else {
                    return Err("SG103");
                };
                let result = if let Some(reply) = reply {
                    reply
                } else {
                    match self
                        .adapter
                        .as_deref_mut()
                        .ok_or("SG103")?
                        .perform(Action::Decode)?
                    {
                        Observation::Empty => Reply::Empty,
                        Observation::Cutoff => Reply::Cutoff,
                        Observation::Final => Reply::Answer,
                        failure @ (Observation::Refusal | Observation::Unusable) => {
                            out.insert("receipt", Value::Receipt(t));
                            return Ok((
                                if matches!(failure, Observation::Refusal) {
                                    "refusal"
                                } else {
                                    "unusable"
                                },
                                out,
                            ));
                        }
                        _ => return Err("UnexpectedObservation"),
                    }
                };
                out.insert("reply", Value::Reply(t, result));
                "valid"
            }
            "AcceptReply" => {
                if !matches!(args["reply"],Value::Reply(t,_) if t==turn) {
                    return Err("SG103");
                }
                self.notify(Action::Accept)?;
                out.insert("reply", args["reply"].clone());
                "ready"
            }
            "RecordRefusal" | "AccountUnusable" if matches!(args["receipt"],Value::Receipt(t) if t==turn) =>
            {
                self.notify(if kind == "RecordRefusal" {
                    Action::RecordRefusal
                } else {
                    Action::AccountUnusable
                })?;
                "recorded"
            }
            "DeliverNext" => "done",
            _ => return Err("SG302"),
        };
        Ok((label, out))
    }
}
