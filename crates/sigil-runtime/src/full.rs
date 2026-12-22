//! Full text turns with scripted observations or a caller-provided adapter.
//!
//! Only the host sees raw responses or performs accounting. Recognize
//! the remaining coding contracts for validation but fail closed if a graph
//! actually visits an unavailable operation. The graph chooses all successors.

// Rust guideline compliant 2026-08-12

use super::{Action, Fields, Grants, Host, Observation, Reply, Step, Value};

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
        grants: Grants,
    ) -> Step<(&'static str, Fields<'static>)> {
        let mut out = Fields::new();
        let turn = self.turns;
        if let Some(view) = args.get("view")
            && !matches!(view,Value::View(t,id) if *t==turn && *id==self.views)
        {
            return Err("SG103");
        }
        if let Some(attempt) = args.get("attempt")
            && !matches!(attempt,Value::MainAttempt(t,id,_) if *t==turn && *id==self.calls)
        {
            return Err("SG103");
        }
        let label = match kind {
            // Neither profile has an interactive editor queue.
            "PrepareEdit" => {
                self.notify(Action::PrepareEdit)?;
                "ready"
            }
            "DrainSteering" | "BeforeRequest" => "ready",
            "ProjectionGuard" => match self.adapter.as_deref_mut() {
                None => "ready",
                Some(host) => match host.perform(Action::ProjectionGuard)? {
                    Observation::Ready => "ready",
                    Observation::Pinned => "tooLarge",
                    _ => return Err("UnexpectedObservation"),
                },
            },
            "Restore" if matches!(args["request"],Value::Recall(t) if t==turn) => {
                self.notify(Action::Restore)?;
                "restored"
            }
            "CheckCost" => {
                self.notify(Action::CheckCost)?;
                "allowed"
            }
            "SendAttempt" => {
                let mut outcome = "returned";
                let scripted = if self.adapter.is_some() {
                    if !grants.model {
                        return Err("SG301");
                    }
                    match self
                        .adapter
                        .as_deref_mut()
                        .ok_or("SG103")?
                        .perform(Action::Send {
                            fixture_tools: grants.fixture_tools,
                        })? {
                        Observation::Ready => {}
                        Observation::BadReasoning => outcome = "badReasoning",
                        _ => return Err("UnexpectedObservation"),
                    }
                    self.calls += 1;
                    None
                } else {
                    let Value::Reply(_, reply) = self.ask(&args["view"], grants.model)? else {
                        return Err("SG103");
                    };
                    Some(reply)
                };
                out.insert("attempt", Value::MainAttempt(turn, self.calls, scripted));
                outcome
            }
            "RepairReasoning" => match self
                .adapter
                .as_deref_mut()
                .ok_or("SG302")?
                .perform(Action::RepairReasoning)?
            {
                Observation::Ready => "repaired",
                Observation::Blocked => "unresolved",
                _ => return Err("UnexpectedObservation"),
            },
            "RepairImage" | "RestoreAccepted" => {
                if !matches!(args["rejection"],Value::Rejection(t,id) if t==turn && id==self.calls)
                {
                    return Err("SG103");
                }
                let image = kind == "RepairImage";
                let action = if image {
                    Action::RepairImage
                } else {
                    Action::RestoreAccepted
                };
                match self
                    .adapter
                    .as_deref_mut()
                    .ok_or("SG302")?
                    .perform(action)?
                {
                    Observation::Ready => {
                        self.active = None;
                        if image { "repaired" } else { "restored" }
                    }
                    Observation::Blocked => "rejected",
                    _ => return Err("UnexpectedObservation"),
                }
            }
            "DrainContinuations" => {
                self.notify(Action::DrainContinuations)?;
                "drained"
            }
            "DecodeBatch" => {
                let Value::MainAttempt(t, id, reply) = args["attempt"] else {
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
                        failure @ (Observation::BadInput | Observation::BadImage) => {
                            out.insert("rejection", Value::Rejection(t, id));
                            return Ok((
                                if matches!(failure, Observation::BadImage) {
                                    "badImage"
                                } else {
                                    "badInput"
                                },
                                out,
                            ));
                        }
                        Observation::Overflow => return Ok(("overflow", out)),
                        Observation::Recall => Reply::Recall,
                        Observation::Empty => Reply::Empty,
                        Observation::Cutoff => Reply::Cutoff,
                        Observation::Final => Reply::Answer,
                        Observation::Tools if grants.fixture_tools => Reply::Tools,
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
            "ReserveBatch" | "PerformOrdered" => {
                if !grants.fixture_tools {
                    return Err("SG301");
                }
                if !matches!(args["calls"],Value::Calls(t) if t==turn) {
                    return Err("SG103");
                }
                if kind == "ReserveBatch" {
                    self.notify(Action::Reserve)?;
                    "durable"
                } else {
                    self.notify(Action::Perform)?;
                    "completed"
                }
            }
            "DeliverNext" => "done",
            _ => return Err("SG302"),
        };
        Ok((label, out))
    }
}
