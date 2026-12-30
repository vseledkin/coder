//! Full text turns with scripted observations or a caller-provided adapter.
//!
//! Only the host sees raw responses or performs accounting. Recognize
//! the remaining coding contracts for validation but fail closed if a graph
//! actually visits an unavailable operation. The graph chooses all successors.

// Rust guideline compliant 2026-08-12

use super::{Action, Fields, Grants, Host, Observation, Reply, Step, ToolGrant, Value};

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
        let grant = grants.tools;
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
            "DrainSteering" => {
                self.notify(Action::DrainSteering { first: turn == 1 })?;
                "ready"
            }
            "BeforeRequest" => {
                self.notify(Action::BeforeRequest)?;
                "ready"
            }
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
                        .perform(Action::Send { grant })?
                    {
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
                        Observation::Tools if grant != ToolGrant::Denied => Reply::Tools,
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
                if grant == ToolGrant::Denied {
                    return Err("SG301");
                }
                if !matches!(args["calls"],Value::Calls(t) if t==turn) {
                    return Err("SG103");
                }
                if kind == "ReserveBatch" {
                    self.notify(Action::Reserve { grant })?;
                    "durable"
                } else {
                    self.notify(Action::Perform { grant })?;
                    "completed"
                }
            }
            "DeliverNext" => match self.adapter.as_deref_mut() {
                None => "done",
                Some(host) => {
                    // Consume the final answer's session authorization exactly once,
                    // after FinishView and before any subsequent BeginTurn.
                    let Value::Session(id) = args["session"] else {
                        return Err("SG103");
                    };
                    if self.pending_view.is_some() || self.pending_delivery.take() != Some(id) {
                        return Err("SG103");
                    }
                    if turn >= self.turn_limit {
                        "done"
                    } else {
                        match host.perform(Action::DeliverNext)? {
                            Observation::Delivered => {
                                self.delivered_through = turn;
                                "delivered"
                            }
                            Observation::Skip => "done",
                            _ => return Err("UnexpectedObservation"),
                        }
                    }
                }
            },
            _ => return Err("SG302"),
        };
        Ok((label, out))
    }
}

#[cfg(test)]
mod tests {
    use super::{Action, Observation, Step};
    use crate::text::{self, Adapter};

    const CODER: &str = include_str!("../../../benchmarks/sigil/coder.sgl");

    #[derive(Default)]
    struct Queue {
        cutoff: bool,
        drains: Vec<bool>,
        deliveries: usize,
    }

    impl Adapter for Queue {
        fn perform(&mut self, action: Action<'_>) -> Step<Observation> {
            let first = self.drains.len() == 1;
            Ok(match action {
                Action::DrainSteering { first } => {
                    self.drains.push(first);
                    Observation::Ready
                }
                Action::AutomaticGate => Observation::Skip,
                Action::Decode if first && self.cutoff => Observation::Cutoff,
                Action::Decode => Observation::Final,
                Action::Finish if first && self.cutoff => Observation::Ready,
                Action::Finish if first => Observation::Answer("middle reply".into()),
                Action::Finish => Observation::Answer("answer".into()),
                Action::DeliverNext => {
                    self.deliveries += 1;
                    Observation::Delivered
                }
                _ => Observation::Ready,
            })
        }
    }

    #[test]
    fn queue_delivery_requires_a_final_answer_and_another_outer_turn() {
        let program = sigil_lang::load(CODER).unwrap();
        for (cutoff, limit, deliveries, answer) in [
            (false, 2, 1, "answer"),
            (true, 2, 0, "answer"),
            (false, 1, 0, "middle reply"),
        ] {
            let mut queue = Queue {
                cutoff,
                ..Queue::default()
            };
            let report = text::execute(&program, "Coder", "begin".into(), limit, &mut queue);
            assert_eq!(report.exit(), "success");
            assert_eq!(queue.drains, &[true, false][..limit as usize]);
            assert_eq!(queue.deliveries, deliveries);
            assert_eq!(
                serde_json::to_value(report).unwrap()["output"]["answer"],
                answer
            );
        }
    }

    #[test]
    fn queue_delivery_invalidates_the_previous_answer_port() {
        let changed = CODER.replace(
            "queue.delivered   -> turn",
            "queue.delivered -> success(answer = finish.answer)",
        );
        let program = sigil_lang::load(&changed).unwrap();
        let mut queue = Queue::default();
        let report = text::execute(&program, "Coder", "begin".into(), 2, &mut queue);
        assert_eq!(queue.deliveries, 1);
        assert_eq!(report.exit(), "SG103");
    }

    #[test]
    fn exhausted_begin_revokes_prior_delivery() {
        let changed = CODER.replace(
            "node queue",
            "node smaller : BeginTurn { session = open.session, limit = 1 }\n    node queue",
        ).replace("final.ready       -> queue", "final.ready -> smaller\n    smaller.ready -> fail Unexpected\n    smaller.exhausted -> queue");
        let program = sigil_lang::load(&changed).unwrap();
        let mut queue = Queue::default();
        let report = text::execute(&program, "Coder", "begin".into(), 2, &mut queue);
        assert_eq!(queue.deliveries, 0);
        assert_eq!(report.exit(), "SG103");
    }

    #[test]
    fn queue_cannot_deliver_before_view_finalization() {
        let changed = CODER.replace(
            "finish.final      -> final",
            "finish.final -> queue when host.turn_limit < 3\n    finish.final -> final otherwise",
        );
        let program = sigil_lang::load(&changed).unwrap();
        let mut queue = Queue::default();
        let report = text::execute(&program, "Coder", "begin".into(), 2, &mut queue);
        assert_eq!(report.exit(), "SG103");
        assert_eq!(queue.deliveries, 0);
    }
}
