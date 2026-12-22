//! Offline Full text-turn adapter. No transport, tools, steering or filesystem.
//!
//! Only empty, cutoff and final observations exist in this profile. Recognize
//! the remaining coding contracts for validation but fail closed if a graph
//! actually visits an unavailable operation. The graph chooses all successors.

// Rust guideline compliant 2026-08-12

use super::{Fields, Host, Step, Value};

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

impl Host {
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
            // Fresh task, no edit, no configured spending ceiling, no queued
            // input or continuations. This is not a policy or billing adapter.
            "PrepareEdit" | "DrainSteering" | "BeforeRequest" | "ProjectionGuard" => "ready",
            "CheckCost" => "allowed",
            "SendAttempt" => {
                let Value::Reply(t, reply) = self.ask(&args["view"], granted)? else {
                    return Err("SG103");
                };
                out.insert("attempt", Value::MainAttempt(t, reply));
                "returned"
            }
            "DrainContinuations" => "drained",
            "DecodeBatch" => {
                let Value::MainAttempt(t, reply) = args["attempt"] else {
                    return Err("SG103");
                };
                out.insert("reply", Value::Reply(t, reply));
                "valid"
            }
            "AcceptReply" => {
                if !matches!(args["reply"],Value::Reply(t,_) if t==turn) {
                    return Err("SG103");
                }
                out.insert("reply", args["reply"].clone());
                "ready"
            }
            "DeliverNext" => "done",
            _ => return Err("SG302"),
        };
        Ok((label, out))
    }
}
