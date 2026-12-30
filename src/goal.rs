//! A session objective. Only explicit user actions can start a run.

// Rust guideline compliant 2026-08-12

use crate::{terminal, usage};
use anyhow::{Result, bail, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{
    sync::{
        Arc, Mutex,
        atomic::{AtomicBool, Ordering},
    },
    time::Instant,
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum StopVerb {
    Pause,
    Clear,
}

impl StopVerb {
    /// Shared by the terminal and the console, including mixed case and
    /// whitespace aliases. Leading space and extra operands are not stops.
    pub(crate) fn parse(line: &str) -> Option<Self> {
        let ("/goal", args) = line.split_once(char::is_whitespace)? else {
            return None;
        };
        match args.trim().to_ascii_lowercase().as_str() {
            "pause" => Some(Self::Pause),
            "clear" => Some(Self::Clear),
            _ => None,
        }
    }
}

// This allocation, not the objective or saved status, identifies a launch.
#[derive(Debug, Default)]
struct Gate {
    retired: bool,
    veto: bool,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct Run(Arc<Mutex<Gate>>);

impl PartialEq for Run {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Run {
    fn gate(&self) -> std::sync::MutexGuard<'_, Gate> {
        self.0.lock().expect("goal cancellation gate poisoned")
    }
}

/// An active goal screen may request one local mutation of this particular run.
/// Neither saved text nor a reloaded goal can recreate the allocation.
#[derive(Clone)]
pub(crate) struct StopRequest {
    run: Run,
    command: StopVerb,
}

// A retired run still identifies its parked goal but cannot interrupt a
// later turn. Serialize the check AND store with the driver's retirement.
impl StopRequest {
    pub(crate) fn cancel_if_running(&self, busy: Option<&AtomicBool>) {
        let mut gate = self.run.gate();
        if !gate.retired {
            // Before Active(true) there is no safe global flag to set and
            // begin() can still reset it. Keep a veto on this run instead.
            gate.veto = true;
            if let Some(cancel) = busy {
                cancel.store(true, Ordering::Relaxed);
            }
        }
    }
}

pub(crate) struct CancelWindow(Run);

impl Drop for CancelWindow {
    fn drop(&mut self) {
        self.0.gate().retired = true;
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum Status {
    Active,
    Paused,
    Blocked,
    UsageLimited,
    BudgetLimited,
    Complete,
}

impl Status {
    pub(crate) fn label(self) -> &'static str {
        match self {
            Self::Active => "active",
            Self::Paused => "paused",
            Self::Blocked => "blocked",
            Self::UsageLimited => "usage limited",
            Self::BudgetLimited => "budget limited",
            Self::Complete => "complete",
        }
    }
}

// An edit can restart paid work. Only a clone of this particular
// completion can authorize a full-screen restart; a peer reload or
// another launch (even with identical text) has a new allocation.
#[derive(Clone, Debug, Default)]
pub(crate) struct Completion(Arc<()>);

impl PartialEq for Completion {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub(crate) struct Goal {
    #[serde(skip)]
    completion: Completion,
    pub(crate) objective: String,
    pub(crate) status: Status,
    token_budget: Option<u64>,
    tokens_used: u64,
    estimated: bool,
    elapsed_ms: u64,
    // A saved objective is not permission to run after restart or in another client.
    #[serde(skip)]
    started: Option<Instant>,
    // Retained through settlement and parking for delivery after idle unlock.
    #[serde(skip)]
    run: Option<Run>,
    #[serde(skip)]
    turn: u32,
    #[serde(skip)]
    requested: Option<Status>,
}

impl Goal {
    pub(crate) fn new(objective: &str, budget: Option<u64>) -> Result<Self> {
        let mut goal = Self {
            completion: Completion::default(),
            objective: String::new(),
            status: Status::Paused,
            token_budget: budget,
            tokens_used: 0,
            estimated: false,
            elapsed_ms: 0,
            started: None,
            run: None,
            turn: 0,
            requested: None,
        };
        goal.edit(objective)?;
        Ok(goal)
    }

    pub(crate) fn edit(&mut self, objective: &str) -> Result<()> {
        let text = objective.trim();
        ensure!(!text.is_empty(), "Provide a goal objective");
        ensure!(
            text.chars().count() <= 4000,
            "Goal exceeds 4,000 characters"
        );
        self.objective = text.to_owned();
        self.run = None;
        Ok(())
    }

    pub(crate) fn start(&mut self) -> Result<()> {
        ensure!(
            self.status != Status::Complete,
            "Goal complete. Set a new goal with /goal OBJECTIVE"
        );
        ensure!(
            self.status != Status::BudgetLimited
                && self.token_budget.is_none_or(|n| n > self.tokens_used),
            "Goal token budget exhausted. Use /goal clear before starting over"
        );
        self.status = Status::Active;
        self.started = Some(Instant::now());
        self.run = Some(Run::default());
        self.completion = Completion::default();
        self.turn = 1;
        self.requested = None;
        Ok(())
    }

    pub(crate) fn active(&self) -> bool {
        self.status == Status::Active && self.started.is_some()
    }

    pub(crate) fn cancel_window(&self) -> Option<CancelWindow> {
        self.run.clone().map(CancelWindow)
    }

    pub(crate) fn completion(&self) -> Option<&Completion> {
        (self.status == Status::Complete).then_some(&self.completion)
    }

    pub(crate) fn active_run(&self) -> Option<&Run> {
        self.run.as_ref().filter(|_| self.active())
    }

    pub(crate) fn can_continue(&self) -> bool {
        self.active_run().is_some_and(|run| {
            let gate = run.gate();
            !gate.retired && !gate.veto
        })
    }

    pub(crate) fn stop_request(&self, command: StopVerb) -> Option<StopRequest> {
        Some(StopRequest {
            run: self.active_run()?.clone(),
            command,
        })
    }

    /// Only the lock-owning driver consumes this, before attempting the save.
    pub(crate) fn accept_stop(&mut self, request: &StopRequest, local: Option<&str>) -> bool {
        if self.started.is_some()
            || self.status == Status::Active
            || local.and_then(StopVerb::parse) != Some(request.command)
            || self.run.as_ref() != Some(&request.run)
        {
            return false;
        }
        self.run = None;
        true
    }

    fn tick(&mut self) {
        if let Some(start) = &mut self.started {
            self.elapsed_ms = self
                .elapsed_ms
                .saturating_add(start.elapsed().as_millis() as u64);
            *start = Instant::now();
        }
    }

    pub(crate) fn stop(&mut self, limited: bool) {
        if self.status == Status::Active {
            self.tick();
            self.status = if limited {
                Status::UsageLimited
            } else {
                Status::Paused
            };
        }
        self.started = None;
        self.requested = None;
    }

    /// Count new input (including writes) and output, never billed dollars.
    /// Missing cache measurements give an upper bound, not an observed miss.
    pub(crate) fn account(&mut self, usage: &Value) {
        // Recovery may owe the active goal one journaled charge but must
        // never reconstruct the foreground timer or initiate a new run.
        if self.status != Status::Active {
            return;
        }
        self.tick();
        let input = usage::cache_sample(usage);
        let output = usage["output_tokens"]
            .as_u64()
            .or_else(|| usage["completion_tokens"].as_u64());
        if let (Some((total, reads, _)), Some(out)) = (input, output) {
            self.estimated |= total != 0 && reads.is_none();
            self.tokens_used = self
                .tokens_used
                .saturating_add(total.saturating_sub(reads.unwrap_or(0)))
                .saturating_add(out);
        } else {
            self.estimated = true;
        }
        self.status = if self.token_budget.is_some_and(|cap| self.tokens_used >= cap) {
            Status::BudgetLimited
        } else if self.token_budget.is_some() && (input.is_none() || output.is_none()) {
            // An incomplete charge cannot safely admit another budgeted request.
            Status::UsageLimited
        } else {
            self.requested.take().unwrap_or(Status::Active)
        };
    }

    /// Reject another summary part once this foreground run has stopped.
    pub(crate) fn ended(&self) -> bool {
        self.started.is_some() && self.status != Status::Active
    }

    pub(crate) fn summary(&self) -> String {
        let budget = self
            .token_budget
            .map_or_else(String::new, |n| format!(" / {n}"));
        let estimate = if self.estimated {
            " (usage estimated or incomplete)"
        } else {
            ""
        };
        let elapsed = self.elapsed_ms / 1000 + self.started.map_or(0, |t| t.elapsed().as_secs());
        format!(
            "Goal · {}\nObjective: {}\nTime used: {elapsed}s · Tokens used: {}{budget}{estimate}",
            self.status.label(),
            terminal::clean(&self.objective),
            self.tokens_used
        )
    }

    pub(crate) fn prompt(&self) -> String {
        format!(
            "Pursue this session goal: {}\n\nKeep the full objective intact. Verify each requirement against current evidence before calling update_goal with status complete. Report concrete progress; unfinished work continues automatically. Use get_goal after compaction. Only use blocked after the same unavoidable blocker persists for three consecutive goal turns. Explain the outcome before updating status. {}",
            self.objective,
            self.budget()
        )
    }

    fn budget(&self) -> String {
        self.token_budget.map_or_else(String::new, |n| {
            format!(
                "Token budget: {n}; remaining: {}.",
                n.saturating_sub(self.tokens_used)
            )
        })
    }

    pub(crate) fn continuation(&mut self) -> String {
        self.turn = self.turn.saturating_add(1);
        format!(
            "[harness] Goal turn {}. Continue the user's active goal. Recover the objective with get_goal if needed. Take the next concrete step, verify results and use update_goal when complete or genuinely blocked. {}",
            self.turn,
            self.budget()
        )
    }

    pub(crate) fn tool(&mut self, name: &str, args: &Value, usage: &Value) -> Result<String> {
        ensure!(
            self.active() && self.requested.is_none(),
            "Goal work has stopped"
        );
        let mut result = self.clone();
        match name {
            "get_goal" => ensure!(args == &json!({}), "get_goal takes no arguments"),
            "update_goal" => {
                ensure!(
                    args.as_object().is_some_and(|m| m.len() == 1),
                    "Only status may be updated"
                );
                result.requested = Some(match args["status"].as_str() {
                    Some("complete") => Status::Complete,
                    Some("paused") => Status::Paused,
                    Some("blocked") if self.turn >= 3 => Status::Blocked,
                    Some("blocked") => bail!(
                        "Check the same blocker for three consecutive goal turns before stopping"
                    ),
                    _ => bail!(
                        "Expected complete, blocked or paused; only the user can resume or replace a goal"
                    ),
                });
            }
            _ => bail!("Unknown goal tool"),
        }
        // Preview the current response once. The session's billing commit applies
        // the transition and usage together, not once per call in a tool batch.
        self.requested = result.requested;
        result.account(usage);
        let mut output = json!(result);
        output["remaining_tokens"] = json!(
            result
                .token_budget
                .map(|n| n.saturating_sub(result.tokens_used))
        );
        output["time_used_seconds"] = json!(result.elapsed_ms / 1000);
        Ok(output.to_string())
    }

    pub(crate) fn stopping(&self, usage: &Value) -> bool {
        let mut next = self.clone();
        next.account(usage);
        !next.active()
    }
}

pub(crate) fn tools() -> [Value; 2] {
    [
        json!({"type":"function","name":"get_goal","description":"Read the user's session objective, status, elapsed time, usage and remaining token budget.","strict":false,
        "parameters":{"type":"object","properties":{},"required":[],"additionalProperties":false}}),
        json!({"type":"function","name":"update_goal","description":"End goal work. First tell the user the result. Complete only after verifying the entire objective. Blocked requires the same blocker on three consecutive goal turns and no safe progress possible. Pause only if the user explicitly asks. Never stop merely because the task is difficult.","strict":false,
        "parameters":{"type":"object","properties":{"status":{"type":"string","enum":["complete","blocked","paused"]}},"required":["status"],"additionalProperties":false}}),
    ]
}

#[cfg(test)]
mod tests {
    use super::{Goal, StopVerb};
    use anyhow::Result;

    #[test]
    fn busy_stop_targets_one_parked_run() -> Result<()> {
        let mut goal = Goal::new("alpha", Some(100))?;
        let clear = Some("/goal clear");
        assert!(goal.stop_request(StopVerb::Clear).is_none());
        goal.start()?;
        let screen = goal.clone();
        for text in [
            "/goal",
            "/goal clear extra",
            "/goal resume",
            " /goal pause",
            "/GOAL pause",
            "/goalpause",
            "/goal pAUsE extra",
        ] {
            assert!(StopVerb::parse(text).is_none());
        }
        let first = screen
            .stop_request(StopVerb::parse("/goal clear\n").unwrap())
            .unwrap();
        let other = screen.stop_request(StopVerb::Pause).unwrap();
        assert!(!goal.accept_stop(&first, clear));
        goal.account(&serde_json::json!({"input_tokens": 1}));
        assert!(goal.ended());
        assert!(!goal.accept_stop(&first, clear));
        goal.stop(false);
        assert!(!goal.accept_stop(&first, None));
        assert!(!goal.accept_stop(&first, Some("/goal pause")));
        let disk = serde_json::to_value(&goal)?;
        assert!(disk.get("run").is_none());
        let mut reopened: Goal = serde_json::from_value(disk.clone())?;
        assert!(!reopened.accept_stop(&first, clear));
        assert!(goal.accept_stop(&first, Some("/goal\t  CleAr\n")));
        assert_eq!(serde_json::to_value(&goal)?, disk);
        assert!(!goal.accept_stop(&first, clear));
        assert!(!goal.accept_stop(&other, Some("/goal pause")));
        Ok(())
    }

    #[test]
    fn busy_stop_rejects_same_text_and_new_run() -> Result<()> {
        let mut goal = Goal::new("alpha", None)?;
        let pause = Some("/goal pause");
        goal.start()?;
        let old = goal.stop_request(StopVerb::Pause).unwrap();
        goal.stop(false);
        let mut other = Goal::new("alpha", None)?;
        other.start()?;
        other.stop(false);
        assert!(!other.accept_stop(&old, pause));
        let mut edited = goal.clone();
        edited.edit("beta")?;
        edited.edit("alpha")?;
        assert!(!edited.accept_stop(&old, pause));
        goal.start()?;
        let new = goal.stop_request(StopVerb::Pause).unwrap();
        goal.stop(false);
        assert!(!goal.accept_stop(&old, pause));
        assert!(goal.edit("  ").is_err());
        assert!(goal.accept_stop(&new, pause));
        Ok(())
    }
}
