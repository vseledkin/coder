//! Local goal management and explicit, foreground goal execution.

// Rust guideline compliant 2026-08-12

use super::{Console, Route, Session};
use crate::{
    goal::{Goal, Status, StopVerb},
    terminal::{self, Input, dialog},
    transport,
};
use anyhow::{Context, Result, ensure};

const HELP: &str = "Use /goal OBJECTIVE or /goal --budget TOKENS OBJECTIVE. Manage it with /goal edit, pause, resume or clear.";

pub(super) fn show(goal: Option<&Goal>) {
    if let Some(goal) = goal {
        ui_println!("{}", goal.summary());
    } else {
        ui_println!("No goal is currently set.");
    }
    ui_println!("{HELP}");
}

fn replace(goal: &Goal) -> Result<bool> {
    if goal.status == Status::Complete {
        return Ok(true);
    }
    ensure!(
        terminal::enabled(),
        "An unfinished goal exists. Use /goal edit OBJECTIVE or /goal clear first"
    );
    let _questions = dialog::Questions;
    Ok(dialog::select(
        "Replace unfinished goal?",
        &goal.summary(),
        vec![
            ("keep".into(), "Keep current goal".into()),
            ("replace".into(), "Replace goal and reset usage".into()),
        ],
        false,
    )
    .as_deref()
        == Some("replace"))
}

fn save(s: &mut Session, goal: Option<Goal>) -> Result<()> {
    let previous = std::mem::replace(&mut s.goal, goal);
    if let Err(error) = s.save_meta("idle") {
        s.goal = previous;
        return Err(error);
    }
    Ok(())
}

impl Console<'_> {
    pub(super) fn goal(
        &mut self,
        s: &mut Session,
        route: &Route,
        input: &Input,
        args: &str,
        saw_completion: bool,
    ) -> Result<()> {
        let current = || {
            s.goal
                .clone()
                .context("No goal is currently set. Use /goal OBJECTIVE")
        };
        let (command, rest) = args.split_once(char::is_whitespace).unwrap_or((args, ""));
        let mut goal = match (
            StopVerb::parse(&input.text),
            command.to_ascii_lowercase().as_str(),
        ) {
            (None, "" | "status") if rest.is_empty() => {
                show(s.goal.as_ref());
                return Ok(());
            }
            (Some(StopVerb::Clear), _) => {
                save(s, None)?;
                ui_println!("Goal cleared.");
                return Ok(());
            }
            (Some(StopVerb::Pause), _) => {
                let mut goal = current()?;
                ensure!(
                    !matches!(goal.status, Status::Complete | Status::BudgetLimited),
                    "This goal has ended"
                );
                goal.status = Status::Paused;
                save(s, Some(goal))?;
                ui_println!("Goal paused. Use /goal resume to continue.");
                return Ok(());
            }
            (None, "resume") if rest.is_empty() => current()?,
            (None, "edit") => {
                let mut goal = current()?;
                ensure!(
                    !rest.is_empty() || terminal::enabled(),
                    "Use /goal edit OBJECTIVE"
                );
                let restart = goal.status == Status::Complete;
                ensure!(
                    !restart || saw_completion,
                    "Editing a completed goal starts a potentially paid turn. Check /goal and submit again to proceed. In full screen, widen the window until the complete label is visible."
                );
                let text = if rest.is_empty() {
                    let help = if restart {
                        "Enter restarts the goal and may incur charges · Esc cancels"
                    } else {
                        "Enter saves · Esc cancels"
                    };
                    let _questions = dialog::Questions;
                    let Some(text) = dialog::text("Edit goal", help, &goal.objective) else {
                        return Ok(());
                    };
                    text
                } else {
                    rest.to_owned()
                };
                goal.edit(&text)?;
                if goal.status != Status::Complete {
                    save(s, Some(goal))?;
                    show(s.goal.as_ref());
                    return Ok(());
                }
                goal.status = Status::Paused;
                goal
            }
            _ => {
                let (objective, budget) = if command == "--budget" {
                    let (n, text) = rest
                        .trim_start()
                        .split_once(char::is_whitespace)
                        .context(HELP)?;
                    let cap = n
                        .parse::<std::num::NonZeroU64>()
                        .context("Goal budget must be a positive token count")?;
                    (text, Some(cap.get()))
                } else {
                    ensure!(!command.starts_with("--"), HELP);
                    (args, None)
                };
                let next = Goal::new(objective, budget)?;
                if let Some(prior) = &s.goal
                    && !replace(prior)?
                {
                    return Ok(());
                }
                next
            }
        };
        crate::program::check_session(&self.control, route, s)?;
        transport::preflight(self.store, route)?;
        crate::agent::check_cost(s, &self.control)?;
        goal.start()?;
        // Keep the original run even if returned-turn recovery replaces s.goal.
        let window = goal.cancel_window();
        let prompt = goal.prompt();
        save(s, Some(goal))?;
        // Show the goal, and let /goal pause reach it, before preparing the
        // first request. That step can compact the context first.
        terminal::status(s, route, self.store);
        ui_println!("Goal active · /goal for progress · Esc or /goal pause to stop");
        let result = self
            .turn(s, route, &prompt, Some(input))
            .and_then(|t| t.answer);
        drop(window);
        if s.requires_reopen()
            || result
                .as_ref()
                .is_err_and(|e| e.is::<super::RecoveryRequired>())
        {
            return result.map(|_| ());
        }
        let limited = result.as_ref().is_err_and(|e| {
            matches!(
                crate::agent::stop_status(e),
                "stopped_usage_limit" | "stopped_max_cost"
            )
        });
        if let Some(goal) = &mut s.goal {
            goal.stop(limited);
            ui_println!("{}", goal.summary());
            if goal.status == Status::Paused {
                ui_println!("Use /goal resume to continue.");
            }
        }
        s.save_meta(
            self.receipt
                .filter(|status| !matches!(*status, "done" | "interrupted"))
                .unwrap_or("idle"),
        )?;
        result.map(|_| ())
    }
}
