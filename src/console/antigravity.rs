//! Handle explicit ACP model selections without converting the parked Coder session.

// Rust guideline compliant 2026-08-12

use super::{Console, Route, Session, skills};
use crate::{
    antigravity::{Agent, LABEL},
    setup::models::{self, Choice},
    terminal::{self, Input, dialog},
};
use anyhow::{Context, Result, bail, ensure};

pub(super) struct Active {
    pub model: String,
    revision: models::Revision,
    // A broken connection remains selected until the user explicitly switches.
    // Never retry a failed agent prompt on the parked inference connection.
    agent: Option<Agent>,
}

impl Console<'_> {
    pub(super) fn external(&mut self, s: &Session, route: &Route, input: &Input) -> Result<bool> {
        let choice = input.model_choice.as_ref();
        if let Some(Choice::Antigravity { revision, model }) = choice {
            ensure!(
                input.local_text().and_then(|t| t.strip_prefix("/model ")) == Some(model.as_str()),
                "Model selection changed"
            );
            ensure!(
                self.cli.session_program.is_none()
                    && !self.cli.no_bash
                    && self.control.cost_limit.is_none(),
                "Antigravity manages its own tools and billing. Use an unrestricted interactive session."
            );
            let fresh = || -> Result<()> {
                ensure!(
                    *revision == models::revision(&self.store.0)
                        && crate::antigravity::models(self.store).contains(model),
                    "Connection changed. Reopen /model and select again."
                );
                Ok(())
            };
            fresh()?;
            if let Some(active) = &mut self.external
                && active.revision == *revision
                && active.agent.is_some()
            {
                active.select(model, &self.control)?;
                return Ok(true);
            }
            let questions = dialog::Questions;
            let hint = format!(
                "{model} · Google login\nOnly continue in a trusted folder. agy can run tools and workspace hooks under its own rules. No Coder history is sent.\n{:?}",
                s.record.cwd
            );
            let consent = dialog::select(
                "Start Google Antigravity?",
                &hint,
                vec![
                    ("no".into(), "Keep current model".into()),
                    ("yes".into(), "Start Antigravity in this folder".into()),
                ],
                false,
            );
            if consent.as_deref() != Some("yes") {
                return Ok(true);
            }
            fresh()?;
            drop(questions);
            self.control.begin();
            let agent = Agent::open(&s.record.cwd, model, &self.control)?;
            fresh()?;
            self.external = Some(Active {
                agent: Some(agent),
                model: model.clone(),
                revision: revision.clone(),
            });
            self.control.set_bash(false);
            terminal::agent_session();
            ui_println!(
                "{LABEL} · {model}. Google manages this chat and tools. Use /model to switch back."
            );
            return Ok(true);
        }
        let Some(active) = &mut self.external else {
            return Ok(false);
        };
        let line = input.local_text().unwrap_or_default();
        if matches!(line, "/quit" | "/exit") {
            return Ok(false);
        }
        if let Some(Choice::Native { target, .. }) = choice {
            target.validate(self.store, route)?;
        }
        if choice.is_some()
            || matches!(
                line.split_whitespace().next(),
                Some("/new" | "/login" | "/logout")
            )
        {
            let _questions = dialog::Questions;
            let consent = dialog::select(
                "Leave Antigravity?",
                "Its messages stay with Google. Resume the parked Coder conversation without importing them?",
                vec![
                    ("keep".into(), "Keep Antigravity".into()),
                    ("leave".into(), "Return to Coder".into()),
                ],
                false,
            );
            if consent.as_deref() != Some("leave") {
                return Ok(true);
            }
            if let Some(Choice::Native { target, .. }) = choice {
                target.validate(self.store, route)?;
            }
            let commands = skills::menu(self.store, s.project_sources(self.store)?.as_ref())?;
            let thinking = crate::config::settings(self.store)?["show_thinking"] == "full";
            self.control.configure(&self.cli, &s.record.config)?;
            self.external = None;
            self.control.set_bash(s.record.agent);
            terminal::replay(s, commands, thinking);
            terminal::status(s, route, self.store);
            return Ok(false);
        }
        if line == "/coderscope" {
            crate::coderscope::browse(self.store, "")?;
            return Ok(true);
        }
        if matches!(line, "/model-info" | "/status" | "/help") {
            ui_println!(
                "{LABEL} · {}. /model changes the model; /usage and /compact require support from agy. Coder does not meter this session.",
                active.model
            );
            return Ok(true);
        }
        ensure!(
            active.revision == models::revision(&self.store.0),
            "Connection changed. Select a model again."
        );
        if let Some(model) = line.strip_prefix("/model ") {
            active.select(model.trim(), &self.control)?;
            return Ok(true);
        }
        if line.starts_with('/')
            && !matches!(line.split_whitespace().next(), Some("/usage" | "/compact"))
        {
            bail!("Not available in Antigravity. Use /model to switch back.");
        }
        ensure!(
            matches!(input.origin, terminal::Origin::Draft)
                && input.drops.is_empty()
                && !line.starts_with('!'),
            "Send text directly in the Antigravity chat."
        );
        let agent = active
            .agent
            .as_mut()
            .context("Antigravity disconnected. Reconnect in /model.")?;
        ensure!(
            self.control.cost_limit.is_none(),
            "Antigravity cannot enforce a Coder cost limit"
        );
        if let Err(error) = agent.prepare(&active.model) {
            active.agent = None;
            return Err(error);
        }
        if let Some(command) = input
            .prompt()
            .strip_prefix('/')
            .and_then(|s| s.split_whitespace().next())
        {
            ensure!(
                matches!(command, "usage" | "compact") && agent.supports(command),
                "Command not offered by Antigravity"
            );
        }
        self.control.begin();
        let result = agent.prompt(input.prompt(), &self.control);
        if result.is_err() {
            active.agent = None;
        }
        result?;
        Ok(true)
    }
}

impl Active {
    fn select(&mut self, model: &str, control: &crate::control::Control) -> Result<()> {
        let agent = self.agent.as_mut().context("Reconnect in /model.")?;
        control.begin();
        if let Err(error) = agent.select(model, control) {
            self.agent = None;
            return Err(error);
        }
        self.model = model.to_owned();
        ui_println!("{LABEL} · {model}");
        Ok(())
    }
}
