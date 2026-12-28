//! Commands that can run from the latest session summary during inference.

// Rust guideline compliant 2026-08-12

use crate::{auth::Store, config::Route, mcp, session::Session, skills, snapshots, transport};
use anyhow::{Result, bail, ensure};
use serde_json::json;

pub(crate) fn supported(cmd: &str) -> bool {
    matches!(
        cmd,
        "/theme"
            | "/thinking"
            | "/vim"
            | "/mouse"
            | "/skills"
            | "/diff"
            | "/usage"
            | "/model-info"
            | "/coderscope"
            | "/goal"
            | "/status"
            | "/help"
    )
}

pub(crate) struct Live {
    dir: Store,
    no_project: bool,
    pub(crate) project_instructions: bool,
    calls: u64,
    tools: u64,
    edits: u64,
    context: String,
    tokens: String,
    usage: String,
    model_info: String,
    pub(crate) goal: Option<crate::goal::Goal>,
}

impl Live {
    pub(crate) fn new(session: &Session) -> Self {
        Self {
            dir: Store(session.dir.0.clone()),
            goal: session.goal.clone(),
            no_project: session.no_project(),
            project_instructions: session.record.config["project_instructions"] == true,
            calls: session.meter.calls(),
            tools: session.extra["tool_calls"].as_u64().unwrap_or(0),
            edits: session.transcript_edits(),
            context: session.meter.context_status(session.context_estimate),
            tokens: session.meter.token_status(true),
            usage: session.meter.economics_report(),
            model_info: session
                .meter
                .model_info(&session.record.route, &session.record.config),
        }
    }

    pub(crate) fn run(&self, store: &Store, route: &Route, cmd: &str, args: &str) -> Result<()> {
        match cmd {
            "/theme" | "/thinking" | "/vim" | "/mouse" => {
                let _guard = store.lock("config.lock")?;
                let mut settings = crate::config::settings_for_update(store)?;
                let (key, value) = match cmd {
                    "/theme" => {
                        ensure!(
                            matches!(args, "auto" | "light" | "dark"),
                            "Use /theme dark, /theme light or /theme auto"
                        );
                        ("theme", json!(args))
                    }
                    "/thinking" => {
                        ensure!(
                            matches!(args, "titles" | "full" | "off"),
                            "Use /thinking titles, full or off"
                        );
                        ("show_thinking", json!(args))
                    }
                    _ => {
                        let vim = cmd == "/vim";
                        let current = if vim {
                            settings["editor_mode"] == "vim"
                        } else {
                            settings["mouse"] != false
                        };
                        let on = match args {
                            "on" => true,
                            "off" => false,
                            "" => !current,
                            _ => bail!("Use {cmd} on or off"),
                        };
                        if vim {
                            ("editor_mode", json!(if on { "vim" } else { "emacs" }))
                        } else {
                            ("mouse", json!(on))
                        }
                    }
                };
                settings[key] = value.clone();
                store.write("config.json", &serde_json::to_vec_pretty(&settings)?)?;
                crate::terminal::preferences(&settings);
                ui_println!(
                    "{} · {}",
                    cmd.trim_start_matches('/'),
                    value
                        .as_str()
                        .map_or_else(|| value.to_string(), str::to_owned)
                );
            }
            "/help" if crate::terminal::enabled() => crate::terminal::help(),
            "/model-info" => {
                ensure!(
                    matches!(args, "" | "--offline"),
                    "Use /model-info [--offline] for the current model"
                );
                ui_println!(
                    "Model  {} · {} · {}",
                    crate::terminal::clean(&route.model),
                    route.effort,
                    route.provider
                );
                ui_println!("Connection  {}", transport::credential_label(store, route));
                ui_println!("Context  {}", self.context);
                ui_println!("{}", self.model_info);
                let options = crate::catalog::effort::options(store, route);
                let choices = if options.levels.is_empty() {
                    "not configurable".into()
                } else {
                    options.levels.join(" · ")
                };
                if options.source == crate::catalog::effort::Source::Provider {
                    ui_println!("Provider efforts  {choices}");
                }
                ui_println!("Coder efforts  {choices} ({})", options.label());
            }
            "/goal" if matches!(args, "" | "status") => super::goal::show(self.goal.as_ref()),
            "/goal" => bail!("Use /goal pause or Esc before changing the goal"),
            "/coderscope" => crate::coderscope::browse(store, args)?,
            "/status" => {
                let settings = crate::config::settings(store)?;
                ui_println!(
                    "Model  {} · {} · {}",
                    route.model,
                    route.effort,
                    route.provider
                );
                ui_println!("Account  {}", transport::credential_label(store, route));
                crate::credentials(store, &settings, route)?;
                ui_println!("Context  {}", self.context);

                ui_println!(
                    "This session  model calls {} · tool calls {} · context edits {}",
                    self.calls,
                    self.tools,
                    self.edits
                );
                ui_println!("Tokens  {}", self.tokens);
                let servers = mcp::servers(&settings).len();
                let skills = skills::count(
                    store,
                    crate::project::Project::permitted(store, self.project_instructions)?.as_ref(),
                )?;
                let plural = |n| if n == 1 { "" } else { "s" };
                ui_println!(
                    "Extras  {servers} MCP server{} (/mcp) · {skills} skill{} (/skills)",
                    plural(servers),
                    plural(skills)
                );
                ui_println!("Session  {}", self.dir.0.display());
            }
            "/usage" => {
                ui_println!("{}", self.usage);
                if transport::uses_plan(store, route) {
                    ui_println!("Your ChatGPT plan's usage: https://chatgpt.com/settings/usage");
                }
            }
            "/skills" if self.no_project => skills::show(store, None)?,
            "/skills" => skills::list(
                store,
                crate::project::Project::permitted(store, self.project_instructions)?.as_ref(),
            )?,
            "/diff" => snapshots::diff(&self.dir, args)?,
            _ => bail!("Command {cmd} must wait for the turn to finish"),
        }
        Ok(())
    }
}
