//! Drive interactive and print-mode conversations through the same session loop.

// Rust guideline compliant 2026-08-12

mod antigravity;
mod bash;
mod goal;
mod live;
mod rewind;
pub(crate) use live::{Live, supported as live_command};

use crate::{
    Cli, agent,
    auth::Store,
    config::Route,
    control::Control,
    git,
    history::{self, Record},
    mcp,
    oauth::OpenAi,
    session::{OpenMode, Refresh, RunOptions, Session},
    skills, transport,
};
use anyhow::{Context, Result, bail, ensure};
use reqwest::blocking::Client;
use serde_json::{Value, json};
use std::{
    env,
    io::{self, Read},
    os::unix::fs::DirBuilderExt,
    process::ExitCode,
    sync::atomic::Ordering,
};

struct Console<'a> {
    store: &'a Store,
    settings: Value,
    cli: Cli,
    client: &'a Client,
    oauth: &'a OpenAi<'a>,
    control: Control,
    hints: crate::hints::Hints,
    external: Option<antigravity::Active>,
    receipt: Option<&'static str>,
}

pub fn run(
    cli: Cli,
    store: &Store,
    settings: &Value,
    client: &Client,
    oauth: &OpenAi,
) -> Result<ExitCode> {
    std::fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(store.sessions()?)?;
    let project = env::current_dir()?.canonicalize()?;
    let mut first = (!cli.first.is_empty()).then(|| cli.first.join(" "));
    let control = Control::new(&cli)?;
    crate::terminal::preferences(settings);
    let prompt = match cli.prompt.as_deref() {
        Some(arg) if arg.trim() == "-" => {
            let mut text = String::new();
            io::stdin().read_to_string(&mut text)?;
            Some(text)
        }
        other => other.map(str::to_owned),
    };
    if prompt.as_ref().is_some_and(|s| s.trim().is_empty()) {
        return Ok(crate::startup_error(&cli, "Provide a task with -p"));
    }
    let previous = if let Some(id) = cli.resume.as_deref().filter(|id| !id.is_empty()) {
        match history::find(store, Some(id)) {
            Ok(previous) => previous,
            Err(e) if prompt.is_some() => return Ok(crate::startup_error(&cli, e)),
            Err(e) => return Err(e),
        }
    } else if cli.cont || cli.resume.is_some() {
        let latest = history::entries(store, false)?
            .into_iter()
            .find(|r| !crate::terminal::enabled() || r.interactive());
        if latest.is_none() {
            ui_eprintln!("No earlier session in this directory; starting a new one.");
            None
        } else if cli.cont || prompt.is_some() {
            latest
        } else if crate::terminal::enabled() {
            crate::terminal::picker(store, "")?;
            match control
                .line()
                .and_then(|line| line.strip_prefix("/resume ").map(str::to_owned))
            {
                Some(id) if !id.is_empty() => history::find(store, Some(&id))?,
                _ => None,
            }
        } else {
            history::list(store, false)?;
            ui_eprint!("Session ID or prefix (Enter for new): ");
            match control.line().filter(|s| !s.trim().is_empty()) {
                Some(id) => history::find(store, Some(id.trim()))?,
                None => None,
            }
        }
    } else {
        None
    };
    let resumed = previous.is_some();
    ensure!(
        !cli.fork || resumed,
        "Select a session to fork with --resume ID or -c"
    );
    ensure!(
        !cli.switch_provider || resumed,
        "Select a session with --resume ID or -c to switch providers"
    );
    let mut route = match previous.as_ref() {
        Some(_) if cli.switch_provider => Route::new(&cli, settings)?,
        Some(r) => {
            ensure!(
                cli.auth.is_none(),
                "A resumed session retains its authentication mode. Use --switch-provider to change it."
            );
            let ignored = [
                ("--provider", cli.provider.is_some()),
                ("--api-base", cli.api_base.is_some()),
                ("--api-key-env", cli.api_key_env.is_some()),
            ]
            .into_iter()
            .filter_map(|(flag, supplied)| supplied.then_some(flag))
            .collect::<Vec<_>>();
            if !ignored.is_empty() {
                ui_eprintln!(
                    "Ignored for a resumed session: {}. Use --switch-provider to change connections.",
                    ignored.join(", ")
                );
            }
            let mut route = r.route.clone();
            if let Some(model) = &cli.model {
                route.select_model(model);
            }
            if let Some(effort) = &cli.effort {
                route.effort.clone_from(effort);
            }
            route
        }
        None => Route::new(&cli, settings)?,
    };
    crate::program::check_profile(
        &cli,
        &route,
        previous.as_ref().map_or(settings, |r| &r.config),
    )?;
    if cli.effort.is_some() {
        let offered = crate::catalog::efforts(store, &route);
        if !offered.contains(&route.effort) {
            return Ok(crate::startup_error(
                &cli,
                if offered.is_empty() {
                    format!("Reasoning effort cannot be set for {}", route.model)
                } else {
                    format!(
                        "{} takes the reasoning effort {}",
                        route.model,
                        offered.join(", ")
                    )
                },
            ));
        }
    } else if (!resumed || cli.switch_provider || cli.model.is_some())
        && settings["benchmark"] != true
    {
        crate::catalog::fit(store, &mut route);
    }
    if cli.switch_provider {
        transport::check_credentials(store, &route)?;
    } else if prompt.is_some()
        && let Err(error) = transport::preflight(store, &route)
    {
        return Ok(crate::startup_error(&cli, error));
    }
    if let Some(branch) = &cli.worktree {
        let path = git::add(store, branch, cli.base.as_deref())?;
        ui_eprintln!("Worktree: {}", path.display());
        env::set_current_dir(path)?;
    }
    let mut setup_message = None;
    let refreshed;
    let settings = if crate::terminal::enabled() && !resumed {
        if cli.allow_bash && !crate::setup::trust(store)? {
            return Ok(ExitCode::SUCCESS);
        }
        if transport::preflight(store, &route).is_err() && !crate::antigravity::linked(store) {
            setup_message = Some(match crate::setup::sign_in(store, &route, "", true) {
                Ok(login) => {
                    if let Some((next, _)) = login.next {
                        route = next;
                    }
                    login.message
                }
                Err(e) => e.to_string(),
            });
        }
        refreshed = crate::config::settings(store)?;
        crate::program::check_profile(&cli, &route, &refreshed)?;
        &refreshed
    } else {
        settings
    };
    let mut record = match previous {
        Some(r) => {
            env::set_current_dir(&r.cwd).context("Cannot reopen the session directory")?;
            r
        }
        None => Record::new(&route, cli.allow_bash, project, "")?,
    };
    if !resumed {
        record.info["interactive"] = json!(prompt.is_none());
        if let Some(branch) = cli.worktree.as_ref() {
            record.info["worktree"] =
                json!({"branch":branch,"base":cli.base.as_deref().unwrap_or("HEAD")});
        }
    }
    if !resumed {
        record.config["max_turns"] = json!(
            cli.max_turns
                .map(|n| n.get())
                .or(prompt.as_ref().map(|_| 1000))
        );
    }
    if let Some(policy) = cli.context_policy {
        record.config["context_policy"] = json!(policy);
    }
    let mode = if cli.fork {
        OpenMode::Fork
    } else if resumed {
        OpenMode::Resume
    } else {
        OpenMode::New
    };
    let parent = cli.fork.then(|| crate::terminal::clean(&record.id));
    let mut session = Session::open(store, settings, record, mode, cli.json)?;
    if let Some(id) = parent {
        let message = format!("Forked {id} into {}", session.record.id);
        if prompt.is_some() {
            ui_eprintln!("{message}");
        } else {
            setup_message = Some(message);
        }
    }
    let mut driver = Console {
        store,
        settings: settings.clone(),
        client,
        oauth,
        control,
        hints: Default::default(),
        external: None,
        receipt: None,
        cli,
    };
    driver
        .control
        .configure(&driver.cli, &session.record.config)?;
    if prompt.is_some() {
        session.set_bash(driver.cli.allow_bash)?;
    }
    if driver.cli.switch_provider {
        session.change_connection(store, &mut route, settings)?;
    } else if resumed {
        session.apply_run_options(
            store,
            RunOptions {
                model: driver.cli.model.clone(),
                effort: driver.cli.effort.clone(),
            },
        )?;
        route = session.record.route.clone();
    }
    if let Some(prompt) = prompt {
        crate::hooks::start(&session, None);
        let prompt = prompt.trim();
        let expanded = if session.record.config["benchmark"] == true {
            prompt.to_owned()
        } else {
            skills::expand(store, session.project_sources(store)?.as_ref(), prompt)?
                .unwrap_or_else(|| prompt.to_owned())
        };
        let draft = (expanded != prompt).then(|| crate::terminal::Input::from(prompt.to_owned()));
        return match driver
            .turn(&mut session, &route, &expanded, draft.as_ref())?
            .answer
        {
            Ok(answer) => {
                if !driver.cli.json {
                    ui_println!("{answer}");
                }
                Ok(ExitCode::SUCCESS)
            }
            Err(e) if e.is::<agent::Refusal>() => {
                if !driver.cli.json {
                    ui_println!("{e}");
                }
                Ok(ExitCode::SUCCESS)
            }
            Err(e) if driver.control.cancelled.load(Ordering::Relaxed) => {
                ui_eprintln!("{e}");
                Ok(ExitCode::from(130))
            }
            Err(e) if driver.cli.json => {
                ui_eprintln!("{e:#}");
                Ok(ExitCode::FAILURE)
            }
            Err(e) => Err(e),
        };
    }
    let mut launch = true;
    'chat: loop {
        // A chat's saved shell grant cannot expand the graph's authority.
        // Do not revoke that grant merely because this invocation is tool-free.
        let enabled = if let Some(program) = &driver.cli.session_program {
            driver.control.set_bash(false);
            let selected = program.select_terminal(&session, launch)?;
            let enabled = selected.terminal_bound();
            driver.control.session_program = Some(selected);
            if driver.cli.no_bash {
                bash::resolve(store, &session, &driver.cli, launch)?;
            }
            enabled
        } else {
            bash::resolve(store, &session, &driver.cli, launch)?
        };
        driver.control.scope = None;
        crate::terminal::scope(None);
        session.set_bash(enabled)?;
        driver.control.allow_bash = enabled;
        driver.hints = Default::default();
        crate::hooks::start(&session, None);
        driver
            .control
            .configure(&driver.cli, &session.record.config)?;
        if crate::terminal::enabled() {
            crate::terminal::replay(
                &session,
                skills::menu(store, session.project_sources(store)?.as_ref())?,
                crate::config::settings(store)?["show_thinking"] == "full",
            );
        } else {
            ui_eprintln!(
                "Coder · {} · {} · {} · /help",
                route.model,
                route.effort,
                if session.record.agent {
                    "Bash enabled"
                } else {
                    "no tools"
                }
            );
            ui_eprintln!(
                "Session {} in {}",
                session.record.id,
                session.record.cwd.display()
            );
        }
        if let Some(goal) = &session.goal {
            ui_println!("{}", goal.summary());
            if matches!(
                goal.status,
                crate::goal::Status::Paused
                    | crate::goal::Status::Blocked
                    | crate::goal::Status::UsageLimited
            ) {
                ui_println!("Use /goal resume to continue.");
            }
        }
        if let Some(message) = setup_message.take() {
            ui_println!("{message}");
        }
        if launch
            && driver.cli.scope == Some(crate::coderscope::Mode::On)
            && let Err(error) = crate::coderscope::terminal::prepare(
                &driver.cli,
                &mut driver.control,
                &session,
                store,
            )
            .and_then(|request| request.open(store))
        {
            ui_eprintln!("Live Scope unavailable: {error}");
        }
        launch = false;
        let mut reload_required = false;
        loop {
            if let Some(active) = &driver.external {
                crate::terminal::antigravity_status(&session, &route, store, &active.model);
            } else {
                crate::terminal::status(&session, &route, store);
            }
            // Plain input has no composer frame: retain the pre-unlock
            // status across reclaim retries rather than trusting a reload.
            let mut was_complete = session
                .goal
                .as_ref()
                .is_some_and(|g| g.status == crate::goal::Status::Complete);
            let input = if let Some(text) = first.take() {
                crate::terminal::delivered(&text);
                crate::terminal::Input::from(text)
            } else {
                let before = session.idle()?;
                #[cfg(test)]
                agent::tool_cut::retarget::idle(&session);
                // The receipt switches the composer back to idle. It must
                // never advertise a finished turn while the lock is held.
                if let Some(status) = driver.receipt.take() {
                    crate::terminal::receipt(status);
                }
                let input = loop {
                    if !crate::terminal::enabled() {
                        ui_eprint!("coder> ");
                    }
                    let Some(input) = driver.control.line_with(|| {
                        if driver.external.is_none() {
                            driver.hints.poll(&mut session)
                        }
                    }) else {
                        break 'chat;
                    };
                    if matches!(input.local_text(), Some("/quit" | "/exit")) {
                        break 'chat;
                    }
                    #[cfg(test)]
                    agent::tool_cut::retarget::received(&input);
                    match session.reclaim() {
                        Ok(true) => break input,
                        _ if matches!(input.origin, crate::terminal::Origin::Context(_)) => {
                            ui_eprintln!(
                                "The session is unavailable. Command output was not shared."
                            );
                            continue;
                        }
                        Ok(false)
                            if matches!(input.origin, crate::terminal::Origin::GoalStop(_)) =>
                        {
                            ui_eprintln!(
                                "Session in use. Goal command dropped. Check /goal before submitting again."
                            );
                            continue;
                        }
                        Ok(false) => (),
                        Err(_) if crate::terminal::enabled() && !session.dir.0.try_exists()? => {
                            driver.external = None;
                            session = driver.new_session(
                                &session,
                                &route,
                                &driver.settings,
                                session.record.turn_limit(),
                            )?;
                            let message = if matches!(
                                input.origin,
                                crate::terminal::Origin::GoalStop(_)
                            ) {
                                "The previous session was removed. Goal command dropped."
                            } else if input.model_choice.is_some() {
                                "The previous session was removed. New chat: choose a model with Alt+P."
                            } else {
                                crate::terminal::restore(input);
                                "The previous session was removed. Your draft is in a new session."
                            };
                            setup_message = Some(message.into());
                            continue 'chat;
                        }
                        Err(e) => return Err(e),
                    }
                    // Restoring a picker row as text loses its connection and can
                    // merge the command with an unrelated draft. Ask for a new pick.
                    if input.model_choice.is_some() {
                        ui_eprintln!(
                            "Session already in use. Reopen /model with Alt+P when the turn ends."
                        );
                        continue;
                    }
                    crate::terminal::restore(input);
                    ui_eprintln!(
                        "Session already in use by another process. Wait for its turn to finish and submit again."
                    );
                };
                let before = (!reload_required).then_some(before);
                let refresh = session.refresh(store, &driver.settings, before)?;
                #[cfg(test)]
                agent::tool_cut::retarget::refreshed(&session, &refresh);
                // A rejected file must never become the new baseline. Keep
                // the editor open for local help and a repair.
                reload_required = matches!(refresh, Refresh::InvalidConfig(_));
                if let Refresh::InvalidConfig(error) = refresh {
                    ui_eprintln!("Cannot reload session: {error:#}");
                    if input.local_text() != Some("/help") {
                        if matches!(input.origin, crate::terminal::Origin::GoalStop(_)) {
                            ui_eprintln!(
                                "Goal command dropped. Check /goal after fixing the configuration."
                            );
                        } else if input.model_choice.is_some() {
                            ui_eprintln!("Fix the configuration, then choose a model with Alt+P.");
                        } else if !matches!(input.origin, crate::terminal::Origin::Context(_)) {
                            crate::terminal::restore(input);
                        }
                        continue;
                    }
                } else if matches!(refresh, Refresh::Reloaded) {
                    // Even a completed goal can have been replaced since the
                    // previous prompt. Reload is not approval for a paid edit.
                    was_complete = false;
                    driver.hints = Default::default();
                    route = session.record.route.clone();
                    driver
                        .control
                        .configure(&driver.cli, &session.record.config)?;
                    if crate::terminal::enabled() && driver.external.is_none() {
                        crate::terminal::replay(
                            &session,
                            skills::menu(store, session.project_sources(store)?.as_ref())?,
                            crate::config::settings(store)?["show_thinking"] == "full",
                        );
                        crate::terminal::status(&session, &route, store);
                        if !matches!(
                            input.origin,
                            crate::terminal::Origin::Context(_)
                                | crate::terminal::Origin::GoalStop(_)
                        ) {
                            crate::terminal::delivered(&input.text);
                        }
                    }
                }
                input
            };
            // Busy commands cross an unlock. Only consume on the original
            // parked run, after reclaim, refresh and any controller changes.
            if let crate::terminal::Origin::GoalStop(request) = &input.origin
                && (driver.external.is_some()
                    || input.model_choice.is_some()
                    || !session
                        .goal
                        .as_mut()
                        .is_some_and(|goal| goal.accept_stop(request, input.local_text())))
            {
                ui_eprintln!("Goal changed or no longer current. Check /goal and submit again.");
                continue;
            }
            match driver.external(&session, &route, &input) {
                Ok(true) => continue,
                Ok(false) => (),
                Err(error) => {
                    ui_eprintln!("Antigravity: {error}");
                    continue;
                }
            }
            if let crate::terminal::Origin::Context(id) = input.origin {
                if id == session.record.id
                    && driver.control.allow_bash
                    && crate::program::check_session(&driver.control, &route, &session).is_ok()
                {
                    session.shell_context(&route, &input.text)?;
                } else {
                    ui_eprintln!("The session changed. Command output was not shared.");
                }
                continue;
            }
            let line = input.text.trim_end();
            driver.hints.dismiss(line);
            if line.is_empty() {
                continue;
            }
            if let Some(line) = input.local_text() {
                if matches!(line, "/quit" | "/exit") {
                    break 'chat;
                }
                if line.starts_with('!') {
                    driver.control.begin();
                    if let Some(text) = crate::shell::manual(line, session.path(), &driver.control)
                    {
                        session.shell_context(&route, &text)?;
                    }
                    continue;
                }
                if is_command(line) {
                    match driver.slash(
                        &mut session,
                        &mut route,
                        &input,
                        &mut setup_message,
                        was_complete,
                    ) {
                        Ok(true) => break,
                        Err(e)
                            if session.requires_reopen()
                                || e.is::<RecoveryRequired>()
                                || e.is::<crate::session::SwitchFailed>() =>
                        {
                            return Err(e);
                        }
                        Ok(false) => continue,
                        Err(e) => {
                            let cmd = line.split_whitespace().next().unwrap_or("");
                            ui_eprintln!("{cmd} failed, {e:#}");
                            continue;
                        }
                    }
                }
            }
            if let Err(error) = transport::preflight(store, &route) {
                if crate::terminal::enabled() {
                    crate::terminal::restore(input);
                    match driver.login(&mut session, &mut route, Some(""), &mut setup_message, true)
                    {
                        Ok(true) => break,
                        Err(e) if e.is::<crate::session::SwitchFailed>() => return Err(e),
                        Ok(false) => (),
                        Err(e) => ui_eprintln!("{e:#}"),
                    }
                } else {
                    ui_eprintln!("{error:#}");
                }
                continue;
            }
            let line = input.expanded.as_deref().unwrap_or(line);
            if let Err(error) = driver
                .turn(&mut session, &route, line, Some(&input))
                .and_then(|turn| turn.answer)
            {
                if session.requires_reopen() || error.is::<RecoveryRequired>() {
                    return Err(error);
                }
                // The TUI receipt already displays a bare interruption. Keep
                // any additional diagnostics, and never hide plain-mode errors.
                let message = format!("{error:#}");
                if !crate::terminal::enabled()
                    || driver.receipt != Some("interrupted")
                    || message != "Interrupted"
                {
                    ui_eprintln!("{message}");
                }
            }
        }
    }
    drop(driver);
    if !session.items.is_empty() {
        ui_eprintln!("Session saved · {}", session.meter.session_usage());
        ui_eprintln!("Resume with coder --resume {}", session.record.id);
    }
    Ok(ExitCode::SUCCESS)
}

pub(crate) fn is_command(line: &str) -> bool {
    line.split(char::is_whitespace)
        .next()
        .and_then(|s| s.strip_prefix('/'))
        .is_some_and(|cmd| {
            !cmd.is_empty()
                && cmd.bytes().all(|c| {
                    c.is_ascii_lowercase() || c.is_ascii_digit() || matches!(c, b'-' | b'_')
                })
        })
}

#[derive(Debug)]
struct RecoveryRequired;

impl std::fmt::Display for RecoveryRequired {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(
            "Could not safely finish this turn. Reopen the session to recover before continuing.",
        )
    }
}

// Once logged, a failed model call already has its final JSON result.
struct LoggedTurn {
    answer: Result<String>,
}

impl Console<'_> {
    fn turn(
        &mut self,
        s: &mut Session,
        route: &Route,
        prompt: &str,
        input: Option<&crate::terminal::Input>,
    ) -> Result<LoggedTurn> {
        crate::program::check_session(&self.control, route, s)?;
        // A new prompt resets the step budget, never the spending limit.
        // Check before recording the prompt or creating a rewind checkpoint.
        if let Err(error) = agent::check_cost(s, &self.control) {
            if let Some(input) = input.filter(|_| crate::terminal::enabled()) {
                let count = match &input.origin {
                    crate::terminal::Origin::Followup(lines) => lines.len(),
                    _ => 1,
                };
                crate::terminal::restore(input.clone());
                return Err(error.context(format!("Not sent · {count} back in the input")));
            }
            return Err(error);
        }
        let started = std::time::Instant::now();
        if !crate::terminal::enabled() && !self.control.json {
            use crate::reasoning::Print;
            self.control.print_summaries = if !self.control.interactive {
                Print::Titles
            } else if crate::config::settings(self.store)?["show_thinking"] == "full" {
                Print::Full
            } else {
                Print::Hidden
            };
        }
        self.control.begin();
        self.receipt = Some("error");
        let first_exchange = s.items.is_empty() && s.record.title.is_empty();
        s.user(
            self.store,
            &self.settings,
            route,
            prompt,
            input
                .filter(|_| self.control.interactive)
                .and_then(crate::terminal::Input::attachments),
            match input {
                Some(crate::terminal::Input {
                    origin: crate::terminal::Origin::Followup(lines),
                    ..
                }) => crate::session::Delivery::Followup(lines),
                Some(draft) if draft.local_text().is_some_and(is_command) => {
                    crate::session::Delivery::Command(&draft.text)
                }
                _ => crate::session::Delivery::Turn,
            },
        )?;
        #[cfg(test)]
        agent::submitted(s, prompt);
        let position = s
            .dir
            .read::<Vec<Value>>("messages.json", vec![])?
            .len()
            .saturating_sub(1);
        if s.record.agent
            && let Err(e) = s.checkpoints.begin(&s.dir)
        {
            ui_eprintln!("Snapshots unavailable: {e:#}");
        }
        // A slash command can switch sessions without restarting the process.
        let limit = self
            .cli
            .max_turns
            .map(|n| n.get())
            .or_else(|| s.record.turn_limit())
            .unwrap_or(if self.control.interactive {
                // Includes goal runs. Users bound those with --budget,
                // --max-cost-usd or --max-turns.
                u32::MAX
            } else {
                1000
            });
        if self.control.interactive
            && self.cli.session_program.is_some()
            && crate::terminal::enabled()
        {
            // A weak, chat-local handle lets the screen opt in during an HTTP
            // wait. Preparing it does not open a viewer or transmit anything.
            crate::terminal::scope(
                crate::coderscope::terminal::prepare(&self.cli, &mut self.control, s, self.store)
                    .ok(),
            );
        }
        let result = crate::program::run_turn(
            self.store,
            &self.settings,
            route,
            self.oauth,
            s,
            limit,
            &self.control,
        );
        if let Err(e) = s.checkpoints.end(&s.dir, position) {
            ui_eprintln!("Could not save file changes: {e:#}");
        }
        if result.is_ok() && s.requires_reopen() {
            bail!("The turn did not finish saving. Reopen the session to recover.");
        }
        let (status, summary) = match &result {
            Ok(text) if !self.control.interactive && s.resumed => ("replied", text.clone()),
            Ok(text) => ("done", text.clone()),
            Err(e) => {
                let status = if self.control.cancelled.load(Ordering::Relaxed) {
                    "interrupted"
                } else {
                    agent::stop_status(e)
                };
                #[cfg(test)]
                agent::tool_cut::returned::before_stop(e, &self.control, status);
                // Stopping can save an interruption note. Merge a published
                // reply before that save or any change to its owning goal.
                if let Err(recovery) = s.recover_returned(self.store, &self.settings) {
                    crate::terminal::finish_thought(false);
                    self.control.reset_stream();
                    return Err(result
                        .expect_err("failed turn")
                        .context(recovery)
                        .context(RecoveryRequired));
                }
                s.stopped(route, &self.control, status)?;
                (status, e.to_string())
            }
        };
        crate::hooks::finish(s, status, started, None);
        s.result(status, &summary, self.control.interactive)?;
        s.log(json!({"type":"result","status":status,"summary":summary,"session":s.record.id,"model":route.model,"usage":s.meter.meta()}))?;
        if self.control.interactive
            && status != "context_full"
            && let Some(warning) = s.meter.context_warning()
        {
            ui_eprintln!("{warning}");
        }
        self.receipt = Some(status);
        if crate::terminal::enabled()
            && self.control.cost_limit.is_none()
            && !s.goal.as_ref().is_some_and(|g| g.active() || g.ended())
            && let (Some(input), Ok(answer)) = (input, &result)
        {
            self.hints
                .complete(self.store, self.client, s, first_exchange, input, answer);
        }
        Ok(LoggedTurn { answer: result })
    }

    fn login(
        &mut self,
        s: &mut Session,
        route: &mut Route,
        service: Option<&str>,
        notice: &mut Option<String>,
        draft: bool,
    ) -> Result<bool> {
        let empty = Self::fresh(s)?;
        let login = match service {
            Some(args) => crate::setup::sign_in(self.store, route, args, empty)?,
            None => crate::setup::provider(self.store, route, empty)?,
        };
        self.apply_connection(s, route, notice, login, draft)
    }

    fn fresh(s: &Session) -> Result<bool> {
        Ok(!s.resumed
            && s.items.is_empty()
            && s.record.title.is_empty()
            && !s.dir.0.join("messages.json").try_exists()?)
    }

    fn apply_connection(
        &mut self,
        s: &mut Session,
        route: &mut Route,
        notice: &mut Option<String>,
        mut login: crate::setup::SignIn,
        draft: bool,
    ) -> Result<bool> {
        if draft && (login.next.is_some() || transport::preflight(self.store, route).is_ok()) {
            login
                .message
                .push_str(" Your message is back in the input. Enter sends it.");
        }
        if let Some((mut next, settings)) = login.next {
            let home = crate::config::settings(self.store)?;
            crate::program::check_profile(&self.cli, &next, &s.record.config)?;
            s.change_connection(self.store, &mut next, &settings)?;
            self.settings = home;
            *route = next;
            // Re-enter the selection loop to resolve Bash for the new identity.
            *notice = Some(login.message);
            return Ok(true);
        }
        ui_println!("{}", login.message);
        Ok(false)
    }

    fn new_session(
        &self,
        s: &Session,
        next: &Route,
        settings: &Value,
        limit: Option<u32>,
    ) -> Result<Session> {
        crate::program::check_profile(&self.cli, next, settings)?;
        let mut record = Record::new(next, false, s.record.project.clone(), "")?;
        record.info["interactive"] = json!(true);
        record.info["worktree"] = s.record.info["worktree"].clone();
        if s.no_project() {
            record.info["project"] = Value::Null;
        }
        record.config["max_turns"] = json!(limit);
        record.config["project_instructions"] = s.record.config["project_instructions"].clone();
        Session::open(self.store, settings, record, OpenMode::New, false)
    }

    fn slash(
        &mut self,
        s: &mut Session,
        route: &mut Route,
        input: &crate::terminal::Input,
        notice: &mut Option<String>,
        was_complete: bool,
    ) -> Result<bool> {
        let line = input.text.trim_end();
        let (cmd, args) = line.split_once(char::is_whitespace).unwrap_or((line, ""));
        let args = args.trim();
        if cmd == "/goal" {
            self.goal(
                s,
                route,
                input,
                args,
                was_complete
                    && (!crate::terminal::enabled()
                        || input.goal_complete.as_ref().is_some_and(|token| {
                            s.goal.as_ref().and_then(crate::goal::Goal::completion) == Some(token)
                        })),
            )?;
            return Ok(false);
        }
        if cmd == "/model-info" && args.is_empty() {
            let client = Client::builder()
                .redirect(reqwest::redirect::Policy::none())
                .timeout(std::time::Duration::from_secs(8))
                .build()?;
            match crate::agent::discover_models(self.store, route, &OpenAi::new(&client)) {
                Ok(rows) if !rows.iter().any(|(id, _)| id == &route.model) => {
                    ui_println!("Current ID absent from this listing · access unconfirmed")
                }
                Err(_) => ui_println!("Provider lookup unavailable · showing local evidence"),
                Ok(_) => (),
            }
            s.refresh_profile(self.store, route)?;
        }
        if cmd == "/coderscope"
            && (args == "live"
                || args.is_empty()
                    && self.cli.session_program.is_some()
                    && self.cli.scope != Some(crate::coderscope::Mode::Off)
                    && crate::terminal::enabled())
        {
            crate::coderscope::terminal::prepare(&self.cli, &mut self.control, s, self.store)?
                .open(self.store)?;
            return Ok(false);
        }
        if live_command(cmd) && (cmd != "/help" || crate::terminal::enabled()) {
            Live::new(s).run(self.store, route, cmd, args)?;
            return Ok(false);
        }
        match cmd {
            "/tools" => {
                ensure!(args.is_empty(), "Use /tools to choose Bash access.");
                if let Some(program) = &self.control.session_program {
                    ensure!(
                        program.terminal_bound(),
                        "Sigil sessions do not allow tools"
                    );
                    crate::program::check_session(&self.control, route, s)?;
                }
                bash::tools(self.store, s, &mut self.control, self.cli.no_bash)?;
            }
            "/login" if crate::terminal::enabled() => {
                return self.login(s, route, Some(args), notice, false);
            }
            "/provider" if crate::terminal::enabled() => {
                ensure!(
                    args.is_empty(),
                    "Use /provider to select a saved connection."
                );
                return self.login(s, route, None, notice, false);
            }
            "/logout" if crate::terminal::enabled() => {
                crate::setup::sign_out(self.store, self.oauth, route, args)?;
            }
            "/help" => ui_println!(
                "/new /resume ID /fork /rewind [NUMBER] /sessions /coderscope /goal [OBJECTIVE|edit|pause|resume|clear] /rename TITLE /export FILE /quit\n/model NAME /model-info /effort LEVEL /usage /status /context /compact\n/skills /mcp [SERVER] /init /review /git /diff [all] [PATH] /undo /worktree /theme [auto|dark|light]"
            ),
            "/sessions" => history::list(self.store, true)?,
            "/resume" if args.is_empty() && crate::terminal::enabled() => {
                crate::terminal::picker(self.store, &s.record.id)?;
            }
            "/resume" if args.is_empty() => history::list(self.store, false)?,
            "/resume" => {
                let record =
                    history::find(self.store, Some(args))?.context("No matching session")?;
                crate::program::check_profile(&self.cli, &record.route, &record.config)?;
                let next =
                    Session::open(self.store, &self.settings, record, OpenMode::Resume, false)?;
                env::set_current_dir(&next.record.cwd)?;
                *route = next.record.route.clone();
                *s = next;
                return Ok(true);
            }
            "/fork" | "/branch" => {
                if s.items.is_empty() {
                    ui_println!("Nothing to fork yet. Send a message first.");
                    return Ok(false);
                }
                let parent = crate::terminal::clean(&s.record.id);
                let next = s.fork(self.store, &self.settings, false)?;
                *notice = Some(format!(
                    "Forked into {}. Return with coder --resume {parent}.",
                    next.record.id
                ));
                *route = next.record.route.clone();
                *s = next;
                return Ok(true);
            }
            "/new" | "/clear" => {
                let settings = crate::config::settings(self.store)?;
                let mut next = Route::new(&self.cli, &settings)?;
                crate::catalog::fit(self.store, &mut next);
                *s = self.new_session(s, &next, &settings, self.cli.max_turns.map(|n| n.get()))?;
                self.settings = settings;
                *route = next;
                *notice = Some(format!("New session {}", s.record.id));
                return Ok(true);
            }
            "/rewind" => self.rewind(s, args)?,
            "/rename" => {
                history::rename(&s.dir, args, None)?;
                s.record.title = args.into();
                ui_println!("Renamed to {}", crate::terminal::clean(args));
            }
            "/export" if crate::terminal::enabled() => {
                let path = if args.is_empty() {
                    format!("coder-{}.html", s.record.id)
                } else {
                    args.to_owned()
                };
                history::export(&s.dir, Some(std::path::Path::new(&path)))?;
                ui_println!("Saved {path}");
            }
            "/export" => history::export(
                &s.dir,
                (!args.is_empty()).then_some(std::path::Path::new(args)),
            )?,
            "/model" | "/effort" => {
                let offered =
                    (cmd == "/effort").then(|| crate::catalog::efforts(self.store, route));
                if offered.as_ref().is_some_and(Vec::is_empty) {
                    ui_println!("The reasoning effort of {} cannot be set.", route.model);
                    return Ok(false);
                }
                if !args.is_empty() {
                    if let Some(levels) = &offered {
                        let level = levels
                            .iter()
                            .find(|&level| {
                                args == level || args == crate::catalog::effort_label(level, levels)
                            })
                            .with_context(|| {
                                let choices = levels
                                    .iter()
                                    .map(|l| crate::catalog::effort_label(l, levels))
                                    .collect::<Vec<_>>()
                                    .join(", ");
                                format!("Unsupported reasoning effort. Available levels: {choices}")
                            })?;
                        s.change_effort(level)?;
                        route.effort.clone_from(level);
                    } else {
                        let mut next = route.clone();
                        let name = if let Some(choice) = &input.model_choice {
                            let crate::setup::models::Choice::Native { target, model } = choice
                            else {
                                bail!("Select an Antigravity model again")
                            };
                            ensure!(model == args, "Model selection changed");
                            target.validate(self.store, route)?;
                            if !target.current() {
                                let login =
                                    target.switch(model, self.store, route, Self::fresh(s)?)?;
                                return self.apply_connection(s, route, notice, login, false);
                            }
                            model.clone()
                        } else if crate::terminal::enabled() {
                            let Some(name) = crate::terminal::dialog::model(args, &route.model)
                            else {
                                return Ok(false);
                            };
                            name
                        } else {
                            args.to_owned()
                        };
                        next.select_model(&name);
                        crate::program::check_profile(&self.cli, &next, &s.record.config)?;
                        s.change_model(self.store, &mut next)?;
                        *route = next;
                    }
                    if cmd == "/model" && self.cli.model.is_some() {
                        self.cli.model = Some(route.model.clone());
                    }
                    if self.cli.effort.is_some() {
                        self.cli.effort = Some(route.effort.clone());
                    }
                    route.save_preference(
                        self.store,
                        &s.record.config["connection_id"],
                        cmd == "/model",
                    )?;
                }
                if let Some(levels) = offered {
                    ui_println!(
                        "Reasoning effort: {}",
                        crate::catalog::effort_label(&route.effort, &levels)
                    );
                } else {
                    ui_println!("{} · {}", route.model, route.effort);
                }
            }
            "/context" if crate::terminal::enabled() => {
                crate::terminal::editor(s.dir.0.join("transcript.json"))
            }
            "/context" => ui_println!("{}", s.dir.0.join("transcript.json").display()),
            "/compact" => {
                crate::program::check_session(&self.control, route, s)?;
                self.control.begin();
                s.prepare(route)?;
                let mut http =
                    transport::Transport::new(self.store, route, self.oauth, Some(&self.control))?;
                http.configure_session(s)?;
                let changed = if let Some(program) = &self.control.session_program {
                    program.compact(http, s, &self.control)?
                } else {
                    let tools = if s.record.agent {
                        vec![crate::shell::spec()]
                    } else {
                        vec![]
                    };
                    crate::compaction::compact(&mut http, s, &self.control, &tools, Some("manual"))?
                };
                if !changed {
                    ui_println!("No older messages outside the recent context budget.");
                }
            }
            "/mcp" => {
                let settings = crate::config::settings(self.store)?;
                let servers = mcp::servers(&settings);
                let selected;
                let name = if args.is_empty() {
                    if servers.is_empty() || !crate::terminal::enabled() {
                        mcp::list(&settings);
                        return Ok(false);
                    }
                    let _questions = crate::terminal::dialog::Questions;
                    let choices = servers
                        .iter()
                        .map(|(name, spec)| {
                            (name.to_string(), format!("{name}  {}", mcp::describe(spec)))
                        })
                        .collect();
                    let Some(choice) = crate::terminal::dialog::select(
                        "MCP servers",
                        "Enter asks the selected server for its tools.",
                        choices,
                        true,
                    ) else {
                        return Ok(false);
                    };
                    selected = choice;
                    selected.as_str()
                } else {
                    ensure!(
                        servers.contains_key(args),
                        "Unknown MCP server {args}. Available servers: {}",
                        servers.keys().copied().collect::<Vec<_>>().join(", ")
                    );
                    args
                };
                mcp::tools(
                    &settings,
                    self.client,
                    name,
                    None,
                    false,
                    std::time::Duration::from_secs(120),
                )?;
            }
            "/git" => match args {
                "" | "status" => git::run(git::Action::Status)?,
                "diff" | "diff --staged" => git::run(git::Action::Diff {
                    staged: args.ends_with("--staged"),
                })?,
                _ => bail!("Use /git status, /git diff or /git diff --staged"),
            },
            "/worktree" => git::worktree(self.store, git::Worktree::List)?,
            // The full-screen composer handles /voice itself.
            "/voice" => {
                bail!("Voice input needs the full-screen terminal. Run coder without --plain.")
            }
            "/undo" => rewind::undo(s, args)?,
            _ => {
                if let Some(task) =
                    skills::expand(self.store, s.project_sources(self.store)?.as_ref(), line)?
                {
                    if let Err(error) = transport::preflight(self.store, route) {
                        if !crate::terminal::enabled() {
                            return Err(error);
                        }
                        crate::terminal::restore(input.clone());
                        return self.login(s, route, Some(""), notice, true);
                    }
                    self.turn(s, route, &task, Some(input))?.answer?;
                } else if crate::terminal::enabled() {
                    crate::terminal::correct(line);
                } else {
                    bail!(
                        "Unknown command {cmd}. See /help. Add a space at the start to send it as text."
                    );
                }
            }
        }
        Ok(false)
    }
}
