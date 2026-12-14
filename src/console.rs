//! Drive interactive and print-mode conversations through the same session loop.

// Rust guideline compliant 2026-08-12

use crate::{
    Cli, agent,
    auth::Store,
    config::Route,
    control::Control,
    git,
    history::{self, Record},
    mcp,
    oauth::OpenAi,
    session::Session,
    skills, snapshots, transport,
};
use anyhow::{Context, Result, bail, ensure};
use reqwest::blocking::Client;
use serde_json::{Value, json};
use std::{
    env,
    io::{self, Read},
    process::ExitCode,
    sync::atomic::Ordering,
};

struct Console<'a> {
    store: &'a Store,
    settings: &'a Value,
    client: &'a Client,
    oauth: &'a OpenAi<'a>,
    control: Control,
    limit: u32,
}

pub fn run(
    cli: Cli,
    store: &Store,
    settings: &Value,
    client: &Client,
    oauth: &OpenAi,
) -> Result<ExitCode> {
    let project = env::current_dir()?.canonicalize()?;
    let mut first = (!cli.first.is_empty()).then(|| cli.first.join(" "));
    let control = Control::new(&cli)?;
    crate::terminal::preferences(settings);
    let previous = if cli.resume.as_deref() == Some("") {
        ensure!(cli.prompt.is_none(), "Use -c or --resume ID with -p");
        if history::entries(store, true)?
            .iter()
            .all(|r| r.title.is_empty())
        {
            ui_eprintln!("No saved sessions. Starting a new chat.");
            None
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
    } else if cli.cont || cli.resume.is_some() {
        history::find(store, cli.resume.as_deref())?
    } else {
        None
    };
    let resumed = previous.is_some();
    ensure!(
        !cli.fork || resumed,
        "Select a session to fork with --resume ID or -c"
    );
    let mut route = match previous.as_ref() {
        Some(r) => {
            ensure!(
                cli.api_base.is_none()
                    && cli.api_key_env.is_none()
                    && cli.provider.is_none()
                    && cli.auth.is_none(),
                "A resumed session retains its provider and credentials"
            );
            let mut route = r.route.clone();
            if let Some(model) = &cli.model {
                route.model.clone_from(model);
            }
            if let Some(effort) = &cli.effort {
                route.effort.clone_from(effort);
            }
            route
        }
        None => Route::new(&cli, settings)?,
    };
    if cli.effort.is_some() {
        let offered = crate::catalog::efforts(store, &route);
        if !offered.contains(&route.effort.as_str()) {
            ui_eprintln!(
                "{} · {}",
                route.model,
                if offered.is_empty() {
                    "Reasoning effort cannot be set".into()
                } else {
                    format!("Available reasoning levels: {}", offered.join(", "))
                }
            );
            return Ok(ExitCode::from(2));
        }
    } else if !resumed || cli.model.is_some() {
        crate::catalog::fit(store, &mut route);
    }
    let prompt = match cli.prompt.as_deref() {
        Some("-") => {
            let mut text = String::new();
            io::stdin().read_to_string(&mut text)?;
            Some(text)
        }
        other => other.map(str::to_owned),
    };
    if prompt.as_ref().is_some_and(|s| s.trim().is_empty()) {
        ui_eprintln!("Provide a task with -p");
        return Ok(ExitCode::from(2));
    }
    if prompt.is_some()
        && let Err(error) = transport::preflight(store, &route)
    {
        ui_eprintln!("{error}");
        return Ok(ExitCode::from(2));
    }
    let mut driver = Console {
        store,
        settings,
        client,
        oauth,
        control,
        limit: cli.max_turns.get(),
    };
    if let Some(branch) = &cli.worktree {
        let path = git::add(store, branch, cli.base.as_deref())?;
        ui_eprintln!("Worktree: {}", path.display());
        env::set_current_dir(path)?;
    }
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
    let mut session = Session::open(store, settings, record, resumed, cli.json && !cli.fork)?;
    if cli.fork {
        session = session.fork(store, settings, cli.json)?;
    }
    driver.control.configure(&cli, &session.record.config)?;
    session.set_bash(cli.allow_bash)?;
    if session.record.route.model != route.model {
        session.change_model(store, &mut route, cli.effort.is_some());
    }
    if let Some(prompt) = prompt {
        crate::hooks::start(&session);
        let expanded = skills::expand(store, settings, &prompt)?.unwrap_or(prompt);
        return match driver.turn(&mut session, &route, &expanded, None) {
            Ok(answer) => {
                if !cli.json {
                    ui_println!("{answer}");
                }
                Ok(ExitCode::SUCCESS)
            }
            Err(e) if e.is::<agent::Refusal>() => {
                if !cli.json {
                    ui_println!("{e}");
                }
                Ok(ExitCode::SUCCESS)
            }
            Err(e) if driver.control.cancelled.load(Ordering::Relaxed) => {
                ui_eprintln!("{e}");
                Ok(ExitCode::from(130))
            }
            Err(e) => Err(e),
        };
    }
    'chat: loop {
        let mut hints = crate::hints::Hints::default();
        crate::hooks::start(&session);
        driver.control.configure(&cli, &session.record.config)?;
        if crate::terminal::enabled() {
            crate::terminal::replay(&session, skills::names(store, settings)?);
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
        loop {
            crate::terminal::status(&session, &route, store);
            if !crate::terminal::enabled() {
                ui_eprint!("coder> ");
            }
            if let Some(text) = first.as_deref() {
                crate::terminal::delivered(text);
            }
            let Some(input) = first
                .take()
                .map(crate::terminal::Input::from)
                .or_else(|| driver.control.line_with(|| hints.poll(&mut session)))
            else {
                break 'chat;
            };
            let line = input.text.trim_end();
            hints.dismiss(line);
            if line.is_empty() {
                continue;
            }
            if matches!(line, "/quit" | "/exit") {
                break 'chat;
            }
            if let Some(command) = line.strip_prefix('!') {
                if !driver.control.allow_bash {
                    ui_eprintln!("Start with --allow-bash to run commands.");
                    continue;
                }
                let private = command.starts_with('!');
                let command = command.strip_prefix('!').unwrap_or(command);
                driver.control.begin();
                let result = crate::shell::call(
                    "bash",
                    &json!({"command":command}).to_string(),
                    session.path(),
                    &driver.control,
                    None,
                );
                if !private {
                    session.shell_context(&route, command, &result)?;
                }
                continue;
            }
            if is_command(line) {
                match driver.slash(&mut session, &mut route, line) {
                    Ok(true) => break,
                    Ok(false) => continue,
                    Err(e) => {
                        ui_eprintln!("{e:#}");
                        continue;
                    }
                }
            }
            let first_exchange = session.items.is_empty() && session.record.title.is_empty();
            match driver.turn(&mut session, &route, line, Some(&input.drops)) {
                Err(error) => ui_eprintln!("{error:#}"),
                Ok(answer) if crate::terminal::enabled() && driver.control.cost_limit.is_none() => {
                    hints.complete(store, client, &session, first_exchange, line, &answer);
                }
                Ok(_) => (),
            }
        }
    }
    drop(driver);
    if !session.items.is_empty() {
        eprintln!("Resume with coder --resume {}", session.record.id);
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

impl Console<'_> {
    fn turn(
        &self,
        s: &mut Session,
        route: &Route,
        prompt: &str,
        attachments: Option<&crate::images::Drops>,
    ) -> Result<String> {
        transport::preflight(self.store, route)?;
        let started = std::time::Instant::now();
        self.control.begin();
        if let Err(e) = s.user(self.store, self.settings, route, prompt, attachments) {
            crate::terminal::receipt("error");
            return Err(e);
        }
        let position = s
            .dir
            .read::<Vec<Value>>("messages.json", vec![])?
            .len()
            .saturating_sub(1);
        let before = if s.record.agent {
            snapshots::begin(&s.dir).unwrap_or_else(|e| {
                ui_eprintln!("Snapshots unavailable: {e}");
                None
            })
        } else {
            None
        };
        let result = agent::run(
            self.store,
            self.settings,
            route,
            self.oauth,
            s,
            self.limit,
            &self.control,
        );
        if let Some(tree) = before
            && let Err(e) = snapshots::end(&s.dir, tree, position)
        {
            ui_eprintln!("Could not save file changes: {e}");
        }
        let (status, summary) = match &result {
            Ok(text) => ("done", text.clone()),
            Err(e) if e.is::<agent::Refusal>() => ("stopped_refusal", e.to_string()),
            Err(e) => {
                let status = if self.control.cancelled.load(Ordering::Relaxed) {
                    "interrupted"
                } else {
                    "error"
                };
                let partial = self.control.partial();
                if !partial.is_empty() {
                    s.partial(route, &partial)?;
                }
                self.control.reset_stream();
                s.save_meta(status)?;
                (status, e.to_string())
            }
        };
        crate::hooks::finish(s, status, started);
        crate::terminal::receipt(status);
        s.result(status, &summary, self.control.interactive)?;
        s.log(json!({"type":"result","status":status,"summary":summary,"session":s.record.id,"model":route.model,"usage":s.meter.meta()}))?;
        result
    }

    fn slash(&self, s: &mut Session, route: &mut Route, line: &str) -> Result<bool> {
        let (cmd, args) = line.split_once(char::is_whitespace).unwrap_or((line, ""));
        let args = args.trim();
        match cmd {
            "/login" | "/logout" if crate::terminal::enabled() => {
                ensure!(
                    matches!(args, "chatgpt" | "openai" | "anthropic"),
                    "Choose chatgpt, openai or anthropic"
                );
                if cmd == "/login" {
                    crate::terminal::login(args, self.store)?;
                    ui_println!("Signed in with {args}.");
                } else {
                    crate::logout(self.store, self.oauth, args, None)?;
                }
            }
            "/theme" | "/thinking" | "/vim" | "/mouse" => {
                let _guard = self.store.lock("config.lock")?;
                let mut settings = crate::config::settings(self.store)?;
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
                self.store
                    .write("config.json", &serde_json::to_vec_pretty(&settings)?)?;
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
            "/help" => ui_println!(
                "/new /resume ID /fork /rewind [NUMBER] /sessions /rename TITLE /export FILE /quit\n/model NAME /effort LEVEL /usage /status /context /compact\n/skills /mcp [SERVER] /init /review /git /diff [all|PATH] /undo /worktree /theme [auto|dark|light]"
            ),
            "/sessions" => history::list(self.store, true)?,
            "/resume" if args.is_empty() && crate::terminal::enabled() => {
                crate::terminal::picker(self.store, &s.record.id)?;
            }
            "/resume" if args.is_empty() => history::list(self.store, false)?,
            "/resume" => {
                let record =
                    history::find(self.store, Some(args))?.context("No matching session")?;
                let mut next = Session::open(self.store, self.settings, record, true, false)?;
                next.set_bash(self.control.allow_bash)?;
                env::set_current_dir(&next.record.cwd)?;
                *route = next.record.route.clone();
                *s = next;
                return Ok(true);
            }
            "/fork" | "/branch" => {
                *s = s.fork(self.store, self.settings, false)?;
                return Ok(true);
            }
            "/new" | "/clear" => {
                let mut r = Record::new(route, s.record.agent, s.record.project.clone(), "")?;
                r.info["interactive"] = json!(true);
                *s = Session::open(self.store, self.settings, r, false, false)?;
                return Ok(true);
            }
            "/rewind" if args.is_empty() => {
                let records: Vec<Value> = s.dir.read("messages.json", vec![])?;
                for (i, m) in records.iter().enumerate() {
                    let text = m["text"]
                        .as_str()
                        .unwrap_or_default()
                        .lines()
                        .next()
                        .unwrap_or_default();
                    ui_println!("{}  {}", i + 1, text);
                }
                ui_println!(
                    "Use /rewind NUMBER to choose what to restore. /rewind NUMBER chat keeps files."
                );
            }
            "/rewind" => {
                let (number, mode) = args.split_once(' ').unwrap_or((args, ""));
                ensure!(
                    matches!(mode, "" | "chat" | "files" | "files --yes"),
                    "Use /rewind NUMBER [chat|files]"
                );
                let index = number
                    .parse::<usize>()?
                    .checked_sub(1)
                    .context("Message numbers start at 1")?;
                let (_, label) = s.rewind_target(index)?;
                ui_println!(
                    "Rewind to before {}",
                    crate::terminal::clean(label.lines().next().unwrap_or_default())
                );
                if mode != "chat" && (crate::terminal::enabled() || mode.starts_with("files")) {
                    let plan = match snapshots::rewind(&s.dir, index) {
                        Ok(plan) => plan,
                        Err(e) => {
                            ui_println!("{e}. Use /rewind {number} chat to keep files.");
                            return Ok(false);
                        }
                    };
                    if let Some(plan) = plan {
                        let choice = if mode == "files --yes" {
                            'y'
                        } else if crate::terminal::enabled() {
                            crate::terminal::confirm(
                                "Rewind chat and files?  y both · c chat only · Enter cancel",
                            )
                        } else {
                            ui_println!("Confirm with /rewind {number} files --yes");
                            return Ok(false);
                        };
                        match choice {
                            'y' => plan.commit(&s.dir)?,
                            'c' => (),
                            _ => return Ok(false),
                        }
                    } else if crate::terminal::enabled()
                        && crate::terminal::confirm(
                            "No matching file changes. Rewind chat?  y yes · Enter cancel",
                        ) != 'y'
                    {
                        return Ok(false);
                    }
                }
                let text = s.rewind(index)?;
                if crate::terminal::enabled() {
                    crate::terminal::replay(s, skills::names(self.store, self.settings)?);
                    crate::terminal::input(text);
                } else {
                    ui_println!("{text}");
                }
            }
            "/rename" => {
                ensure!(!args.is_empty(), "Enter a title");
                s.record.title = args.into();
                s.record.save(&s.dir)?;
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
                if !args.is_empty() {
                    if cmd == "/model" {
                        route.model = args.into();
                        s.change_model(self.store, route, false);
                    } else {
                        let offered = crate::catalog::efforts(self.store, route);
                        ensure!(
                            offered.contains(&args),
                            "Unsupported reasoning effort. Available levels: {}",
                            offered.join(", ")
                        );
                        route.effort = args.into();
                    }
                    s.record.route = route.clone();
                    s.record.save(&s.dir)?;
                }
                ui_println!("{} · {}", route.model, route.effort);
            }
            "/status" => {
                crate::status(self.store, self.settings)?;
                ui_println!("{}", s.meter.line());
            }
            "/usage" => ui_println!("{}", s.meter.line()),
            "/context" if crate::terminal::enabled() => {
                crate::terminal::editor(s.dir.0.join("transcript.json"))
            }
            "/context" => ui_println!("{}", s.dir.0.join("transcript.json").display()),
            "/compact" => {
                self.control.begin();
                s.prepare(route)?;
                let mut http =
                    transport::Transport::new(self.store, route, self.oauth, Some(&self.control))?;
                http.configure_session(s)?;
                let tools = if s.record.agent {
                    vec![crate::shell::spec()]
                } else {
                    vec![]
                };
                if !crate::compaction::compact(&mut http, s, &self.control, &tools, Some("manual"))?
                {
                    ui_println!("No older messages outside the recent context budget.");
                }
            }
            "/skills" => skills::list(self.store, self.settings)?,
            "/mcp" if args.is_empty() => mcp::list(self.settings),
            "/mcp" => mcp::tools(
                self.settings,
                self.client,
                args,
                None,
                false,
                std::time::Duration::from_secs(120),
            )?,
            "/git" => match args {
                "" | "status" => git::run(git::Action::Status)?,
                "diff" | "diff --staged" => git::run(git::Action::Diff {
                    staged: args.ends_with("--staged"),
                })?,
                _ => bail!("Use /git status, /git diff or /git diff --staged"),
            },
            "/worktree" => git::worktree(self.store, git::Worktree::List)?,
            "/diff" => snapshots::diff(&s.dir, args)?,
            "/undo" => {
                ensure!(matches!(args, "" | "--yes"), "Use /undo [--yes]");
                let plan = snapshots::undo(&s.dir)?;
                if args == "--yes"
                    || crate::terminal::enabled()
                        && crate::terminal::confirm(
                            "Undo these file changes?  y undo · Enter keep files",
                        ) == 'y'
                {
                    plan.commit(&s.dir)?;
                    ui_println!("Undid the last recorded file changes.");
                } else if !crate::terminal::enabled() {
                    ui_println!("Files unchanged. Confirm with /undo --yes");
                }
            }
            _ => {
                if let Some(task) = skills::expand(self.store, self.settings, line)? {
                    self.turn(s, route, &task, None)?;
                } else {
                    crate::terminal::correct(line);
                    bail!(
                        "Unknown command {cmd}. See /help. Add a space at the start to send it as text."
                    );
                }
            }
        }
        Ok(false)
    }
}
