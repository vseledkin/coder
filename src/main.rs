//! Coder interactive and headless sessions, provider sign-in and local tools.

// Rust guideline compliant 2026-08-12

#[macro_use]
mod terminal;
mod acp;
mod agent;
mod anthropic;
mod antigravity;
mod auth;
mod catalog;
mod chat;
mod coderscope;
mod compaction;
mod config;
mod console;
mod control;
mod conversion;
mod git;
mod goal;
mod hints;
mod history;
mod hooks;
mod html;
mod images;
mod invocation;
mod maintenance;
mod mcp;
mod oauth;
mod program;
mod progress;
mod project;
mod reasoning;
#[cfg(test)]
mod receipts;
mod sdk;
mod session;
mod setup;
mod shell;
mod skills;
mod snapshots;
mod stats;
mod stream;
mod trace;
mod transport;
mod usage;

use std::collections::BTreeSet;
use std::env;
use std::io::{self, IsTerminal};
use std::num::NonZeroU32;
use std::process::ExitCode;
use std::time::Duration;

use anyhow::{Result, ensure};
use auth::{Store, field};
use clap::{Args, CommandFactory, Parser, Subcommand};
use config::{RESPONSES, Route, SERVICES};
use reqwest::blocking::Client;
use serde_json::{Value, json};

/// Read a Coder setting with fallback to its original Freehand name.
fn app_env(suffix: &str) -> Option<std::ffi::OsString> {
    ["CODER", "FREEHAND"]
        .into_iter()
        .filter_map(|prefix| env::var_os(format!("{prefix}_{suffix}")))
        .find(|value| !value.is_empty())
}

#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

#[derive(Parser, Default)]
#[command(
    version,
    about = "Start a Coder conversation, run a task or manage sign-in",
    subcommand_negates_reqs = true
)]
struct Cli {
    #[command(flatten)]
    offline: program::Offline,
    /// Use the reviewed Sigil Full graph with ordinary Responses sessions (no tools, at most 65536 turns)
    #[arg(long, group="scope_source", value_name="FILE", value_parser=program::session_file(), conflicts_with_all=["program","allow_bash"])]
    session_program: Option<program::SessionProgram>,
    /// Watch a reviewed Sigil chat or terminal agent in the shared read-only Scope window
    #[arg(long,value_enum,requires="scope_source",conflicts_with_all=["plain","prompt"])]
    scope: Option<coderscope::Mode>,
    /// Run reviewed Sigil Full on a new print task with unsandboxed Bash as you
    #[arg(long, value_name="FILE", value_parser=program::session_file(),
        requires_all=["allow_bash", "prompt"],
        conflicts_with_all=["session_program", "program", "cont", "resume", "fork", "worktree", "switch_provider", "no_bash"])]
    agent_program: Option<program::SessionProgram>,
    /// Start a fresh full-screen Sigil chat with temporary unsandboxed Bash
    #[arg(long, group="scope_source", value_name="FILE", value_parser=program::session_file(), requires="allow_bash",
        conflicts_with_all=["agent_program", "session_program", "program", "cont", "resume", "fork", "worktree", "switch_provider", "no_bash", "plain", "prompt"])]
    terminal_program: Option<program::SessionProgram>,
    #[command(subcommand)]
    command: Option<Action>,
    /// First message in an interactive conversation
    #[arg(conflicts_with = "prompt")]
    first: Vec<String>,
    /// Use the plain line prompt even on a terminal
    #[arg(long)]
    plain: bool,
    /// Task to send to the model
    #[arg(short, long = "print", alias = "prompt")]
    prompt: Option<String>,
    /// Continue the latest chat here (with -p, also consider scripted tasks)
    #[arg(short = 'c', long = "continue", conflicts_with = "resume")]
    cont: bool,
    /// Select by ID or unique prefix, or open the picker (with -p, default to -c)
    #[arg(long,num_args=0..=1,default_missing_value="")]
    resume: Option<String>,
    /// Copy the selected conversation before continuing
    #[arg(long, visible_alias = "fork-session")]
    fork: bool,
    /// Move a resumed conversation and its history to the current default or explicit provider
    #[arg(long)]
    switch_provider: bool,
    /// Print newline-delimited events for a headless task
    #[arg(long, requires = "prompt")]
    json: bool,
    /// Stop at the session's estimated API cost in USD, counting higher provider quotes
    #[arg(long)]
    max_cost_usd: Option<f64>,
    /// Bound the duration of one user task, including Bash and retries
    #[arg(long)]
    timeout_s: Option<u64>,
    /// Run in a new Git worktree on this branch
    #[arg(long, conflicts_with_all=["resume","cont"])]
    worktree: Option<String>,
    #[arg(long, requires = "worktree")]
    base: Option<String>,
    /// Model name (OpenAI default gpt-6.3-astra)
    #[arg(long)]
    model: Option<String>,
    /// Reasoning effort for this model (default high; see /model-info)
    #[arg(long)]
    effort: Option<String>,
    /// Maximum model turns per task (default 1000 for -p, unlimited interactively)
    #[arg(long)]
    max_turns: Option<NonZeroU32>,
    /// Experimental history projection (default: full)
    #[arg(long, global = true, value_enum)]
    context_policy: Option<agent::context::Policy>,
    /// Allow unsandboxed Bash as you; remembered for this interactive terminal chat
    #[arg(long)]
    allow_bash: bool,
    /// Disable Bash and forget the selected terminal chat's grant
    #[arg(long, conflicts_with = "allow_bash")]
    no_bash: bool,
    #[arg(long)]
    provider: Option<String>,
    #[arg(long)]
    api_base: Option<String>,
    #[arg(long)]
    api_key_env: Option<String>,
    #[arg(long,value_parser=["auto","api_key","chatgpt","codex","none","google"])]
    auth: Option<String>,
}

#[derive(Args, Default)]
struct Login {
    /// chatgpt, codex, openai, anthropic, copilot, antigravity, or a service preset
    #[arg(default_value = "chatgpt")]
    service: String,
    #[arg(long)]
    key_env: Option<String>,
    #[arg(long)]
    default: bool,
    #[arg(long)]
    region: Option<String>,
    #[arg(long)]
    project: Option<String>,
    #[arg(long)]
    resource: Option<String>,
    #[arg(long)]
    deployment: Option<String>,
    #[arg(long)]
    new_account: bool,
    #[arg(long, default_value_t = 1455)]
    port: u16,
    #[arg(long)]
    no_browser: bool,
    /// Consent to the Copilot runtime storing credentials in a file
    #[arg(long)]
    allow_plaintext: bool,
}

#[derive(Subcommand)]
enum Action {
    /// Open the installed Coder Scope session browser, or focus it if open
    Coderscope,
    /// Check or export a Sigil graph offline
    #[command(subcommand)]
    Program(program::Inspect),
    /// Replay numeric work plans from stdin offline; never dispatch workers
    PlanWork,
    /// Run or resume a trusted container task directory in place
    RunSession {
        /// Directory containing config.json, prompt.md and task.md
        directory: std::path::PathBuf,
        /// Submit a new turn in this directory instead of continuing the saved task
        #[arg(long, allow_hyphen_values = true)]
        message: Option<String>,
        /// Use the reviewed Sigil Full graph for this task (no tools, at most 65536 turns)
        #[arg(long, value_name="FILE", value_parser=program::session_file(), conflicts_with="allow_bash")]
        program: Option<program::SessionProgram>,
        /// Require this direct task protocol instead of Responses; does not change routing
        #[arg(long, value_enum, requires = "program")]
        program_provider: Option<program::TaskProvider>,
        /// Allow the task to run unsandboxed Bash commands in its configured workdir
        #[arg(long)]
        allow_bash: bool,
        /// Emit newline-delimited session events
        #[arg(long)]
        json: bool,
    },
    /// Serve the Agent Client Protocol over standard input and output
    Acp {
        /// Use the reviewed Sigil Full graph for Responses chats (no tools, at most 65536 turns)
        #[arg(long, value_name="FILE", value_parser=program::session_file(), conflicts_with="allow_bash")]
        program: Option<program::SessionProgram>,
        /// Use the reviewed Sigil Full graph with unsandboxed editor Bash
        #[arg(long, value_name="FILE", value_parser=program::session_file(), requires="allow_bash", conflicts_with="program")]
        agent_program: Option<program::SessionProgram>,
        /// Also accept editor-supplied MCP servers for this Sigil agent connection
        #[arg(long, requires_all=["agent_program", "allow_bash"])]
        allow_editor_mcp: bool,
        /// Enable unsandboxed shell commands for this editor connection
        #[arg(long)]
        allow_bash: bool,
        #[arg(long)]
        model: Option<String>,
        #[arg(long)]
        provider: Option<String>,
        #[arg(long)]
        api_base: Option<String>,
        #[arg(long)]
        api_key_env: Option<String>,
        #[arg(long)]
        effort: Option<String>,
    },
    /// List, export, rename or trash saved conversations
    Sessions(history::Options),
    /// Compare Coder, Codex and Claude Code usage from local logs
    Stats {
        #[arg(long, default_value_t = 7.0)]
        days: f64,
        #[arg(long)]
        by_model: bool,
    },
    /// Inspect the recorded model calls of a session
    Trace(trace::Options),
    /// Show the last completed host-projected request’s content-free projection report
    Memory(agent::context::core::Options),
    /// Check local configuration and tools offline
    Doctor,
    /// Clean old trash, outputs, orphan traces and stale snapshots
    Gc {
        #[arg(long, default_value_t = 30.)]
        days: f64,
        #[arg(long)]
        dry_run: bool,
    },
    /// Test a provider with a temporary two-turn tool task
    Check(maintenance::Check),
    /// Reinstall a local Cargo build from its source checkout
    Update,
    /// List available skills
    Skills,
    /// Manage MCP servers and call their tools
    Mcp(mcp::Options),
    /// Inspect and manage Git worktrees
    Worktree {
        #[command(subcommand)]
        action: git::Worktree,
    },
    /// Inspect repository status, diff or commit changes
    Git {
        #[command(subcommand)]
        action: git::Action,
    },
    /// Include project AGENTS.md or CLAUDE.md files in future agent tasks
    Trust,
    /// Exclude this project's instructions from future agent tasks
    Untrust,
    /// Continue with ChatGPT or save a service API key
    Login(Login),
    /// List credential sources without showing secrets
    Status,
    /// Revoke ChatGPT sign-in, disconnect Codex or remove a saved key
    Logout {
        service: Option<String>,
        #[arg(long)]
        key_env: Option<String>,
    },
    /// List available models
    Models {
        /// Print public capabilities returned by live discovery as JSON
        #[arg(long, conflicts_with = "sync")]
        metadata: bool,
        /// Refresh pricing, model limits and reasoning options
        #[arg(long)]
        sync: bool,
        #[arg(long, requires = "sync")]
        catalog_url: Option<String>,
        #[arg(long)]
        provider: Option<String>,
    },
}

fn startup_error(cli: &Cli, message: impl std::fmt::Display) -> ExitCode {
    report_startup_error(cli.json && cli.prompt.is_some(), message);
    ExitCode::from(2)
}

fn report_startup_error(json_task: bool, message: impl std::fmt::Display) {
    ui_eprintln!("{message}");
    if json_task {
        ui_println!(
            "{}",
            json!({"type":"result","status":"error","summary":message.to_string()})
        );
    }
}

// A failed parse has no Cli. Ask clap for the partial command so that
// subcommand options, server arguments and literal prompt text stay scoped.
fn json_argument_failure() -> bool {
    let Ok(args) = Cli::command().ignore_errors(true).try_get_matches() else {
        return false;
    };
    // A partial parse can stop before clap installs flag defaults.
    let has_json = |m: &clap::ArgMatches| m.get_one::<bool>("json").copied().unwrap_or(false);
    if let Some(task) = args.subcommand_matches("run-session") {
        return has_json(&args) || has_json(task);
    }
    if args.subcommand_name().is_some() {
        return has_json(&args) && args.contains_id("prompt");
    }
    // An invalid value may precede either task flag. Inspect only options
    // before the literal separator, never the contents of a value.
    let mut json = has_json(&args);
    let mut print = args.contains_id("prompt");
    for arg in env::args_os().skip(1).take_while(|s| s != "--") {
        let Some(flag) = arg.to_str() else { continue };
        json |= flag == "--json";
        print |= flag.starts_with("-p")
            || flag.starts_with("-cp")
            || matches!(flag.split('=').next(), Some("--print" | "--prompt"));
    }
    json && print
}

fn main() -> Result<ExitCode> {
    // Vertex enables aws-lc alongside reqwest's ring. Rustls cannot infer a
    // default in that build, and the first wss:// handshake would panic.
    #[allow(
        deprecated,
        reason = "Match the ring backend used for HTTP and HTTPS proxies"
    )]
    let _ = tokio_rustls::rustls::crypto::ring::default_provider().install_default();
    let cli = match Cli::try_parse() {
        Ok(cli) => cli,
        Err(error) if error.use_stderr() && json_argument_failure() => {
            error.print()?;
            // Keep argument values (including the task) out of the JSON result.
            ui_println!(
                "{}",
                json!({"type":"result","status":"error","summary":"Invalid task arguments. See stderr for details."})
            );
            return Ok(ExitCode::from(2));
        }
        Err(error) => error.exit(),
    };
    let decision = invocation::decide(&cli);
    if decision.conflict {
        report_startup_error(
            decision.json_task,
            "Use a task or session selection separately from a subcommand.",
        );
        return Ok(ExitCode::from(2));
    }
    if let Some(Action::Sessions(options)) = &cli.command
        && let Some(problem) = options.conflict()
    {
        Cli::command()
            .error(clap::error::ErrorKind::ArgumentConflict, problem)
            .exit();
    }
    match dispatch(cli) {
        Err(error) if decision.json_task => {
            report_startup_error(true, format!("{error:#}"));
            Ok(ExitCode::from(2))
        }
        Ok(status) if status == ExitCode::SUCCESS => {
            terminal::check_output()?;
            Ok(status)
        }
        result => result,
    }
}

fn dispatch(mut cli: Cli) -> Result<ExitCode> {
    if let Some(program) = cli.terminal_program.take() {
        ensure!(
            cli.command.is_none() && cli.allow_bash && control::full_screen(&cli),
            "Use --terminal-program only with --allow-bash and a fresh full-screen terminal"
        );
        cli.session_program = Some(program.for_terminal()?);
    }
    if let Some(program) = cli.agent_program.take() {
        ensure!(
            cli.command.is_none()
                && cli.session_program.is_none()
                && cli.offline.program.is_none()
                && cli.prompt.is_some()
                && cli.allow_bash
                && !cli.no_bash
                && !cli.cont
                && cli.resume.is_none()
                && !cli.fork
                && cli.worktree.is_none()
                && !cli.switch_provider,
            "Use --agent-program only with --allow-bash and a fresh print task"
        );
        cli.session_program = Some(program.for_workspace()?);
    }
    ensure!(
        cli.session_program.is_none() || cli.command.is_none(),
        "Use --session-program only for console or print mode"
    );
    if let Some(Action::RunSession {
        program,
        program_provider,
        allow_bash,
        ..
    }) = &mut cli.command
    {
        cli.allow_bash |= *allow_bash;
        cli.session_program = program.take().map(|task| task.for_task(*program_provider));
    }
    if let Some(Action::Acp {
        program,
        agent_program,
        allow_editor_mcp,
        allow_bash,
        ..
    }) = &mut cli.command
    {
        if let Some(agent) = agent_program.take() {
            ensure!(
                *allow_bash && !cli.no_bash && program.is_none(),
                "Sigil editor agents require acp --allow-bash"
            );
            cli.allow_bash = true;
            cli.session_program = Some(agent.for_editor(*allow_editor_mcp)?);
        } else {
            ensure!(
                !*allow_editor_mcp,
                "Editor MCP opt-in requires acp --agent-program"
            );
            cli.session_program = program.take();
        }
    }
    if let Some(program) = &cli.session_program {
        ensure!(
            cli.allow_bash == program.workspace_enabled(),
            "Sigil shell grant mismatch"
        );
        ensure!(
            cli.max_turns
                .is_none_or(|n| n.get() <= sigil_runtime::text::MAX_TURNS),
            "Sigil sessions allow at most {} turns",
            sigil_runtime::text::MAX_TURNS
        );
        ensure!(
            cli.context_policy
                .is_none_or(|p| p == agent::context::Policy::Full),
            "Sigil sessions require Full"
        );
    }
    if cli.offline.program.is_some() {
        ensure!(
            cli.command.is_none(),
            "Use --program separately from subcommands"
        );
        return program::dispatch(&cli, None);
    }
    if let Some(Action::Program(inspect)) = &cli.command {
        return program::dispatch(&cli, Some(inspect));
    }
    if let Some(Action::Login(args)) = &cli.command
        && args.service == "antigravity"
    {
        ensure!(
            args.key_env.is_none()
                && !args.default
                && !args.no_browser
                && !args.new_account
                && args.project.is_none()
                && args.deployment.is_none()
                && args.region.is_none()
                && args.resource.is_none()
                && !args.allow_plaintext
                && args.port == 1455,
            "Use coder login antigravity without provider options. Google manages this sign-in."
        );
        antigravity::login(&Store::new()?)?;
        return Ok(ExitCode::SUCCESS);
    }
    if matches!(cli.command, Some(Action::Coderscope)) {
        coderscope::open(None)?;
        return Ok(ExitCode::SUCCESS);
    }
    if matches!(cli.command, Some(Action::PlanWork)) {
        agent::planner::run()?;
        return Ok(ExitCode::SUCCESS);
    }
    let store = Store::new()?;
    let client = Client::builder()
        .user_agent(concat!("coder/", env!("CARGO_PKG_VERSION")))
        .redirect(reqwest::redirect::Policy::none())
        .timeout(Duration::from_secs(300))
        .build()?;
    let oauth = oauth::OpenAi::new(&client);
    if let Some(Action::RunSession {
        directory,
        message,
        json,
        ..
    }) = &cli.command
    {
        cli.json |= *json;
        return session::task::run(&cli, &store, &oauth, directory, message.as_deref());
    }
    // Removing a credential does not depend on model or project settings.
    if let Some(Action::Logout { service, key_env }) = &cli.command {
        let service = service.as_deref().unwrap_or_else(|| {
            if config::settings(&store).is_ok_and(|s| s["auth"] == "codex") {
                "codex"
            } else {
                "chatgpt"
            }
        });
        logout(&store, &oauth, service, key_env.as_deref())?;
        return Ok(ExitCode::SUCCESS);
    }
    let settings = match config::settings(&store) {
        Ok(settings) => settings,
        Err(error) => {
            return Ok(startup_error(&cli, error));
        }
    };
    match cli.command.take() {
        Some(
            Action::Program(_)
            | Action::Coderscope
            | Action::PlanWork
            | Action::RunSession { .. }
            | Action::Logout { .. },
        ) => {
            unreachable!("handled above")
        }
        Some(Action::Acp {
            program: _,
            agent_program: _,
            allow_editor_mcp: _,
            allow_bash,
            model,
            provider,
            api_base,
            api_key_env,
            effort,
        }) => {
            cli.allow_bash |= allow_bash;
            cli.model = model.or(cli.model);
            cli.provider = provider.or(cli.provider);
            cli.api_base = api_base.or(cli.api_base);
            cli.api_key_env = api_key_env.or(cli.api_key_env);
            cli.effort = effort.or(cli.effort);
            acp::serve(cli, store, client)?;
        }
        Some(Action::Sessions(args)) => history::command(&store, args)?,
        Some(Action::Stats { days, by_model }) => stats::report(&store, days, by_model)?,
        Some(Action::Trace(args)) => trace::show(&store, args)?,
        Some(Action::Memory(args)) => agent::context::core::show(&store, args)?,
        Some(Action::Doctor) => maintenance::doctor(&store, &settings, &cli)?,
        Some(Action::Gc { days, dry_run }) => maintenance::gc(&store, days, dry_run)?,
        Some(Action::Check(args)) => maintenance::check(cli, &store, &settings, &oauth, args)?,
        Some(Action::Update) => maintenance::update()?,
        Some(Action::Models {
            sync: true,
            catalog_url,
            ..
        }) => catalog::sync(&store, &settings, &client, catalog_url)?,

        Some(Action::Skills) => {
            skills::list(&store, project::Project::permitted(&store, true)?.as_ref())?
        }
        Some(Action::Mcp(args)) => return mcp::command(&store, &client, args),
        Some(Action::Worktree { action }) => git::worktree(&store, action)?,
        Some(Action::Git { action }) => git::run(action)?,
        Some(Action::Trust) => project::set_trust(&store, true)?,
        Some(Action::Untrust) => project::set_trust(&store, false)?,
        Some(Action::Login(args)) => login(&store, &oauth, &settings, &args)?,
        Some(Action::Status) => {
            if !status(&store, &settings)? {
                return Ok(ExitCode::FAILURE);
            }
        }
        Some(Action::Models {
            provider, metadata, ..
        }) => {
            cli.provider = provider.or(cli.provider);
            let route = Route::new(&cli, &settings)?;
            if let Err(error) = agent::models(&store, &route, &oauth, metadata) {
                ui_eprintln!("{error}");
                return Ok(ExitCode::FAILURE);
            }
        }
        None => return console::run(cli, &store, &settings, &client, &oauth),
    }
    Ok(ExitCode::SUCCESS)
}

fn login(store: &Store, api: &oauth::OpenAi, settings: &Value, args: &Login) -> Result<()> {
    if args.service == "codex" {
        ensure!(
            args.key_env.is_none(),
            "Codex uses its own ChatGPT sign-in. Omit --key-env."
        );
        return auth::codex::login(store, args);
    }
    let spec = &SERVICES[&args.service];
    if let Some(name) = args
        .key_env
        .as_deref()
        .or_else(|| field(spec, "api_key_env"))
    {
        ensure!(auth::valid_name(name), "Invalid key variable");
        let label = args
            .key_env
            .as_deref()
            .or_else(|| field(spec, "label"))
            .unwrap_or(name);
        let preset = if args.key_env.is_none() {
            Some(config::preset(args)?)
        } else {
            None
        };
        let key = if io::stdin().is_terminal() {
            rpassword::prompt_password(format!("{label} API key (not shown): "))?
        } else {
            let mut line = String::new();
            io::stdin().read_line(&mut line)?;
            line
        };
        let data = store.load()?;
        let others = data.signed_in()
            || data.codex_link().is_some()
            || config::names().any(|n| data.key(n).is_some())
            || sdk::ready(store);
        store.set_key(name, Some(key.trim().to_owned()))?;
        ui_println!(
            "Saved in {}. Used when {name} is unset.",
            store.0.join("auth.json").display()
        );
        if let Some(cfg) = preset {
            let same = config::same_connection(settings, &cfg);
            let deployment = field(&cfg, "model").filter(|_| {
                spec["deployment"] == true
                    && (args.deployment.is_some() || io::stdin().is_terminal())
            });
            if args.default || (!same && !others) || (same && deployment.is_some()) {
                config::switch_profile(store, &cfg, label, deployment)?;
                ui_println!("New sessions use {label}.");
            } else if !same {
                ui_println!(
                    "To make it the default, run coder login {} --default.",
                    args.service
                );
            }
        } else {
            ui_println!("Name it in config.json with \"api_key_env\": \"{name}\".");
        }
        return Ok(());
    }
    match args.service.as_str() {
        "copilot" => sdk::login(store, args),
        "vertex" | "vertex-claude" => sdk::vertex(store, args).map(|_| ()),
        "chatgpt" => {
            let ssh = ["SSH_CONNECTION", "SSH_TTY"]
                .iter()
                .any(|key| env::var_os(key).is_some_and(|v| !v.is_empty()));
            let container = ["/.dockerenv", "/run/.containerenv"]
                .iter()
                .any(|p| std::path::Path::new(p).exists());
            let (account, first) = store.login(api, args.new_account, args.port, |url, port| {
                if ssh {
                    ui_eprintln!(
                        "Forward the callback port to this host before opening the link.\nFor SSH, use ssh -L {port}:127.0.0.1:{port} user@host"
                    );
                } else if container {
                    ui_eprintln!(
                        "The sign-in callback listens on 127.0.0.1:{port} inside this container. Open the link on a machine that can reach that listener."
                    );
                }
                ui_println!(
                    "Continue with ChatGPT in your browser. If it does not open, visit:\n{url}"
                );
                if !ssh && !container && !args.no_browser {
                    let _ = webbrowser::open(url);
                }
            })?;
            ui_println!("Signed in with ChatGPT as {}.", identity(&account));
            ensure!(
                account["plan_usage"] == true,
                "Plan usage was not granted. Run coder login again or coder login openai."
            );
            if first {
                ui_println!("Coder requests count toward your ChatGPT plan usage.");
            }
            ui_println!("Using ChatGPT plan · Manage usage at https://chatgpt.com/settings/usage");
            if args.default || settings["auth"] == "codex" {
                config::switch(store, json!({"provider":RESPONSES}), "OpenAI")?;
            }
            Ok(())
        }
        _ => anyhow::bail!("Unknown sign-in service"),
    }
}

fn logout(store: &Store, api: &oauth::OpenAi, service: &str, key_env: Option<&str>) -> Result<()> {
    if let Some(name) = key_env.or_else(|| field(&SERVICES[service], "api_key_env")) {
        if store.set_key(name, None)? {
            ui_println!("Removed the saved {name} key.");
        } else {
            ui_println!("No {name} key is saved.");
        }
    } else if service == "antigravity" {
        antigravity::unlink(store)?;
        ui_println!("Antigravity removed from Coder. Google sign-in remains with agy.");
    } else if service == "codex" {
        auth::codex::unlink(store)?;
    } else if service == "codex-local" {
        auth::codex::forget_private(store)?;
    } else if service == "copilot" {
        sdk::logout(store)?;
    } else {
        ensure!(service == "chatgpt", "Unknown logout service");
        match store.logout(api)? {
            None => ui_println!("Not signed in."),
            Some(true) => ui_println!("Signed out. The refresh token was revoked."),
            Some(false) => ui_println!(
                "Signed out locally. Revocation could not be confirmed. Disconnect Coder in ChatGPT settings."
            ),
        }
    }
    Ok(())
}

fn identity(account: &Value) -> String {
    let name = field(account, "email")
        .or_else(|| field(account, "subject"))
        .unwrap_or("your account");
    history::single_line(name)
}

fn key_sources<'a>(
    data: &'a auth::Data,
    settings: &'a Value,
    current: Option<&'a str>,
) -> Vec<(&'a str, &'static str)> {
    let mut names: BTreeSet<&str> = config::names().collect();
    names.extend(data.saved_names());
    names.extend(field(settings, "api_key_env"));
    names.extend(current);
    if let Some(key) = field(&settings["gateway"], "api_key_env") {
        names.insert(key);
    }
    names
        .into_iter()
        .filter(|name| auth::valid_name(name))
        .filter_map(|name| {
            if env::var(name).is_ok_and(|s| !s.is_empty()) {
                Some((name, "environment"))
            } else if data.saved_key(name).is_some() {
                Some((name, "saved"))
            } else {
                None
            }
        })
        .collect()
}

fn credentials(store: &Store, settings: &Value, route: &config::Route) -> Result<()> {
    let data = store.load()?;
    let mut found = Vec::new();
    let marker = |used| if used { " (in use)" } else { "" };
    if let Some(a) = data
        .account()
        .filter(|a| field(a, "refresh_token").is_some())
    {
        let plan = if data.signed_in() {
            ""
        } else {
            ", plan usage not enabled"
        };
        found.push(format!(
            "ChatGPT sign-in ({}){plan}{}",
            identity(a),
            marker(route.mode != "codex" && transport::uses_plan(store, route))
        ));
    }
    if antigravity::linked(store) {
        found.push(antigravity::LABEL.into());
    }
    if data.codex_link().is_some() {
        found.push(format!("ChatGPT (codex){}", marker(route.mode == "codex")));
    }
    if sdk::ready(store) {
        found.push(format!(
            "GitHub Copilot (official runtime){}",
            marker(route.provider == "copilot")
        ));
    }
    if route.mode == "google" && sdk::google_ready().is_ok() {
        found.push("Google Cloud Application Default Credentials (in use)".into());
    }
    let current = transport::key_in_use(store, route);
    for (name, source) in key_sources(&data, settings, current) {
        let label = if source == "environment" {
            "in the environment"
        } else {
            source
        };
        found.push(format!("{name} {label}{}", marker(current == Some(name))));
    }
    if found.is_empty() {
        found.push("none · /login".into());
    }
    ui_println!("Credentials  {}", found.join(" · "));
    Ok(())
}

fn status(store: &Store, settings: &Value) -> Result<bool> {
    let data = store.load()?;
    let mut found = false;
    if let Some(a) = data
        .account()
        .filter(|a| field(a, "refresh_token").is_some())
    {
        found = true;
        ui_println!("Signed in with ChatGPT as {}", identity(a));
        if data.signed_in() {
            ui_println!("Using ChatGPT plan · Manage usage at https://chatgpt.com/settings/usage");
        } else {
            ui_println!("Plan usage is not enabled. Run coder login again.");
        }
        let left = a["expires_at"].as_f64().unwrap_or_default() - auth::now();
        let state = if left > 0.0 {
            format!("valid for {} min", (left / 60.0).floor())
        } else {
            "expired".into()
        };
        ui_println!("Access token: {state} (refreshed automatically)");
    } else if data.codex_link().is_none() {
        ui_println!("Not signed in with ChatGPT (coder login).");
    }
    found |= auth::codex::status(store, &data);
    if antigravity::linked(store) {
        found = true;
        ui_println!("Google Antigravity linked · agy verifies access on selection in /model");
    }
    let sources = key_sources(&data, settings, None);
    let keys = !sources.is_empty();
    for (name, source) in sources {
        ui_println!("API key {name}: {source}");
    }
    if !keys {
        ui_println!("No API keys. Use coder login openai or coder login anthropic.");
    }
    if settings["auth"] == "google" {
        match sdk::google_ready() {
            Ok(()) => {
                found = true;
                ui_println!("Google Cloud: Application Default Credentials configured");
            }
            Err(error) => ui_println!("Google Cloud: {error}"),
        }
    }
    if sdk::ready(store) {
        found = true;
        ui_println!("GitHub Copilot: configured");
    }
    if let Some((provider, _)) = config::gateway_target(
        &settings["gateway"],
        field(settings, "model").unwrap_or(config::MODEL),
    ) {
        ui_println!("Provider of new sessions: {provider} (through the gateway in config.json)");
    } else {
        ui_println!(
            "Provider of new sessions: {}",
            history::single_line(field(settings, "provider").unwrap_or(RESPONSES))
        );
    }
    ui_println!(
        "Credentials: {}",
        history::single_line(&store.0.join("auth.json").to_string_lossy())
    );
    Ok(found || keys)
}
