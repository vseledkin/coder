//! Coder interactive and headless sessions, provider sign-in and local tools.

// Rust guideline compliant 2026-08-12

#[macro_use]
mod terminal;
mod acp;
mod agent;
mod anthropic;
mod auth;
mod catalog;
mod chat;
mod compaction;
mod config;
mod console;
mod control;
mod git;
mod hints;
mod history;
mod hooks;
mod html;
mod images;
mod maintenance;
mod mcp;
mod oauth;
mod project;
mod sdk;
mod session;
mod shell;
mod skills;
mod snapshots;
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
use clap::{Args, Parser, Subcommand};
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

#[derive(Parser)]
#[command(
    version,
    about = "Start a Coder conversation, run a task or manage sign-in",
    subcommand_negates_reqs = true
)]
struct Cli {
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
    /// Continue the most recent session here
    #[arg(short = 'c', long = "continue", conflicts_with = "resume")]
    cont: bool,
    /// Select a session, optionally by ID or unique prefix
    #[arg(long,num_args=0..=1,default_missing_value="")]
    resume: Option<String>,
    /// Copy the selected conversation before continuing
    #[arg(long, visible_alias = "fork-session")]
    fork: bool,
    /// Print newline-delimited events for a headless task
    #[arg(long, requires = "prompt")]
    json: bool,
    /// Stop at the session's estimated API cost in USD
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
    /// Reasoning effort (default high)
    #[arg(long, value_parser=["none","low","medium","high","xhigh","max"])]
    effort: Option<String>,
    /// Maximum number of model turns
    #[arg(long, default_value = "20")]
    max_turns: NonZeroU32,
    /// Let the model execute unsandboxed Bash commands as you
    #[arg(long)]
    allow_bash: bool,
    #[arg(long)]
    provider: Option<String>,
    #[arg(long)]
    api_base: Option<String>,
    #[arg(long)]
    api_key_env: Option<String>,
    #[arg(long,value_parser=["auto","api_key","chatgpt","none","google"])]
    auth: Option<String>,
}

#[derive(Args)]
struct Login {
    /// chatgpt, openai, anthropic, copilot, or a service preset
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
    /// Serve the Agent Client Protocol over standard input and output
    Acp {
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
    /// Summarize recorded token usage and costs
    Stats {
        #[arg(long, default_value_t = 7)]
        days: u32,
        #[arg(long)]
        by_model: bool,
    },
    /// Inspect the recorded model calls of a session
    Trace(trace::Options),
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
    /// Revoke ChatGPT sign-in or remove a saved key
    Logout {
        #[arg(default_value = "chatgpt")]
        service: String,
        #[arg(long)]
        key_env: Option<String>,
    },
    /// List available models
    Models {
        /// Refresh pricing, model limits and reasoning options
        #[arg(long)]
        sync: bool,
        #[arg(long, requires = "sync")]
        catalog_url: Option<String>,
        #[arg(long)]
        provider: Option<String>,
    },
}

fn main() -> Result<ExitCode> {
    let mut cli = Cli::parse();
    let store = Store::new()?;
    let settings = match config::settings(&store) {
        Ok(settings) => settings,
        Err(error) => {
            ui_eprintln!("{error}");
            return Ok(ExitCode::from(2));
        }
    };
    let client = Client::builder()
        .user_agent(concat!("coder/", env!("CARGO_PKG_VERSION")))
        .redirect(reqwest::redirect::Policy::none())
        .timeout(Duration::from_secs(300))
        .build()?;
    let oauth = oauth::OpenAi::new(&client);
    match cli.command.take() {
        Some(Action::Acp {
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
        Some(Action::Stats { days, by_model }) => history::stats(&store, days, by_model)?,
        Some(Action::Trace(args)) => trace::show(&store, args)?,
        Some(Action::Doctor) => maintenance::doctor(&store, &settings, &cli)?,
        Some(Action::Gc { days, dry_run }) => maintenance::gc(&store, days, dry_run)?,
        Some(Action::Check(args)) => maintenance::check(cli, &store, &settings, &oauth, args)?,
        Some(Action::Update) => maintenance::update()?,
        Some(Action::Models {
            sync: true,
            catalog_url,
            ..
        }) => catalog::sync(&store, &settings, &client, catalog_url)?,

        Some(Action::Skills) => skills::list(&store, &settings)?,
        Some(Action::Mcp(args)) => mcp::command(&store, &client, args)?,
        Some(Action::Worktree { action }) => git::worktree(&store, action)?,
        Some(Action::Git { action }) => git::run(action)?,
        Some(Action::Trust) => project::set_trust(&store, true)?,
        Some(Action::Untrust) => project::set_trust(&store, false)?,
        Some(Action::Login(args)) => login(&store, &oauth, &settings, &args)?,
        Some(Action::Logout { service, key_env }) => {
            logout(&store, &oauth, &service, key_env.as_deref())?
        }
        Some(Action::Status) => {
            if !status(&store, &settings)? {
                return Ok(ExitCode::FAILURE);
            }
        }
        Some(Action::Models { provider, .. }) => {
            cli.provider = provider.or(cli.provider);
            let route = Route::new(&cli, &settings)?;
            agent::models(&store, &route, &oauth)?;
        }
        None => return console::run(cli, &store, &settings, &client, &oauth),
    }
    Ok(ExitCode::SUCCESS)
}

fn login(store: &Store, api: &oauth::OpenAi, settings: &Value, args: &Login) -> Result<()> {
    let spec = &SERVICES[&args.service];
    if let Some(name) = args
        .key_env
        .as_deref()
        .or_else(|| field(spec, "api_key_env"))
    {
        ensure!(
            !name.is_empty() && !name.contains('='),
            "Invalid key variable"
        );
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
        let others =
            data.signed_in() || config::names().any(|n| data.key(n).is_some()) || sdk::ready(store);
        store.set_key(name, Some(key.trim().to_owned()))?;
        ui_println!(
            "Saved in {}. Used when {name} is unset.",
            store.0.join("auth.json").display()
        );
        if let Some(cfg) = preset {
            let same = field(settings, "provider").unwrap_or(RESPONSES) == cfg["provider"]
                && ["api_base", "api_key_env", "auth"]
                    .iter()
                    .all(|k| cfg[*k].is_null() || cfg[*k] == settings[*k]);
            if args.default || (!same && !others) {
                config::switch(store, cfg, label)?;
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
        "vertex" | "vertex-claude" => sdk::vertex(store, args),
        "chatgpt" => {
            let remote = env::var_os("SSH_CONNECTION").is_some()
                || env::var_os("SSH_TTY").is_some()
                || ["/.dockerenv", "/run/.containerenv"]
                    .iter()
                    .any(|p| std::path::Path::new(p).exists());
            if remote {
                ui_eprintln!(
                    "Forward the callback port on 127.0.0.1 to this host before opening the link."
                );
            }
            let (account, first) = store.login(api, args.new_account, args.port, |url| {
                ui_println!(
                    "Continue with ChatGPT in your browser. If it does not open, visit:\n{url}"
                );
                if !remote && !args.no_browser {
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
            if args.default {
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

fn identity(account: &Value) -> &str {
    field(account, "email")
        .or_else(|| field(account, "subject"))
        .unwrap_or("your account")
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
    } else {
        ui_println!("Not signed in with ChatGPT (coder login).");
    }
    let mut names: BTreeSet<&str> = config::names().collect();
    names.extend(data.api_keys.keys().map(String::as_str));
    let mut keys = false;
    for name in names {
        if data.key(name).is_some() {
            keys = true;
            let source = if env::var(name).is_ok_and(|s| !s.is_empty()) {
                "environment"
            } else {
                "saved"
            };
            ui_println!("API key {name}: {source}");
        }
    }
    if !keys {
        ui_println!("No API keys. Use coder login openai or coder login anthropic.");
    }
    if sdk::ready(store) {
        found = true;
        ui_println!("GitHub Copilot: configured");
    }
    ui_println!(
        "Provider of new sessions: {}",
        field(settings, "provider").unwrap_or(RESPONSES)
    );
    ui_println!("Credentials: {}", store.0.join("auth.json").display());
    Ok(found || keys)
}
