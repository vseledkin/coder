//! Inspect and execute explicitly selected Sigil programs before Coder startup.

// Rust guideline compliant 2026-08-12

use anyhow::{Result, anyhow, ensure};
use clap::{Args, Subcommand};
use sigil_runtime::{Input, Script};
use std::{
    fs::File,
    io::{self, Read},
    path::{Path, PathBuf},
    process::ExitCode,
};

#[derive(Args, Default)]
pub(super) struct Offline {
    /// Run one caller-authorized CompactContext batch on a marked task
    #[arg(long,requires="loopback_task",conflicts_with_all=["prompt","loopback_tools","loopback_steering","loopback_turns"])]
    loopback_compact: bool,
    /// Use a dedicated local fixture session, never a normal user session
    #[arg(long, requires_all=["program","entry","loopback_port"],conflicts_with_all=["script","input"])]
    loopback_task: Option<PathBuf>,
    /// Permit only the built-in, fixed loopback tool fixtures (never arbitrary Bash)
    #[arg(long, requires = "loopback_task")]
    loopback_tools: bool,
    /// Send three fixed note fixtures over the local Responses WebSocket
    #[arg(long, requires="loopback_task", conflicts_with_all=["loopback_policy","loopback_tools"])]
    loopback_steering: bool,
    /// Local fake Responses server at 127.0.0.1 (no credentials)
    #[arg(long, requires = "loopback_task")]
    loopback_port: Option<std::num::NonZeroU16>,
    /// Fixture-only context policy, compaction, window, output cap, pricing and spending settings
    #[arg(long, requires = "loopback_task")]
    loopback_policy: Option<PathBuf>,
    /// Bound the number of loopback turns (default 1)
    #[arg(long,requires="loopback_task",value_parser=clap::value_parser!(u32).range(1..=64))]
    loopback_turns: Option<u32>,
    /// Interpret a Sigil graph (offline unless a loopback fixture is selected)
    #[arg(long,conflicts_with_all=["first","cont","resume","fork","switch_provider","json","max_cost_usd","timeout_s","worktree","model","effort","max_turns","context_policy","allow_bash","no_bash","provider","api_base","api_key_env","auth","plain"])]
    pub program: Option<PathBuf>,
    /// Name the agent to enter in a multi-agent file
    #[arg(long, requires = "program")]
    entry: Option<String>,
    /// Bind a JSON object of scalar inputs (use - for stdin)
    #[arg(long, requires = "program", conflicts_with = "prompt")]
    input: Option<PathBuf>,
    /// Read synthetic replies, grants and bounds from JSON (use - for stdin)
    #[arg(long, requires = "program")]
    script: Option<PathBuf>,
}

#[derive(Subcommand)]
pub(super) enum Inspect {
    /// Validate every definition without running any node
    Check { file: PathBuf },
    /// Export the checked control graph and bindings
    Graph {
        file: PathBuf,
        #[arg(long,default_value="json",value_parser=["json"])]
        format: String,
    },
}

fn read(mut r: impl Read) -> Result<Vec<u8>> {
    let mut data = vec![];
    r.by_ref()
        .take(sigil_lang::SOURCE_LIMIT as u64 + 1)
        .read_to_end(&mut data)?;
    ensure!(
        data.len() <= sigil_lang::SOURCE_LIMIT,
        "SG001: offline file exceeds 256 KiB"
    );
    Ok(data)
}
fn json<T: serde::de::DeserializeOwned>(path: &Path) -> Result<T> {
    let data = if path == Path::new("-") {
        read(io::stdin().lock())?
    } else {
        read(File::open(path)?)?
    };
    serde_json::from_slice(&data).map_err(|_| anyhow!("SG102: invalid offline input or script"))
}

pub(super) fn dispatch(cli: &super::Cli, inspect: Option<&Inspect>) -> Result<ExitCode> {
    let opts = &cli.offline;
    let path = match inspect {
        Some(Inspect::Check { file } | Inspect::Graph { file, .. }) => file,
        None => opts
            .program
            .as_ref()
            .ok_or_else(|| anyhow!("Missing Sigil file"))?,
    };
    let data = read(File::open(path)?)?;
    let source = std::str::from_utf8(&data).map_err(|_| anyhow!("SG001: invalid UTF-8"))?;
    let program = match sigil_lang::load(source) {
        Ok(p) => p,
        Err(e) => {
            ui_eprintln!("{}", serde_json::to_string(&e)?);
            return Ok(ExitCode::from(2));
        }
    };
    match inspect {
        Some(Inspect::Check { .. }) => {
            ui_println!("Sigil 0: {} agent(s) checked", program.agents().len())
        }
        Some(Inspect::Graph { .. }) => ui_println!("{}", serde_json::to_string(&program)?),
        None if opts.loopback_task.is_some() => {
            ensure!(
                opts.entry.as_deref()
                    == Some(if opts.loopback_compact {
                        "CompactContext"
                    } else {
                        "Coder"
                    }),
                "Wrong loopback entry"
            );
            return crate::agent::loopback::run(
                &program,
                opts.loopback_task
                    .as_deref()
                    .ok_or_else(|| anyhow!("Missing loopback task"))?,
                opts.loopback_port
                    .ok_or_else(|| anyhow!("Missing loopback port"))?,
                opts.loopback_turns.unwrap_or(1),
                if opts.loopback_compact {
                    crate::agent::loopback::Fixture::Manual
                } else if opts.loopback_tools {
                    crate::agent::loopback::Fixture::Tools
                } else if opts.loopback_steering {
                    crate::agent::loopback::Fixture::Steering
                } else {
                    crate::agent::loopback::Fixture::Text
                },
                opts.loopback_policy
                    .as_deref()
                    .map(json)
                    .transpose()?
                    .unwrap_or_default(),
                if opts.loopback_compact {
                    ""
                } else {
                    cli.prompt
                        .as_deref()
                        .ok_or_else(|| anyhow!("Missing prompt"))?
                },
            );
        }
        None => {
            ensure!(
                !(opts.input.as_deref() == Some(Path::new("-")) && opts.script == opts.input),
                "Use stdin for one document only"
            );
            let input = match (&cli.prompt, &opts.input) {
                (Some(p), None) => Input::Prompt(p.clone()),
                (None, Some(path)) => Input::Fields(json(path)?),
                (None, None) => Input::Fields(serde_json::from_str("{}")?),
                _ => return Err(anyhow!("Conflicting inputs")),
            };
            let script = opts
                .script
                .as_deref()
                .map(json::<Script>)
                .transpose()?
                .unwrap_or_default();
            let result = sigil_runtime::execute(&program, opts.entry.as_deref(), input, script);
            ui_println!("{}", serde_json::to_string(&result)?);
            if !result.succeeded() {
                return Ok(ExitCode::FAILURE);
            }
        }
    }
    Ok(ExitCode::SUCCESS)
}
