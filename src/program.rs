//! Select offline graphs or an explicitly authorized controller for normal sessions.

// Rust guideline compliant 2026-08-12

use anyhow::{Result, anyhow, ensure};
use clap::{Args, Subcommand};
use sigil_runtime::{Input, Script, text::ToolGrant};
use std::{
    fs::File,
    io::{self, Read},
    os::unix::fs::MetadataExt,
    path::{Path, PathBuf},
    process::ExitCode,
    sync::{Arc, OnceLock},
};

// Session mode can use the operator's real provider and persistent history.
// Admit only the reviewed graph. A different revision requires a new review;
// a syntactically valid program alone is not authorization for these effects.
pub(crate) const FULL_REVISION: &str =
    "784672e17ee79902d5e4301810698b7fdc01a54714b2275c6db0aa1f7ef11e2c";

#[derive(Clone)]
pub(crate) struct SessionProgram {
    graph: Arc<sigil_lang::Program>,
    workspace: Option<Arc<Workspace>>,
}

// Never serialized. Only a fresh print invocation can bind this grant, to
// the first session it opens and the directory selected at launch.
struct Workspace {
    cwd: PathBuf,
    identity: (u64, u64),
    session: OnceLock<(PathBuf, (u64, u64))>,
}

fn identity(dir: &Path) -> Result<(u64, u64)> {
    let meta = dir.symlink_metadata()?;
    ensure!(
        meta.is_dir(),
        "Expected a Sigil workspace or session directory"
    );
    Ok((meta.dev(), meta.ino()))
}

impl SessionProgram {
    pub(super) fn for_workspace(mut self) -> Result<Self> {
        ensure!(
            self.graph
                .agents()
                .get("Coder")
                .is_some_and(|a| a.needs.get("workspace.shell") == Some(&true)),
            "Missing optional shell declaration"
        );
        let cwd = std::env::current_dir()?.canonicalize()?;
        self.workspace = Some(Arc::new(Workspace {
            identity: identity(&cwd)?,
            cwd,
            session: OnceLock::new(),
        }));
        Ok(self)
    }

    pub(super) fn workspace_enabled(&self) -> bool {
        self.workspace.is_some()
    }

    pub(crate) fn check_launch(
        &self,
        control: &crate::control::Control,
        dir: &Path,
        cwd: &Path,
    ) -> Result<()> {
        let workspace = self
            .workspace
            .as_ref()
            .ok_or_else(|| anyhow!("No Sigil workspace grant"))?;
        let (session, bound) = workspace
            .session
            .get()
            .ok_or_else(|| anyhow!("Unbound Sigil session"))?;
        ensure!(
            control.allow_bash
                && !control.interactive
                && control.acp.is_none()
                && control.task.is_none()
                && control.check_dir.is_none()
                && session == dir
                && identity(dir)? == *bound
                && workspace.cwd == cwd
                && std::env::current_dir()?.canonicalize()? == cwd
                && identity(cwd)? == workspace.identity,
            "Sigil workspace grant does not match this session or directory"
        );
        Ok(())
    }

    pub(crate) fn compact(
        &self,
        http: crate::transport::Transport<'_>,
        session: &mut crate::session::Session,
        control: &crate::control::Control,
    ) -> Result<bool> {
        ensure!(
            !self.workspace_enabled(),
            "Manual compaction requires a chat session"
        );
        crate::agent::loopback::compact_session(&self.graph, http, session, control)
    }
}

pub(super) fn session_file() -> impl clap::builder::TypedValueParser<Value = SessionProgram> {
    use clap::builder::{PathBufValueParser, TypedValueParser};
    use sha2::{Digest, Sha256};
    PathBufValueParser::new().try_map(|path| -> Result<SessionProgram> {
        let bytes = read(File::open(path)?)?;
        ensure!(
            crate::session::hex(&Sha256::digest(&bytes)) == FULL_REVISION,
            "Session mode requires the reviewed benchmarks/sigil/coder.sgl revision"
        );
        let program = sigil_lang::load(std::str::from_utf8(&bytes)?)?;
        Ok(SessionProgram {
            graph: Arc::new(program),
            workspace: None,
        })
    })
}

// New sessions inherit today's policy, but a resume uses the saved settings.
// Validate before the host creates or reopens the session and runs its hooks.
pub(crate) fn check_profile(
    cli: &crate::Cli,
    route: &crate::config::Route,
    settings: &serde_json::Value,
) -> Result<()> {
    if cli.session_program.is_some() {
        ensure!(
            route.provider == crate::config::RESPONSES,
            "Sigil sessions require the Responses provider"
        );
        ensure!(
            crate::control::Control::policy(cli, settings)? == crate::agent::context::Policy::Full,
            "Sigil sessions require Full"
        );
    }
    Ok(())
}

// Check again on each prompt: terminal resume and ACP reload can change the
// route or policy. Never turn a rejected graph selection into a native run.
pub(crate) fn check_session(
    control: &crate::control::Control,
    route: &crate::config::Route,
    session: &crate::session::Session,
) -> Result<ToolGrant> {
    if let Some(program) = &control.session_program {
        ensure!(
            route.provider == crate::config::RESPONSES,
            "Sigil sessions require the Responses provider"
        );
        ensure!(
            control.context_policy == crate::agent::context::Policy::Full,
            "Sigil sessions require Full"
        );
        if let Some(workspace) = &program.workspace {
            ensure!(
                session.record.agent && !session.resumed,
                "Expected a fresh Sigil agent session"
            );
            if workspace.session.get().is_none() {
                let id = identity(&session.dir.0)?;
                workspace
                    .session
                    .get_or_init(|| (session.dir.0.clone(), id));
            }
            program.check_launch(control, &session.dir.0, &session.record.cwd)?;
            return Ok(ToolGrant::Workspace);
        }
        ensure!(
            !session.record.agent && !control.allow_bash,
            "Sigil sessions do not allow tools"
        );
    }
    Ok(ToolGrant::Denied)
}

pub(crate) fn run_turn(
    store: &crate::auth::Store,
    settings: &serde_json::Value,
    route: &crate::config::Route,
    oauth: &crate::oauth::OpenAi,
    session: &mut crate::session::Session,
    limit: u32,
    control: &crate::control::Control,
) -> Result<String> {
    match &control.session_program {
        None => crate::agent::run(store, settings, route, oauth, session, limit, control),
        Some(program) => crate::agent::loopback::run_session(
            &program.graph,
            store,
            settings,
            route,
            oauth,
            session,
            limit.min(64),
            control,
        ),
    }
}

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
    #[arg(long, requires = "loopback_task", conflicts_with = "loopback_policy")]
    loopback_steering: bool,
    /// Local fake Responses server at 127.0.0.1 (no credentials)
    #[arg(long, requires = "loopback_task")]
    loopback_port: Option<std::num::NonZeroU16>,
    /// Fixture-only context, compaction, pricing, limits and tool progress settings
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
                } else if opts.loopback_tools && opts.loopback_steering {
                    crate::agent::loopback::Fixture::SteeredTools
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
