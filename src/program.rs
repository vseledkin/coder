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
    authority: Authority,
}

// This assertion never changes a route. Omission preserves the original
// Responses-only contract, including existing Responses gateway settings.
#[derive(Clone, Copy, clap::ValueEnum)]
pub(super) enum TaskProvider {
    OpenaiChat,
    Anthropic,
}

// A server template cannot execute tools. Each editor session receives
// its own binding under the ACP lease, never a shared first-chat grant.
#[derive(Clone)]
enum Authority {
    Chat,
    Task(TaskProvider),
    EditorTemplate { allow_mcp: bool },
    TerminalTemplate { cwd: PathBuf, identity: (u64, u64) },
    Bound(Arc<Workspace>),
}

#[derive(Clone)]
struct Editor {
    sid: String,
    binding: Option<crate::mcp::editor::Binding>,
}

#[derive(Clone)]
enum Host {
    Print,
    Editor(Editor),
    Terminal {
        sid: String,
        route: Box<crate::config::Route>,
        connection: serde_json::Value,
    },
}

#[derive(Clone)]
struct Workspace {
    host: Host,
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

impl Workspace {
    fn check_paths(&self, dir: &Path, cwd: &Path) -> Result<()> {
        let (session, bound) = self
            .session
            .get()
            .ok_or_else(|| anyhow!("Unbound Sigil session"))?;
        ensure!(
            session == dir
                && identity(dir)? == *bound
                && self.cwd == cwd
                && identity(cwd)? == self.identity,
            "Sigil workspace grant does not match this session or directory"
        );
        match &self.host {
            Host::Print => (),
            Host::Editor(editor) => editor
                .binding
                .as_ref()
                .ok_or_else(|| anyhow!("Missing editor binding"))?
                .verify(dir)?,
            Host::Terminal {
                sid,
                route,
                connection,
            } => {
                // Foreground shell workers can run before the next idle
                // refresh. Never trust the saved agent bit as permission.
                let saved = crate::history::Record::load(&crate::auth::Store(dir.to_owned()))?;
                ensure!(
                    saved.id == *sid
                        && saved.cwd == cwd
                        && saved.config["connection_id"] == *connection
                        && saved.route.provider == crate::config::RESPONSES
                        && route.permits_refresh(&saved.route),
                    "Sigil terminal grant does not match this chat or connection"
                );
            }
        }
        Ok(())
    }
}

impl SessionProgram {
    fn check_declaration(&self) -> Result<()> {
        ensure!(
            self.graph
                .agents()
                .get("Coder")
                .is_some_and(|a| a.needs.get("workspace.shell") == Some(&true)),
            "Missing optional shell declaration"
        );
        Ok(())
    }

    pub(super) fn for_task(mut self, provider: Option<TaskProvider>) -> Self {
        if let Some(protocol) = provider {
            self.authority = Authority::Task(protocol);
        }
        self
    }

    fn check_route(&self, route: &crate::config::Route) -> Result<()> {
        use crate::config::{ANTHROPIC, CHAT, RESPONSES};
        if let Authority::Task(protocol) = self.authority {
            let expected = match protocol {
                TaskProvider::OpenaiChat => CHAT,
                TaskProvider::Anthropic => ANTHROPIC,
            };
            ensure!(
                route.provider == expected
                    && route.gateway.is_null()
                    && matches!(route.mode.as_str(), "auto" | "api_key" | "none"),
                "Sigil task requires a direct {expected} route matching --program-provider"
            );
        } else {
            ensure!(
                route.provider == RESPONSES,
                "Sigil sessions require the Responses provider"
            );
        }
        Ok(())
    }

    pub(super) fn for_workspace(mut self) -> Result<Self> {
        self.check_declaration()?;
        let cwd = std::env::current_dir()?.canonicalize()?;
        self.authority = Authority::Bound(Arc::new(Workspace {
            host: Host::Print,
            identity: identity(&cwd)?,
            cwd,
            session: OnceLock::new(),
        }));
        Ok(self)
    }

    pub(super) fn for_terminal(mut self) -> Result<Self> {
        self.check_declaration()?;
        let cwd = std::env::current_dir()?.canonicalize()?;
        self.authority = Authority::TerminalTemplate {
            identity: identity(&cwd)?,
            cwd,
        };
        Ok(self)
    }

    // A new chat, fork, resume or connection switch always attenuates the
    // original launch to chat. Never look up another terminal's saved consent.
    pub(crate) fn select_terminal(
        &self,
        session: &crate::session::Session,
        launch: bool,
    ) -> Result<Self> {
        let authority = match &self.authority {
            Authority::TerminalTemplate {
                cwd,
                identity: expected,
            } if launch => {
                ensure!(
                    crate::terminal::enabled()
                        && !session.resumed
                        && session.record.interactive()
                        && *cwd == session.record.cwd
                        && identity(cwd)? == *expected,
                    "Expected a fresh Sigil terminal session in the launch directory"
                );
                Authority::Bound(Arc::new(Workspace {
                    host: Host::Terminal {
                        sid: session.record.id.clone(),
                        route: Box::new(session.record.route.clone()),
                        connection: session.record.config["connection_id"].clone(),
                    },
                    cwd: cwd.clone(),
                    identity: *expected,
                    session: OnceLock::from((session.dir.0.clone(), identity(&session.dir.0)?)),
                }))
            }
            Authority::TerminalTemplate { .. } | Authority::Chat => Authority::Chat,
            _ => anyhow::bail!("Cannot transfer a Sigil grant to the terminal"),
        };
        Ok(Self {
            graph: self.graph.clone(),
            authority,
        })
    }

    pub(crate) fn terminal_bound(&self) -> bool {
        matches!(&self.authority, Authority::Bound(w) if matches!(w.host, Host::Terminal {..}))
    }

    pub(super) fn workspace_enabled(&self) -> bool {
        !matches!(self.authority, Authority::Chat | Authority::Task(_))
    }

    pub(super) fn for_editor(mut self, allow_mcp: bool) -> Result<Self> {
        self.check_declaration()?;
        self.authority = Authority::EditorTemplate { allow_mcp };
        Ok(self)
    }

    pub(crate) fn accepts_editor_mcp(&self) -> bool {
        matches!(
            self.authority,
            Authority::EditorTemplate { allow_mcp: true }
        )
    }

    pub(crate) fn bind_editor(&self, sid: &str, cwd: &Path, dir: &Path) -> Result<Self> {
        match self.authority {
            Authority::Chat => Ok(self.clone()),
            Authority::EditorTemplate { .. } => Ok(Self {
                graph: self.graph.clone(),
                authority: Authority::Bound(Arc::new(Workspace {
                    host: Host::Editor(Editor {
                        sid: sid.to_owned(),
                        binding: None,
                    }),
                    cwd: cwd.to_owned(),
                    identity: identity(cwd)?,
                    session: OnceLock::from((dir.to_owned(), identity(dir)?)),
                })),
            }),
            Authority::Task(_) | Authority::Bound(_) | Authority::TerminalTemplate { .. } => {
                anyhow::bail!("Cannot transfer a Sigil grant")
            }
        }
    }

    // Only a marker returned by the host's broker publisher can be pinned.
    // After cancellation the socket changes, never the registration or lease.
    pub(crate) fn pin_editor(&mut self, binding: crate::mcp::editor::Binding) -> Result<()> {
        match &mut self.authority {
            Authority::Chat => Ok(()),
            Authority::Task(_)
            | Authority::EditorTemplate { .. }
            | Authority::TerminalTemplate { .. } => {
                anyhow::bail!("Unbound Sigil editor grant")
            }
            Authority::Bound(workspace) => {
                let Host::Editor(editor) = &mut Arc::make_mut(workspace).host else {
                    anyhow::bail!("Expected editor grant")
                };
                ensure!(
                    editor
                        .binding
                        .as_ref()
                        .is_none_or(|prior| prior.same_names(&binding)),
                    "Sigil editor registration changed"
                );
                editor.binding = Some(binding);
                Ok(())
            }
        }
    }

    pub(crate) fn check_editor(&self, sid: &str, cwd: &Path, dir: &Path) -> Result<()> {
        match &self.authority {
            Authority::Chat => Ok(()),
            Authority::Task(_)
            | Authority::EditorTemplate { .. }
            | Authority::TerminalTemplate { .. } => {
                anyhow::bail!("Unbound Sigil editor grant")
            }
            Authority::Bound(workspace) => {
                ensure!(
                    matches!(&workspace.host, Host::Editor(e) if e.sid == sid),
                    "Wrong Sigil editor session"
                );
                workspace.check_paths(dir, cwd)
            }
        }
    }

    pub(crate) fn check_launch(
        &self,
        control: &crate::control::Control,
        dir: &Path,
        cwd: &Path,
    ) -> Result<()> {
        let Authority::Bound(workspace) = &self.authority else {
            anyhow::bail!("No Sigil workspace grant");
        };
        let host_matches = match (&workspace.host, &control.acp) {
            (Host::Print, None) if !control.interactive => {
                std::env::current_dir()?.canonicalize()? == cwd
            }
            (Host::Terminal { .. }, None) if control.interactive => {
                std::env::current_dir()?.canonicalize()? == cwd
            }
            (Host::Editor(editor), Some(sink)) if !control.interactive => {
                editor.sid == sink.sid && sink.cwd == cwd
            }
            _ => false,
        };
        ensure!(
            control.allow_bash
                && control.task.is_none()
                && control.check_dir.is_none()
                && host_matches,
            "Sigil workspace grant does not match this session or directory"
        );
        workspace.check_paths(dir, cwd)
    }

    pub(crate) fn compact(
        &self,
        http: crate::transport::Transport<'_>,
        session: &mut crate::session::Session,
        control: &crate::control::Control,
    ) -> Result<bool> {
        ensure!(
            !self.workspace_enabled() || self.terminal_bound(),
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
            authority: Authority::Chat,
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
    if let Some(program) = &cli.session_program {
        program.check_route(route)?;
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
        program.check_route(route)?;
        ensure!(
            control.context_policy == crate::agent::context::Policy::Full,
            "Sigil sessions require Full"
        );
        if let Authority::Bound(workspace) = &program.authority {
            let selected = match &workspace.host {
                Host::Editor(editor) => editor.sid == session.record.id,
                Host::Print => !session.resumed,
                Host::Terminal {
                    sid,
                    route: original,
                    connection,
                } => {
                    ensure!(
                        sid == &session.record.id
                            && original.permits_refresh(route)
                            && *connection == session.record.config["connection_id"]
                            && control.interactive
                            && control.acp.is_none()
                            && session.record.agent == control.allow_bash,
                        "Sigil terminal grant does not match this chat or connection"
                    );
                    if !control.allow_bash {
                        workspace.check_paths(&session.dir.0, &session.record.cwd)?;
                        return Ok(ToolGrant::Denied);
                    }
                    true
                }
            };
            ensure!(
                session.record.agent && selected,
                "Expected the selected Sigil agent session"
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
        let tool_free = match program.authority {
            Authority::Chat => true,
            Authority::Task(_) => {
                control.task.is_some() && control.acp.is_none() && !control.interactive
            }
            _ => false,
        };
        ensure!(
            tool_free && !session.record.agent && !control.allow_bash,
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
            limit.min(sigil_runtime::text::MAX_TURNS),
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
