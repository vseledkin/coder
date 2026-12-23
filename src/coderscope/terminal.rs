//! Explicit, one-chat terminal observation. A local relay owns reconnects.

// Rust guideline compliant 2026-08-12

use anyhow::{Result, ensure};
use scope_window::{
    dispatch::{Phase, Visit},
    packet::Packet,
    pair,
};
use sigil_runtime::text::{self, VisitPhase};
use std::{
    cell::{Cell, RefCell},
    io::{self, Write},
    os::unix::{
        fs::MetadataExt,
        net::{UnixListener, UnixStream},
    },
    path::Path,
    process::Child,
    time::{Duration, Instant},
};

/// Owned by one interactive control, never copied to other sessions or workers.
pub(crate) struct Tap {
    stream: RefCell<Option<UnixStream>>,
    high: Cell<u64>,
    start: Instant,
    // This binding stays in Coder; no private identifier enters the socket.
    session: String,
    // Pin the original launch mode, not the mutable /tools switch.
    bash_launch: bool,
}

fn publish(stream: &mut Option<UnixStream>, message: Packet) {
    let Some(writer) = stream else { return };
    let Some(record) = message.encode() else {
        *stream = None;
        return;
    };
    // No retry, buffering, flushing, or waiting. A truncated record invalidates
    // the suffix; EOF without End is a visible interruption in Scope.
    if writer.write(&record).ok() != Some(record.len()) {
        *stream = None;
    }
}

impl Drop for Tap {
    fn drop(&mut self) {
        publish(self.stream.get_mut(), Packet::End);
    }
}

// Observation can follow a grant that check_session already validated. It
// cannot supply a grant or transfer one to a new chat, task or editor.
fn grant_matches(bash_launch: bool, terminal_bound: bool, grant: text::ToolGrant) -> bool {
    use text::ToolGrant::{Denied, Workspace};
    matches!(
        (bash_launch, terminal_bound, grant),
        (false, false, Denied) | (true, true, Denied | Workspace)
    )
}

impl Tap {
    pub(crate) fn permits(
        &self,
        session: &str,
        store: &crate::auth::Store,
        terminal_bound: bool,
        grant: text::ToolGrant,
    ) -> bool {
        if self.stream.borrow().is_none() {
            return false;
        }
        if self.session != session
            || !grant_matches(self.bash_launch, terminal_bound, grant)
            || !no_hooks(store)
        {
            self.stream.borrow_mut().take();
            return false;
        }
        true
    }

    pub(crate) fn totals(&self, meter: &crate::usage::Meter) {
        publish(
            &mut self.stream.borrow_mut(),
            Packet::Totals(meter.scope_totals()),
        );
    }

    pub(crate) fn observe<'a>(
        &self,
        program: &'a sigil_lang::Program,
        turns: u32,
        host: &mut dyn text::Adapter,
    ) -> sigil_runtime::Report<'a> {
        // The pinned graph assigns aliases by source order, independent of map order.
        let mut sites: Vec<_> = program
            .agents()
            .iter()
            .flat_map(|(agent, def)| {
                def.nodes
                    .iter()
                    .map(move |(site, node)| (node.span.start, agent.as_str(), site.as_str()))
            })
            .collect();
        sites.sort_unstable();
        let base = self.high.get();
        let mut stream = self.stream.borrow_mut();
        text::execute_observed(
            program,
            "Coder",
            String::new(),
            turns,
            host,
            &mut |agent, name, id, frame, phase| {
                if stream.is_none() {
                    return;
                }
                let Some(site) = sites.iter().position(|&(_, a, n)| a == agent && n == name) else {
                    *stream = None;
                    return;
                };
                let Some(id) = base.checked_add(id as u64) else {
                    *stream = None;
                    return;
                };
                let frame = if frame == 0 {
                    0
                } else if let Some(frame) = base.checked_add(frame as u64) {
                    frame
                } else {
                    *stream = None;
                    return;
                };
                let phase = match phase {
                    VisitPhase::Running => {
                        self.high.set(id);
                        Phase::Running
                    }
                    VisitPhase::Returned => Phase::Returned,
                    VisitPhase::Failed => Phase::Failed,
                };
                publish(
                    &mut stream,
                    Packet::Visit(
                        Visit {
                            site: site as u32 + 1,
                            id,
                            frame,
                            phase,
                        },
                        u64::try_from(self.start.elapsed().as_micros()).unwrap_or(u64::MAX),
                    ),
                );
            },
        )
    }
}

// Only during explicit, idle startup. Use a short, private temporary directory
// outside the workspace. Never use TMPDIR, CODER_HOME or a caller-supplied path.
fn pair_child(
    workspace: &Path,
    alias: u64,
    launch: impl FnOnce(&Path) -> io::Result<Child>,
) -> Result<UnixStream> {
    let tmp = Path::new("/tmp").canonicalize()?;
    let meta = tmp.symlink_metadata()?;
    ensure!(
        meta.uid() == 0 && meta.mode() & 0o1000 != 0 && !tmp.starts_with(workspace),
        "No safe Scope runtime directory"
    );
    let dir = tempfile::Builder::new()
        .prefix("coder-scope-")
        .permissions(std::os::unix::fs::PermissionsExt::from_mode(0o700))
        .tempdir_in(tmp)?;
    let path = dir.path().join("pair");
    let listener = UnixListener::bind(&path)?;
    listener.set_nonblocking(true)?;
    let mut child = launch(&path)?;
    let deadline = Instant::now() + Duration::from_secs(4);
    let result = (|| -> Result<UnixStream> {
        loop {
            ensure!(Instant::now() < deadline, "Scope startup timed out");
            match listener.accept() {
                Ok((stream, _)) => {
                    // No second connection or public session endpoint. The exact
                    // child is still unreaped throughout peer verification.
                    drop(listener);
                    dir.close()?;
                    let mut socket =
                        pair::authorize(stream, child.id(), crate::program::FULL_REVISION)?;
                    ensure!(child.try_wait()?.is_none(), "Scope exited during pairing");
                    ensure!(
                        alias != 0 && socket.write(&alias.to_be_bytes())? == 8,
                        "Could not initialize Scope relay"
                    );
                    return Ok(socket);
                }
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                    ensure!(child.try_wait()?.is_none(), "Scope failed to start");
                    std::thread::sleep(Duration::from_millis(10));
                }
                Err(e) => return Err(e.into()),
            }
        }
    })();
    if result.is_err() {
        let _ = child.kill();
    }
    std::thread::Builder::new()
        .name("scope-live-reaper".into())
        .spawn(move || {
            let _ = child.wait();
        })?;
    result
}

fn no_hooks(store: &crate::auth::Store) -> bool {
    crate::config::settings(store).is_ok_and(|settings| settings["hooks"].is_null())
}

pub(crate) fn attach(
    cli: &crate::Cli,
    control: &mut crate::control::Control,
    s: &crate::session::Session,
    store: &crate::auth::Store,
) -> Result<()> {
    let program = control.session_program.as_ref();
    let bound = program.is_some_and(|p| p.terminal_bound());
    let reviewed = program.is_some_and(|p| bound || !p.workspace_enabled())
        && cli
            .session_program
            .as_ref()
            .is_some_and(|p| p.workspace_enabled() == cli.allow_bash)
        && control.acp.is_none()
        && control.task.is_none();
    let local = crate::terminal::enabled()
        && control.interactive
        && ["SSH_CONNECTION", "SSH_CLIENT", "SSH_TTY", "CI"]
            .iter()
            .all(|key| std::env::var_os(key).is_none());
    let grant_valid = reviewed
        && crate::program::check_session(control, &s.record.route, s)
            .is_ok_and(|grant| grant_matches(cli.allow_bash, bound, grant));
    ensure!(
        pair::eligible(
            cli.scope != Some(super::Mode::Off),
            reviewed,
            local,
            grant_valid,
            no_hooks(store)
        ),
        "Use a local --session-program chat or --terminal-program agent without hooks or --scope off"
    );
    let (exe, home) = super::executable()?;
    let mut random = [0; 8];
    getrandom::fill(&mut random).map_err(|_| anyhow::anyhow!("Cannot allocate live alias"))?;
    let alias = u64::from_be_bytes(random).max(1);
    let socket = pair_child(&s.record.cwd, alias, |path| {
        super::viewer(&exe, &home, None)
            .env("CODER_HOME", std::path::absolute(&store.0)?)
            .arg("--terminal-view")
            .arg(path)
            .spawn()
    })
    .map_err(|_| anyhow::anyhow!("Could not pair the Scope relay"))?;
    control.scope = Some(Tap {
        stream: RefCell::new(Some(socket)),
        high: Cell::new(0),
        start: Instant::now(),
        session: s.record.id.clone(),
        bash_launch: cli.allow_bash,
    });
    if bound {
        ui_println!("Bash runs as you without a sandbox. Use only trusted workspaces with Scope.");
    }
    ui_println!(
        "Live Scope relay attached · Live {:08x} · read-only",
        alias as u32
    );
    Ok(())
}

#[cfg(test)]
mod tests;
