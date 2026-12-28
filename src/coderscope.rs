//! Explicitly request the installed viewer's local session browser.

// Rust guideline compliant 2026-08-12

pub(crate) mod terminal;

#[derive(Clone, Copy, PartialEq, Eq, clap::ValueEnum)]
pub(crate) enum Mode {
    On,
    Off,
}

use anyhow::{Context, Result, ensure};
use nix::unistd::{Uid, User};
use std::{
    env, fs,
    os::unix::{fs::MetadataExt, process::CommandExt},
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

// Do not consult PATH, HOME, project settings, or a binary beside a development
// build of Coder. Only accept an installation under the account's real home or
// a system prefix. Check both sides of package-manager links.
fn trusted(path: &Path, workspace: &Path, uid: u32) -> bool {
    if !path.is_absolute() || path.starts_with(workspace) {
        return false;
    }
    path.ancestors().all(|part| {
        fs::symlink_metadata(part).is_ok_and(|m| {
            (m.uid() == uid || m.uid() == 0)
                && (m.is_symlink() || m.mode() & 0o022 == 0)
                && (m.is_symlink()
                    || if part == path {
                        m.is_file() && m.mode() & 0o111 != 0 && m.mode() & 0o6000 == 0
                    } else {
                        m.is_dir()
                    })
        })
    })
}

fn installed(home: &Path, cwd: &Path, uid: u32) -> Option<PathBuf> {
    let prefixes = [
        home.join(".cargo"),
        home.join(".local"),
        PathBuf::from("/opt/homebrew"),
        PathBuf::from("/usr/local"),
        PathBuf::from("/usr"),
    ];
    for prefix in &prefixes {
        for name in ["coder-scope", "coderscope"] {
            let path = prefix.join("bin").join(name);
            if let Ok(target) = path.canonicalize()
                && (target == path
                    || (matches!(prefix.to_str(), Some("/opt/homebrew" | "/usr/local"))
                        && target.starts_with(prefix.join("Cellar"))))
                && trusted(&path, cwd, uid)
                && trusted(&target, cwd, uid)
            {
                return Some(target);
            }
        }
    }
    None
}

fn viewer(exe: &Path, home: &Path, root: Option<&Path>) -> Command {
    let mut cmd = Command::new(exe);
    cmd.current_dir("/")
        .process_group(0)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .env_clear()
        .env("HOME", home);
    if let Some(root) = root {
        cmd.arg("--sessions").env("CODER_HOME", root);
    }
    // Only the desktop connection and locale, not API keys, session grants,
    // dynamic loader settings, project configuration, or shell startup files.
    for key in [
        "DISPLAY",
        "WAYLAND_DISPLAY",
        "XDG_RUNTIME_DIR",
        "XAUTHORITY",
        "LANG",
        "LC_ALL",
    ] {
        if let Some(value) = env::var_os(key) {
            cmd.env(key, value);
        }
    }
    cmd
}

fn executable() -> Result<(PathBuf, PathBuf)> {
    let uid = Uid::effective();
    let account = User::from_uid(uid)?.context("Cannot resolve the local desktop account")?;
    let here = env::current_dir()?.canonicalize()?;
    // Running from the home directory should not hide ~/.cargo/bin. Never
    // classify a checked-out repository (including its parent) as an install.
    let cwd = here
        .ancestors()
        .find(|dir| dir.join(".git").exists())
        .unwrap_or_else(|| {
            if here == account.dir || here == Path::new("/") {
                Path::new(".")
            } else {
                &here
            }
        });
    let exe = installed(&account.dir, cwd, uid.as_raw()).context(
        "Coder Scope not found in a trusted location. Run `make install-scope` from a trusted Coder checkout.",
    )?;
    #[cfg(target_os = "linux")]
    ensure!(
        env::var_os("DISPLAY").is_some() || env::var_os("WAYLAND_DISPLAY").is_some(),
        "Coder Scope needs a local graphical display"
    );
    Ok((exe, account.dir))
}

// Only the chat fallback needs guidance. Shell launches and live relay
// reconnects also call open(), but neither indicates a missing chat graph.
pub(crate) fn browse(store: &crate::auth::Store, args: &str) -> Result<()> {
    ensure!(args.is_empty(), "Use /coderscope without arguments");
    ui_println!("This chat has no live graph. You can still browse saved sessions.");
    ui_println!("Live graphs require a local Sigil program. From the Coder repository, run:");
    ui_println!("  coder --session-program benchmarks/sigil/coder.sgl --scope on");
    open(Some(&store.0))
}

pub(crate) fn open(root: Option<&Path>) -> Result<()> {
    let root = match root {
        Some(path) => path.to_owned(),
        None => env::var_os("CODER_HOME")
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
            .unwrap_or(env::home_dir().context("Set CODER_HOME")?.join(".coder")),
    };
    let root = std::path::absolute(root)?;
    if scope_window::focus(&root)
        .context("Scope requires a private, owner-only Coder home and a safe window lock")?
    {
        ui_println!("Requested Sessions refresh in Coder Scope");
        return Ok(());
    }
    let (exe, home) = executable()?;
    ensure!(!root.is_symlink(), "Use a local Coder home, not a symlink");
    let mut child = viewer(&exe, &home, Some(&root))
        .spawn()
        .context("Cannot start Coder Scope")?;
    // Interactive commands must neither wait for the window nor leave zombies.
    std::thread::Builder::new()
        .name("scope-reaper".into())
        .spawn(move || {
            let _ = child.wait();
        })?;
    ui_println!("Requested Coder Scope · Sessions");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::{PermissionsExt, symlink};

    #[test]
    fn discovery_rejects_workspace_redirects_and_writable_installations() {
        let dir = tempfile::tempdir().unwrap();
        let home = dir.path();
        fs::set_permissions(home, fs::Permissions::from_mode(0o700)).unwrap();
        assert!(!scope_window::focus(home).unwrap());
        let mut lease = scope_window::Lease::acquire(home).unwrap().unwrap();
        open(Some(home)).unwrap();
        assert!(lease.requested());
        drop(lease);
        assert!(!scope_window::focus(home).unwrap());
        let bin = home.join(".cargo/bin");
        fs::create_dir_all(&bin).unwrap();
        let exe = bin.join("coder-scope");
        fs::write(&exe, b"fixture").unwrap();
        fs::set_permissions(&exe, fs::Permissions::from_mode(0o755)).unwrap();
        let uid = Uid::effective().as_raw();
        let project = home.join("project");
        assert!(!trusted(&exe, home, uid));
        fs::set_permissions(&exe, fs::Permissions::from_mode(0o777)).unwrap();
        assert!(!trusted(&exe, &project, uid));
        fs::rename(&exe, &project).unwrap();
        symlink(&project, &exe).unwrap();
        assert_ne!(installed(home, &project, uid), Some(project));
        let cmd = viewer(&exe, home, Some(home));
        assert_eq!(cmd.get_args().collect::<Vec<_>>(), ["--sessions"]);
        assert!(cmd.get_envs().all(|(key, _)| !matches!(
            key.to_str(),
            Some("PATH" | "CODER_SESSION" | "OPENAI_API_KEY")
        )));
    }
}
