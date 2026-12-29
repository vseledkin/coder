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

    #[test]
    fn window_focus() {
        use scope_window::{Lease, focus};
        use std::io::ErrorKind;

        fn mode(path: &Path, bits: u32) {
            fs::set_permissions(path, fs::Permissions::from_mode(bits)).unwrap();
            assert!(fs::symlink_metadata(path).unwrap().mode() & 0o777 == bits);
        }

        fn private_home() -> tempfile::TempDir {
            let dir = tempfile::tempdir().unwrap();
            assert!(dir.path().is_absolute());
            mode(dir.path(), 0o700);
            dir
        }

        let mut rows: Vec<[u8; 14]> = Vec::new();
        for case in 0..=6 {
            let owner_dir = private_home();
            let peer_dir = private_home();
            let home = owner_dir.path();
            let lock = home.join(".scope-window");
            let identity = |m: &fs::Metadata| (m.dev(), m.ino());
            let root = identity(&fs::symlink_metadata(home).unwrap());
            assert!(root != identity(&fs::symlink_metadata(peer_dir.path()).unwrap()));
            let mut peer = Lease::acquire(peer_dir.path()).unwrap().unwrap();
            let mut owner = Lease::acquire(home).unwrap().unwrap();
            let metadata = || fs::symlink_metadata(&lock).unwrap();
            let original = identity(&metadata());
            let modified = || metadata().modified().unwrap();
            let start = modified();

            // Fail closed before open can take its viewer-discovery branch.
            let held_open = |_lease: &Lease| {
                let dir = fs::symlink_metadata(home).unwrap();
                assert!(dir.is_dir() && identity(&dir) == root && dir.mode() & 0o777 == 0o700);
                let m = metadata();
                assert!(m.is_file() && identity(&m) == original && m.nlink() == 1);
                assert!(m.uid() == dir.uid() && m.mode() & 0o777 == 0o600 && m.len() == 0);
                let probe = fs::File::options()
                    .read(true)
                    .write(true)
                    .open(&lock)
                    .unwrap();
                assert!(identity(&probe.metadata().unwrap()) == original);
                assert!(matches!(
                    probe.try_lock_shared(),
                    Err(fs::TryLockError::WouldBlock)
                ));
                let ok = open(Some(home)).is_ok();
                assert!(
                    ok && identity(&metadata()) == original && modified() > m.modified().unwrap()
                );
                ok
            };

            let mut opens = 0;
            if matches!(case, 1..=3) {
                opens += u8::from(held_open(&owner));
            }
            if case == 2 {
                opens += u8::from(held_open(&owner));
            }
            let before = modified();
            let denial = match case {
                3 | 4 => {
                    mode(home, 0o710);
                    let result = focus(home);
                    mode(home, 0o700);
                    Some(result)
                }
                5 => {
                    mode(&lock, 0o640);
                    let result = focus(home);
                    mode(&lock, 0o600);
                    Some(result)
                }
                6 => {
                    let alias = home.join("alias");
                    fs::hard_link(&lock, &alias).unwrap();
                    assert!(metadata().nlink() == 2);
                    let result = focus(home);
                    fs::remove_file(alias).unwrap();
                    assert!(metadata().nlink() == 1);
                    Some(result)
                }
                _ => None,
            };
            let denied =
                denial.is_some_and(|r| r.is_err_and(|e| e.kind() == ErrorKind::PermissionDenied));
            assert_eq!(denied, case >= 3);
            assert!(modified() == before);

            let advanced = modified() > start;
            let first = owner.requested();
            let second = owner.requested();
            let peer_first = peer.requested();
            let empty = metadata().len() == 0;
            let same = identity(&metadata()) == original;
            assert_eq!(advanced, opens > 0);
            assert_eq!(first, advanced);
            assert!(!second && !peer_first && empty && same);

            drop(owner);
            let released = focus(home).unwrap();
            assert!(!released && identity(&metadata()) == original && modified() == before);
            let mut next = Lease::acquire(home).unwrap().unwrap();
            let pending = next.requested();
            let reopened = held_open(&next);
            let refreshed = next.requested();
            let peer_again = peer.requested();
            assert!(!pending && reopened && refreshed && !peer_again);
            assert!(metadata().len() == 0 && identity(&metadata()) == original);
            rows.push([
                case,
                opens,
                denied.into(),
                advanced.into(),
                first.into(),
                second.into(),
                peer_first.into(),
                empty.into(),
                same.into(),
                released.into(),
                pending.into(),
                reopened.into(),
                refreshed.into(),
                peer_again.into(),
            ]);
        }
        crate::receipts::observe("windowFocus.json", &rows);
    }
}
