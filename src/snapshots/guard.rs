//! Protect nested repositories and keep large files out of the shadow index.

// Rust guideline compliant 2026-08-12

use super::{Store, run, shadow};
use anyhow::{Result, ensure};
use std::{
    collections::HashSet,
    ffi::{OsStr, OsString},
    fs,
    io::{ErrorKind, Write},
    os::unix::ffi::{OsStrExt, OsStringExt},
    path::{Component, Path, PathBuf},
    process::Command,
};

fn exclude(path: &OsStr) -> OsString {
    let mut bytes = b":(exclude,literal)".to_vec();
    bytes.extend(path.as_bytes());
    OsString::from_vec(bytes)
}

/// Keep repeated checkpoints from staging files that shrink later. Gitignore
/// uses lines, so names containing newlines are excluded by pathspec only.
pub(super) fn stage(dir: &Store, repo: &Store, home: Option<&Path>) -> Result<()> {
    let mut exclusions = vec![exclude(OsStr::new("external")), exclude(OsStr::new(".git"))];
    if let Some(home) = home {
        exclusions.push(exclude(home.as_os_str()));
    }
    let others = run(shadow(dir)?
        .args([
            "ls-files",
            "--others",
            "--exclude-standard",
            "-z",
            "--",
            ".",
        ])
        .args(&exclusions))?;
    let mut patterns = Vec::new();
    for name in others.split(|b| *b == 0).filter(|s| !s.is_empty()) {
        let path = Path::new(OsStr::from_bytes(name));
        if let Some(folder) = name.strip_suffix(b"/") {
            // An embedded repo without a first commit cannot be staged as a gitlink.
            if !super::output(Command::new("git").current_dir(path).args([
                "-c",
                "core.fsmonitor=false",
                "rev-parse",
                "--verify",
                "-q",
                "HEAD",
            ]))?
            .status
            .success()
            {
                exclusions.push(exclude(OsStr::from_bytes(folder)));
            }
        } else if fs::symlink_metadata(path).is_ok_and(|m| m.is_file() && m.len() > 1024 * 1024) {
            if name.contains(&b'\n') || name.contains(&b'\r') {
                exclusions.push(exclude(path.as_os_str()));
                continue;
            }
            patterns.extend(b"\n/");
            for &b in name {
                if b"*?[]\\!# ".contains(&b) {
                    patterns.push(b'\\');
                }
                patterns.push(b);
            }
        }
    }
    if !patterns.is_empty() {
        patterns.push(b'\n');
        let info = repo.0.join("info");
        let file = info.join("exclude");
        ensure!(
            !info.is_symlink() && !file.is_symlink(),
            "Invalid snapshot exclusions"
        );
        fs::create_dir_all(info)?;
        fs::OpenOptions::new()
            .append(true)
            .create(true)
            .open(file)?
            .write_all(&patterns)?;
    }
    run(shadow(dir)?.args(["add", "-A", "--", "."]).args(exclusions))?;
    Ok(())
}

fn directory(path: &Path) -> Result<bool> {
    match fs::symlink_metadata(path) {
        Ok(m) => Ok(m.is_dir()),
        Err(e) if matches!(e.kind(), ErrorKind::NotFound | ErrorKind::NotADirectory) => Ok(false),
        Err(e) => Err(e.into()),
    }
}

fn check(path: &Path) -> Result<()> {
    match fs::symlink_metadata(path.join(".git")) {
        Ok(_) => anyhow::bail!(
            "Cannot restore files. Found a nested Git repository at {}. No files were changed. Checkpoints were kept.",
            crate::terminal::clean(&path.to_string_lossy())
        ),
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(()),
        Err(e) => Err(e.into()),
    }
}

/// Check every path in the patch before allowing any worktree changes.
/// A former ordinary file may now be inside a new repository, or the
/// directory replacing it may contain one. Never traverse symlinks.
pub(super) fn restore<'a>(paths: impl IntoIterator<Item = &'a PathBuf>) -> Result<()> {
    let mut checked = HashSet::new();
    for path in paths {
        ensure!(
            !path.as_os_str().is_empty()
                && !path.starts_with("external")
                && path.components().all(|c| matches!(c, Component::Normal(n) if !n.as_bytes().eq_ignore_ascii_case(b".git"))),
            "Invalid snapshot path"
        );
        let mut prefix = PathBuf::new();
        for component in path.components() {
            prefix.push(component);
            if !directory(&prefix)? {
                break;
            }
            if checked.insert(prefix.clone()) {
                check(&prefix)?;
            }
            if &prefix == path {
                let mut stack = vec![prefix.clone()];
                while let Some(parent) = stack.pop() {
                    for entry in fs::read_dir(parent)? {
                        let entry = entry?;
                        if entry.file_type()?.is_dir() {
                            check(&entry.path())?;
                            stack.push(entry.path());
                        }
                    }
                }
            }
        }
    }
    Ok(())
}
