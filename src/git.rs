//! Git commands and explicit linked worktree operations.

// Rust guideline compliant 2026-08-12

use crate::auth::Store;
use anyhow::{Context, Result, bail, ensure};
use clap::Subcommand;
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};
use uuid::Uuid;

#[derive(Subcommand)]
pub enum Action {
    Status,
    Diff {
        #[arg(long)]
        staged: bool,
    },
    /// Commit only the currently staged changes
    Commit {
        #[arg(short, long)]
        message: String,
    },
    /// Push the current branch, setting up tracking for a single remote by default
    Push,
}

#[derive(Subcommand)]
pub enum Worktree {
    List,
    Add {
        branch: String,
        #[arg(long)]
        base: Option<String>,
    },
    /// Merge this linked branch into a clean main worktree
    Merge,
    /// Remove a clean linked checkout and retain its branch
    Remove {
        path: PathBuf,
    },
}

pub fn git(cwd: &Path, args: &[&str]) -> Result<String> {
    let out = Command::new("git")
        .current_dir(cwd)
        .args(args)
        .output()
        .context("Cannot run git")?;
    ensure!(
        out.status.success(),
        "git {} failed. {}",
        args[0],
        String::from_utf8_lossy(&out.stderr).trim()
    );
    // Git terminates path records with one LF. Earlier whitespace belongs
    // to the path or the final line of the patch.
    let mut text = String::from_utf8(out.stdout)?;
    if text.ends_with('\n') {
        text.pop();
    }
    Ok(text)
}

fn push(cwd: &Path) -> Result<String> {
    // Leave configured push behavior to Git. For an unconfigured first
    // push, enable tracking only when there is a single destination.
    let branch = git(cwd, &["branch", "--show-current"])?;
    let branch_config = format!("branch.{branch}.");
    let config = git(cwd, &["config", "--name-only", "--list"])?;
    if branch.is_empty()
        || config.lines().any(|key| {
            matches!(
                key,
                "push.default" | "push.autosetupremote" | "remote.pushdefault"
            ) || matches!(
                key.strip_prefix(&branch_config),
                Some("remote" | "pushremote" | "merge")
            ) || (key.starts_with("remote.")
                && (key.ends_with(".push") || key.ends_with(".mirror")))
        })
    {
        return git(cwd, &["push"]);
    }
    let remote = git(cwd, &["remote"])?;
    if remote.is_empty() || remote.contains('\n') {
        return git(cwd, &["push"]);
    }
    let urls = git(
        cwd,
        &["remote", "get-url", "--push", "--all", "--", &remote],
    )?;
    if urls.lines().count() != 1 {
        return git(cwd, &["push"]);
    }
    git(
        cwd,
        &[
            "push",
            "--set-upstream",
            "--",
            &remote,
            &format!("refs/heads/{branch}"),
        ],
    )
}

pub fn run(action: Action) -> Result<()> {
    let cwd = Path::new(".");
    let text = match action {
        Action::Status => git(cwd, &["status", "--short", "--branch"])?,
        Action::Diff { staged: true } => git(cwd, &["diff", "--staged"])?,
        Action::Diff { staged: false } => git(cwd, &["diff"])?,
        Action::Commit { message } => git(cwd, &["commit", "-m", &message])?,
        Action::Push => push(cwd)?,
    };
    if !text.is_empty() {
        ui_println!("{text}");
    }
    Ok(())
}

fn root() -> Result<PathBuf> {
    Ok(PathBuf::from(git(Path::new("."), &["rev-parse", "--show-toplevel"])?).canonicalize()?)
}

pub fn add(store: &Store, branch: &str, base: Option<&str>) -> Result<PathBuf> {
    let root = root()?;
    ensure!(
        !branch.starts_with('-') && !branch.is_empty() && branch.len() <= 200,
        "Invalid branch name"
    );
    ensure!(
        git(&root, &["check-ref-format", "--branch", branch])? == branch,
        "Invalid branch name"
    );
    let reference = base.unwrap_or("HEAD");
    ensure!(!reference.starts_with('-'), "Invalid base");
    let commit = git(
        &root,
        &[
            "rev-parse",
            "--verify",
            "--end-of-options",
            &format!("{reference}^{{commit}}"),
        ],
    )?;
    let slug: String = branch
        .chars()
        .take(60)
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '-' })
        .collect();
    let dir = store
        .0
        .canonicalize()?
        .join("worktrees")
        .join(root.file_name().context("Missing repository name")?);
    std::fs::create_dir_all(&dir)?;
    let path = dir.join(format!(
        "{slug}-{}",
        &Uuid::new_v4().simple().to_string()[..8]
    ));
    git(
        &root,
        &[
            "worktree",
            "add",
            "-b",
            branch,
            path.to_str().context("Worktree path must be UTF-8")?,
            &commit,
        ],
    )?;
    Ok(path)
}

fn clean(path: &Path) -> Result<()> {
    ensure!(
        git(path, &["rev-parse", "--verify", "MERGE_HEAD"]).is_err(),
        "Finish the merge already in progress in {} first.",
        path.display()
    );
    ensure!(
        git(path, &["status", "--porcelain", "--untracked-files=normal"])?.is_empty(),
        "Uncommitted changes in {}. Commit or stash them first.",
        path.display()
    );
    ensure!(
        !git(path, &["branch", "--show-current"])?.is_empty(),
        "Detached HEAD in {}",
        path.display()
    );
    Ok(())
}

fn check_sessions(store: &Store, checkout: &Path) -> Result<()> {
    // Unused sessions are hidden by the picker, but can still be resumed
    // explicitly. A damaged provider configuration must not hide one either.
    let sessions = store.sessions()?;
    if !sessions.try_exists()? {
        return Ok(());
    }
    for entry in fs::read_dir(sessions)? {
        let entry = entry?;
        if !entry.file_type()?.is_dir() {
            continue;
        }
        let path = entry.path().join("session.json");
        match path.symlink_metadata() {
            Ok(meta) => ensure!(meta.is_file(), "Invalid session metadata"),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) => return Err(e.into()),
        }
        let session: serde_json::Value = serde_json::from_slice(&fs::read(&path)?)
            .with_context(|| format!("Cannot verify {}", path.display()))?;
        if let Some(cwd) = session["cwd"].as_str() {
            let cwd = Path::new(cwd);
            ensure!(
                !cwd.starts_with(checkout)
                    && !cwd.canonicalize().is_ok_and(|p| p.starts_with(checkout)),
                "Move session {} to trash before removing its worktree",
                entry.file_name().to_string_lossy()
            );
        }
    }
    Ok(())
}

pub fn worktree(store: &Store, action: Worktree) -> Result<()> {
    let root = root()?;
    match action {
        Worktree::List => ui_println!("{}", git(&root, &["worktree", "list"])?),
        Worktree::Add { branch, base } => {
            ui_println!("{}", add(store, &branch, base.as_deref())?.display())
        }
        Worktree::Remove { path } => {
            let path = path.canonicalize()?;
            ensure!(path != root, "Remove a linked worktree from outside it");
            clean(&path)?;
            check_sessions(store, &path)?;
            git(
                &root,
                &[
                    "worktree",
                    "remove",
                    "--",
                    path.to_str().context("Invalid path")?,
                ],
            )?;
        }
        Worktree::Merge => {
            let list = git(&root, &["worktree", "list", "--porcelain", "-z"])?;
            let main = PathBuf::from(
                list.split('\0')
                    .next()
                    .and_then(|s| s.strip_prefix("worktree "))
                    .context("No main worktree")?,
            )
            .canonicalize()?;
            ensure!(main != root, "Run this in the linked worktree");
            clean(&main)?;
            clean(&root)?;
            let branch = git(&root, &["branch", "--show-current"])?;
            let commit = git(&root, &["rev-parse", "HEAD"])?;
            // Resolve conflicts without moving HEAD or leaving an unfinished merge.
            git(&main, &["merge-tree", "--write-tree", "HEAD", &commit])
                .context("Branches cannot be merged cleanly")?;
            if let Err(e) = git(&main, &["merge", "--no-ff", "--no-edit", &commit]) {
                if git(&main, &["rev-parse", "--verify", "MERGE_HEAD"]).is_ok() {
                    git(&main, &["merge", "--abort"])?;
                }
                bail!("{e}");
            }
            ui_println!("Merged {branch} into {}", main.display());
        }
    }
    Ok(())
}
