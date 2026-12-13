//! Git commands and explicit linked worktree operations.

// Rust guideline compliant 2026-08-12

use crate::auth::Store;
use anyhow::{Context, Result, bail, ensure};
use clap::Subcommand;
use std::{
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
    /// Push the current branch to its upstream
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
    Ok(String::from_utf8(out.stdout)?.trim_end().to_owned())
}

pub fn run(action: Action) -> Result<()> {
    let cwd = Path::new(".");
    let text = match action {
        Action::Status => git(cwd, &["status", "--short", "--branch"])?,
        Action::Diff { staged: true } => git(cwd, &["diff", "--staged"])?,
        Action::Diff { staged: false } => git(cwd, &["diff"])?,
        Action::Commit { message } => git(cwd, &["commit", "-m", &message])?,
        Action::Push => git(cwd, &["push"])?,
    };
    ui_println!("{text}");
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
        git(path, &["status", "--porcelain"])?.is_empty(),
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
