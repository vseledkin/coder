//! Git commands and explicit linked worktree operations.

// Rust guideline compliant 2026-08-12

mod overlap;
mod registration;

use crate::auth::Store;
use anyhow::{Context, Result, bail, ensure};
use clap::Subcommand;
use std::{
    collections::HashSet,
    ffi::OsStr,
    fs,
    os::unix::fs::MetadataExt,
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

// A Git hook can pass the caller's index and repository to its children.
// Keep transport, author and credential settings intact.
fn isolate(command: &mut Command) {
    for name in [
        "GIT_DIR",
        "GIT_COMMON_DIR",
        "GIT_WORK_TREE",
        "GIT_IMPLICIT_WORK_TREE",
        "GIT_INDEX_FILE",
        "GIT_PREFIX",
        "GIT_OBJECT_DIRECTORY",
        "GIT_ALTERNATE_OBJECT_DIRECTORIES",
        "GIT_SHALLOW_FILE",
        "GIT_GRAFT_FILE",
    ] {
        command.env_remove(name);
    }
}

pub(crate) fn isolate_linked(command: &mut Command, cwd: &Path) {
    if cwd
        .ancestors()
        .find(|dir| dir.join(".git").exists())
        .is_some_and(|root| root.join(".git").is_file())
    {
        isolate(command);
    }
}

pub fn git(cwd: &Path, args: &[&str]) -> Result<String> {
    git_index(cwd, args, None)
}

fn git_index(cwd: &Path, args: &[&str], index: Option<&Path>) -> Result<String> {
    let mut command = Command::new("git");
    isolate(&mut command);
    if let Some(index) = index {
        command.env("GIT_INDEX_FILE", index).args([
            "-c",
            "core.ignoreStat=false",
            "-c",
            "core.sparseCheckout=false",
            "-c",
            "core.fsmonitor=false",
            "-c",
            "core.splitIndex=false",
            "-c",
            "core.hooksPath=/dev/null",
        ]);
    }
    let out = command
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
        !branch.starts_with('-') && !branch.is_empty() && branch.chars().count() <= 200,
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
    let mut dir = store.0.canonicalize()?;
    for part in [
        OsStr::new("worktrees"),
        root.file_name().context("Missing repository name")?,
    ] {
        dir.push(part);
        match fs::create_dir(&dir) {
            Ok(()) => (),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                ensure!(
                    dir.symlink_metadata()?.is_dir(),
                    "Invalid worktree directory"
                );
            }
            Err(e) => return Err(e.into()),
        }
    }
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

// Use the actual repository and checkout, not just a saved pathname or
// an old registration left by a directory that was moved out of band.
fn verify_link(project: &Path, checkout: &Path) -> Result<()> {
    let stale = "The linked worktree is no longer registered for this project";
    let link = checkout.join(".git");
    ensure!(
        checkout.canonicalize()? == checkout && link.symlink_metadata()?.is_file(),
        "{stale}"
    );
    let listing = git(project, &["worktree", "list", "--porcelain", "-z"])?;
    ensure!(
        registration::listed(
            &listing,
            checkout.to_str().context("Invalid worktree path")?
        ),
        "{stale}"
    );
    let common = |cwd: &Path| -> Result<PathBuf> {
        let value = git(cwd, &["rev-parse", "--git-common-dir"])?;
        Ok(cwd.join(value).canonicalize()?)
    };
    let top = git(checkout, &["rev-parse", "--show-toplevel"])?;
    // A copied .git file can point at another checkout of the same repository.
    let admin = PathBuf::from(git(checkout, &["rev-parse", "--absolute-git-dir"])?);
    let backlink = fs::read_to_string(admin.join("gitdir"))?;
    let target = admin.join(backlink.strip_suffix('\n').unwrap_or(&backlink));
    ensure!(
        Path::new(&top) == checkout
            && common(checkout)? == common(project)?
            && target.canonicalize()? == link,
        "{stale}"
    );
    Ok(())
}

pub(crate) fn verify_session(record: &crate::history::Record) -> Result<()> {
    if record.info["worktree"].is_object() {
        verify_link(&record.project, &record.cwd).context("Cannot reopen linked worktree")?;
    }
    Ok(())
}

// Status trusts assume-unchanged and skip-worktree bits. Recheck flagged
// checkouts against a fresh HEAD index without altering the person's index.
fn hidden_edits(path: &Path) -> Result<bool> {
    let files = git(path, &["ls-files", "-v", "-z"])?;
    let mut sparse = HashSet::new();
    let mut verify = false;
    for entry in files.split_terminator('\0') {
        let (kind, name) = entry.split_once(' ').context("Invalid Git index entry")?;
        if matches!(kind, "S" | "s") {
            sparse.insert(name);
            verify = true;
        } else if kind.starts_with(char::is_lowercase) {
            verify = true;
        }
    }
    if !verify {
        return Ok(false);
    }
    let scratch = tempfile::tempdir()?;
    let index = scratch.path().join("index");
    git_index(
        path,
        &["read-tree", "--no-sparse-checkout", "HEAD"],
        Some(&index),
    )?;
    let changes = git_index(
        path,
        &[
            "diff",
            "--name-only",
            "-z",
            "--no-ext-diff",
            "--no-textconv",
            "--no-renames",
            "--ignore-submodules=none",
            "HEAD",
            "--",
        ],
        Some(&index),
    )?;
    Ok(changes.split_terminator('\0').any(|name| {
        // Missing skip-worktree files are normal in a sparse checkout.
        !sparse.contains(name)
            || !matches!(path.join(name).symlink_metadata(), Err(e) if e.kind() == std::io::ErrorKind::NotFound)
    }))
}

fn clean(path: &Path) -> Result<()> {
    ensure!(
        git(path, &["rev-parse", "--verify", "MERGE_HEAD"]).is_err(),
        "Finish the merge already in progress in {} first.",
        path.display()
    );
    ensure!(
        git(
            path,
            &[
                "status",
                "--porcelain",
                "--untracked-files=normal",
                "--ignore-submodules=none"
            ]
        )?
        .is_empty()
            && !hidden_edits(path)?,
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

// A non-fast-forward merge can replace an ignored file even with
// --no-overwrite-ignore. Check the merged tree, including rename destinations.
fn check_incoming(main: &Path, tree: &str) -> Result<()> {
    let additions = git(
        main,
        &[
            "diff",
            "--no-ext-diff",
            "--name-only",
            "--no-renames",
            "-z",
            "--diff-filter=A",
            "HEAD",
            tree,
            "--",
        ],
    )?;
    if additions.is_empty() {
        return Ok(());
    }
    let ignored = git(
        main,
        &[
            "ls-files",
            "--others",
            "--ignored",
            "--exclude-standard",
            "-z",
        ],
    )?;
    // The checkout can be on a different volume than the one where Git
    // initialized core.ignorecase. Compare existing entries without writing.
    let fold = git(
        main,
        &["config", "--bool", "--default", "false", "core.ignorecase"],
    )? == "true"
        || match main.join(".GIT").symlink_metadata() {
            Ok(alias) => {
                let own = main.join(".git").symlink_metadata()?;
                (own.dev(), own.ino()) == (alias.dev(), alias.ino())
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
            Err(e) => return Err(e.into()),
        };
    ensure!(
        !overlap::collide(&additions, &ignored, fold),
        "The merge would overwrite ignored files in the main checkout. Move them first."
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
            // A stale checkout name can now be a link to a different worktree.
            // Drop trailing slashes before inspecting the directory entry.
            let path: PathBuf = path.components().collect();
            ensure!(
                path.symlink_metadata()?.is_dir(),
                "Select the worktree directory directly"
            );
            let path = path.canonicalize()?;
            ensure!(path != root, "Remove a linked worktree from outside it");
            verify_link(&root, &path)?;
            clean(&path)?;
            // Git removes ignored files even without --force.
            ensure!(
                git(
                    &path,
                    &[
                        "status",
                        "--porcelain",
                        "--ignored=matching",
                        "--untracked-files=normal",
                        "--ignore-submodules=none"
                    ]
                )?
                .is_empty(),
                "Move ignored files out of the worktree before removing it"
            );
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
            verify_link(&main, &root)?;
            clean(&main)?;
            clean(&root)?;
            let branch = git(&root, &["branch", "--show-current"])?;
            ensure!(
                branch != git(&main, &["branch", "--show-current"])?,
                "Both checkouts have the same branch"
            );
            let commit = git(&root, &["rev-parse", "HEAD"])?;
            // Resolve conflicts without moving HEAD or leaving an unfinished merge.
            let tree = git(&main, &["merge-tree", "--write-tree", "HEAD", &commit])
                .context("Branches cannot be merged cleanly")?;
            check_incoming(&main, &tree)?;
            if let Err(e) = git(
                &main,
                &[
                    "merge",
                    "--no-ff",
                    "--no-edit",
                    "--no-overwrite-ignore",
                    &commit,
                ],
            ) {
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
