//! Record file changes in a private Git repository without modifying the project index.

// Rust guideline compliant 2026-08-12

mod diff;
mod guard;
mod restore;

pub(crate) use diff::diff;
pub(crate) use restore::{Plan, rewind, undo};

use crate::{auth::Store, history::session_json, project::Project};
use anyhow::{Context, Result, ensure};
use nix::{
    sys::signal::{Signal, killpg},
    unistd::Pid,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    env, fs,
    io::{Read, Seek},
    os::unix::{ffi::OsStrExt, fs::OpenOptionsExt, process::CommandExt},
    path::Path,
    process::{Command, Output, Stdio},
    time::Duration,
};
use wait_timeout::ChildExt;

#[derive(Serialize, Deserialize)]
struct Change {
    #[serde(rename = "commit", alias = "before")]
    before: String,
    #[serde(rename = "end", alias = "after", default)]
    after: String,
    #[serde(flatten)]
    fields: serde_json::Map<String, Value>,
}

const INDEX: &str = "snapshots.json";

/// Shared snapshots already live under the home. Earlier sessions instead
/// kept a private Git repository beside their snapshot index.
pub(crate) fn fork(source: &Store, branch: &Store) -> Result<()> {
    fn copy_files(from: &Path, to: &Path) -> Result<()> {
        std::fs::create_dir(to)?;
        for entry in std::fs::read_dir(from)? {
            let entry = entry?;
            let kind = entry.file_type()?;
            let dest = to.join(entry.file_name());
            if kind.is_dir() {
                copy_files(&entry.path(), &dest)?;
            } else if kind.is_file() {
                std::fs::copy(entry.path(), dest)?;
            } else {
                anyhow::bail!("Unexpected file in snapshot repository");
            }
        }
        Ok(())
    }
    let own = source.0.join("snapshots.git");
    if own.join("HEAD").try_exists()? {
        ensure!(!own.is_symlink(), "Invalid snapshot directory");
        copy_files(&own, &branch.0.join("snapshots.git"))?;
    }
    Ok(())
}

fn repository(dir: &Store) -> Result<Store> {
    let own = dir.0.join("snapshots.git");
    if own.join("HEAD").exists() {
        return Ok(Store(own));
    }
    let root = dir
        .0
        .parent()
        .and_then(Path::parent)
        .context("Missing session home")?;
    let cwd = env::current_dir()?.canonicalize()?;
    let hash = crate::session::hex(&Sha256::digest(cwd.as_os_str().as_encoded_bytes()));
    let name = cwd
        .file_name()
        .context("Missing folder name")?
        .to_string_lossy();
    Ok(Store(
        root.join("snapshots")
            .join(format!("{name}-{}", &hash[..16])),
    ))
}

fn shadow(dir: &Store) -> Result<Command> {
    let cwd = env::current_dir()?;
    let mut git = Command::new("git");
    git.arg("--git-dir")
        .arg(repository(dir)?.0)
        .arg("--work-tree")
        .arg(cwd)
        .args([
            "-c",
            "core.fsmonitor=false",
            "-c",
            "core.quotePath=false",
            "-c",
            "core.hooksPath=/dev/null",
        ]);
    Ok(git)
}

// Only the holder of Freehand's shared repository lock may clear an
// interrupted index write. Never touch ref locks or the project index.
struct Locked {
    _lock: fs::File,
    index_lock: std::path::PathBuf,
}

impl Locked {
    fn acquire(repo: &Store) -> Result<Self> {
        ensure!(
            !repo.0.is_symlink() && repo.0.parent().is_some_and(|d| !d.is_symlink()),
            "Invalid snapshot directory"
        );
        let lock = fs::OpenOptions::new()
            .create(true)
            .append(true)
            .mode(0o600)
            .custom_flags(nix::libc::O_NOFOLLOW | nix::libc::O_NONBLOCK)
            .open(repo.0.join("freehand.lock"))
            .context("Invalid snapshot lock")?;
        ensure!(lock.metadata()?.is_file(), "Invalid snapshot lock");
        lock.lock()?;
        let guard = Self {
            _lock: lock,
            index_lock: repo.0.join("index.lock"),
        };
        guard.clean();
        Ok(guard)
    }
    fn clean(&self) {
        if fs::symlink_metadata(&self.index_lock).is_ok_and(|m| m.is_file()) {
            let _ = fs::remove_file(&self.index_lock);
        }
    }
}

impl Drop for Locked {
    fn drop(&mut self) {
        self.clean();
    }
}

fn isolated(cmd: &mut Command) -> &mut Command {
    for (name, _) in env::vars_os() {
        if name.as_bytes().starts_with(b"GIT_") && cmd.get_envs().all(|(key, _)| key != name) {
            cmd.env_remove(name);
        }
    }
    cmd
}

/// The caller holds the shared repository lock. Keep automatic GC in this
/// process group until it finishes, with the same Git isolation as capture.
pub(crate) fn maintain(repo: &Path) {
    let _ = timed(
        Command::new("git").arg("--git-dir").arg(repo).args([
            "-c",
            "gc.autoDetach=false",
            "-c",
            "core.hooksPath=/dev/null",
            "gc",
            "--auto",
            "--quiet",
        ]),
        Duration::from_secs(60),
    );
}

fn output(cmd: &mut Command) -> Result<Output> {
    timed(cmd, Duration::from_secs(30))
}

/// Run Git with a deadline and without inherited repository overrides.
pub(crate) fn timed(cmd: &mut Command, timeout: Duration) -> Result<Output> {
    timed_input(cmd, timeout, Stdio::null())
}

fn timed_input(cmd: &mut Command, timeout: Duration, input: Stdio) -> Result<Output> {
    // A pipe can fill before the timed wait completes, especially for binary diffs.
    let mut stdout = tempfile::tempfile()?;
    let mut stderr = tempfile::tempfile()?;
    let mut child = isolated(cmd)
        .stdin(input)
        .process_group(0)
        .stdout(stdout.try_clone()?)
        .stderr(stderr.try_clone()?)
        .spawn()?;
    let status = match child.wait_timeout(timeout) {
        Ok(Some(status)) => status,
        other => {
            let _ = killpg(Pid::from_raw(i32::try_from(child.id())?), Signal::SIGKILL);
            let _ = child.wait();
            other?;
            return Err(std::io::Error::new(
                std::io::ErrorKind::TimedOut,
                "snapshot command timed out",
            )
            .into());
        }
    };
    let mut out = Output {
        status,
        stdout: vec![],
        stderr: vec![],
    };
    stdout.rewind()?;
    stderr.rewind()?;
    stdout.read_to_end(&mut out.stdout)?;
    stderr.read_to_end(&mut out.stderr)?;
    Ok(out)
}

fn run(cmd: &mut Command) -> Result<Vec<u8>> {
    let out = output(cmd)?;
    checked(out)
}

fn checked(out: Output) -> Result<Vec<u8>> {
    ensure!(
        out.status.success(),
        "Snapshot failed. {}",
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(out.stdout)
}

#[derive(Default)]
pub(crate) struct Checkpoints {
    timeouts: u8,
    pending: Option<std::thread::JoinHandle<Result<Option<String>>>>,
    before: Option<String>,
}

impl Checkpoints {
    fn attempt<T>(&mut self, operation: impl FnOnce() -> Result<T>) -> Result<T> {
        let result = operation();
        if let Err(e) = &result
            && e.downcast_ref::<std::io::Error>()
                .is_some_and(|e| e.kind() == std::io::ErrorKind::TimedOut)
        {
            self.timeouts += 1;
        } else {
            self.timeouts = 0;
        }
        result.context(if self.timeouts >= 2 {
            "Undo is off for this session"
        } else {
            "Undo is off until the next checkpoint succeeds"
        })
    }

    /// The provider can work while Git reads the folder. All command execution
    /// must pass through wait(), including the first tool in a streamed reply.
    pub(crate) fn begin(&mut self, dir: &Store) -> Result<()> {
        if self.timeouts < 2 {
            let dir = Store(dir.0.clone());
            self.pending = Some(
                std::thread::Builder::new()
                    .name("checkpoint".into())
                    .spawn(move || capture(&dir))?,
            );
        }
        Ok(())
    }

    pub(crate) fn wait(&mut self) {
        if let Some(worker) = self.pending.take() {
            self.before = self
                .attempt(|| {
                    worker
                        .join()
                        .map_err(|_| anyhow::anyhow!("Checkpoint worker stopped"))?
                })
                .unwrap_or_else(|error| {
                    ui_eprintln!("Snapshots unavailable: {error:#}");
                    None
                });
        }
    }

    pub(crate) fn end(&mut self, dir: &Store, position: usize) -> Result<()> {
        self.wait();
        if let Some(before) = self.before.take() {
            self.attempt(|| finish(dir, before, position))?;
        }
        Ok(())
    }
}

/// Let the private repo read committed blobs in a compatible project repository.
/// The project's index, refs and object store are never output destinations.
fn borrow_objects(repo: &Store) -> Result<()> {
    let project = output(Command::new("git").args([
        "rev-parse",
        "--show-object-format",
        "--git-common-dir",
    ]))?;
    if !project.status.success() {
        return Ok(());
    }
    let Some((format, common)) = project.stdout.strip_suffix(b"\n").and_then(|s| {
        s.iter()
            .position(|b| *b == b'\n')
            .map(|i| (&s[..i], &s[i + 1..]))
    }) else {
        return Ok(());
    };
    if common.contains(&b'\n') || common.is_empty() {
        return Ok(());
    }
    let private = run(Command::new("git")
        .arg("--git-dir")
        .arg(&repo.0)
        .args(["rev-parse", "--show-object-format"]))?;
    if private.strip_suffix(b"\n") != Some(format) {
        return Ok(());
    }
    let Ok(objects) = Path::new(std::ffi::OsStr::from_bytes(common))
        .join("objects")
        .canonicalize()
    else {
        return Ok(());
    };
    let bytes = objects.as_os_str().as_bytes();
    if objects.is_dir()
        && objects != repo.0.join("objects")
        && !bytes.contains(&b'\n')
        && !bytes.contains(&b'\r')
    {
        repo.write("objects/info/alternates", bytes)?;
    }
    Ok(())
}

fn capture(dir: &Store) -> Result<Option<String>> {
    let project = Project::current()?;
    let home = dir
        .0
        .parent()
        .and_then(Path::parent)
        .context("Missing session home")?;
    if project.cwd == home
        || project.cwd == Path::new("/")
        || project.cwd.starts_with(project.root.join("external"))
        || env::home_dir()
            .and_then(|h| h.canonicalize().ok())
            .is_some_and(|h| h == project.cwd)
    {
        return Ok(None);
    }
    let repo = repository(dir)?;
    std::fs::create_dir_all(&repo.0)?;
    // Both implementations can access the same snapshot repository.
    let _lock = Locked::acquire(&repo)?;
    if !repo.0.join("HEAD").exists() {
        run(Command::new("git")
            .args(["init", "--quiet", "--bare"])
            .arg(&repo.0))?;
        if project.root.join(".git").exists() {
            // Deduplication is optional. An unavailable object store should
            // still allow a self-contained checkpoint.
            let _ = borrow_objects(&repo);
        }
        repo.write("workdir", project.cwd.as_os_str().as_encoded_bytes())?;
        repo.write("info/exclude",b"node_modules/\n.venv/\nvenv/\n__pycache__/\n*.pyc\n.mypy_cache/\n.pytest_cache/\n.ruff_cache/\n.tox/\n.DS_Store")?;
    }
    guard::stage(dir, &repo, home.strip_prefix(&project.cwd).ok())?;
    run(shadow(dir)?.args([
        "-c",
        "user.name=coder",
        "-c",
        "user.email=coder@localhost",
        "-c",
        "commit.gpgsign=false",
        "commit",
        "-q",
        "--allow-empty",
        "--no-verify",
        "-m",
        "Coder snapshot",
    ]))?;
    Ok(Some(
        String::from_utf8(run(shadow(dir)?.args(["rev-parse", "HEAD"]))?)?
            .trim()
            .to_string(),
    ))
}

fn finish(dir: &Store, before: String, position: usize) -> Result<()> {
    let after = capture(dir)?.context("Snapshot directory changed")?;
    let _lock = Locked::acquire(&repository(dir)?)?;
    if run(shadow(dir)?.args([
        "diff",
        "--name-only",
        "--no-ext-diff",
        &before,
        &after,
        "--",
    ]))?
    .is_empty()
    {
        return Ok(());
    }
    let mut changes: Vec<Change> = session_json(dir, INDEX, Vec::new())?;
    let mut records: Vec<Value> = session_json(dir, "messages.json", vec![])?;
    let mut fields = serde_json::Map::new();
    if let Some(last) = records.get_mut(position) {
        let draft = crate::history::recall(last, last["text"].as_str().unwrap_or_default());
        fields.insert(
            "label".into(),
            json!(
                crate::hints::public_text(&draft)
                    .chars()
                    .take(200)
                    .collect::<String>()
            ),
        );
        fields.insert("time".into(), last["time"].clone());
        last["commit"] = json!(before);
        dir.write("messages.json", &serde_json::to_vec_pretty(&records)?)?;
    }
    fields.insert(
        "owner".into(),
        json!(dir.0.file_name().unwrap_or_default().to_string_lossy()),
    );
    fields.insert("end_time".into(), json!(crate::auth::now()));
    changes.push(Change {
        before,
        after,
        fields,
    });
    dir.write(INDEX, &serde_json::to_vec(&changes)?)
}

fn validate(id: &str) -> Result<()> {
    ensure!(
        matches!(id.len(), 40 | 64) && id.bytes().all(|b| b.is_ascii_hexdigit()),
        "Invalid snapshot"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn timeouts_release_only_the_shadow_index_and_stop_after_two_in_a_row() {
        let tmp = tempfile::tempdir().unwrap();
        let repo = Store(tmp.path().to_owned());
        let index = repo.0.join("index.lock");
        let other = repo.0.join("other.lock");
        fs::write(&other, "keep").unwrap();
        let slow = || {
            let _guard = Locked::acquire(&repo)?;
            fs::write(&index, "partial")?;
            timed(Command::new("sleep").arg("3"), Duration::from_millis(40))
        };
        let mut checkpoints = Checkpoints::default();
        assert!(
            checkpoints
                .attempt(slow)
                .unwrap_err()
                .to_string()
                .contains("until the next checkpoint")
        );
        assert!(!index.exists());
        checkpoints.attempt(|| Ok(())).unwrap();
        assert!(
            checkpoints
                .attempt(slow)
                .unwrap_err()
                .to_string()
                .contains("until the next checkpoint")
        );
        assert!(
            checkpoints
                .attempt(slow)
                .unwrap_err()
                .to_string()
                .contains("for this session")
        );
        assert!(!index.exists());
        assert_eq!(fs::read(other).unwrap(), b"keep");
        checkpoints.begin(&Store("missing".into())).unwrap();
        assert!(checkpoints.pending.is_none());
    }
}
