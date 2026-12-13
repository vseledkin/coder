//! Record file changes in a private Git repository without modifying the project index.

// Rust guideline compliant 2026-08-12

use crate::{auth::Store, project::Project};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{env, io::Write, path::Path, process::Command};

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
        .env_remove("GIT_INDEX_FILE")
        .env_remove("GIT_DIR")
        .env_remove("GIT_WORK_TREE")
        .args([
            "-c",
            "core.fsmonitor=false",
            "-c",
            "core.hooksPath=/dev/null",
        ]);
    Ok(git)
}

fn run(cmd: &mut Command) -> Result<Vec<u8>> {
    let out = cmd.output()?;
    ensure!(
        out.status.success(),
        "Snapshot failed. {}",
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(out.stdout)
}

pub fn begin(dir: &Store) -> Result<Option<String>> {
    let project = Project::current()?;
    let home = dir
        .0
        .parent()
        .and_then(Path::parent)
        .context("Missing session home")?;
    if !project.root.join(".git").exists()
        || project.cwd == home
        || project.cwd == Path::new("/")
        || project.cwd.starts_with(project.root.join("external"))
        || env::home_dir().is_some_and(|h| h == project.cwd)
    {
        return Ok(None);
    }
    let repo = repository(dir)?;
    std::fs::create_dir_all(&repo.0)?;
    // Both implementations can access the same snapshot repository.
    let _lock = repo.lock("freehand.lock")?;
    if !repo.0.join("HEAD").exists() {
        run(Command::new("git")
            .args(["init", "--quiet", "--bare"])
            .arg(&repo.0))?;
        repo.write("workdir", project.cwd.as_os_str().as_encoded_bytes())?;
        repo.write("info/exclude",b"node_modules/\n.venv/\nvenv/\n__pycache__/\n*.pyc\n.mypy_cache/\n.pytest_cache/\n.ruff_cache/\n.tox/\n.DS_Store")?;
    }
    let mut command = shadow(dir)?;
    command.args([
        "add",
        "-A",
        "--",
        ".",
        ":(exclude)external",
        ":(exclude).git",
    ]);
    if let Ok(path) = home.strip_prefix(&project.cwd) {
        command.arg(format!(":(exclude,literal){}", path.display()));
    }
    run(&mut command)?;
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

pub fn end(dir: &Store, before: String, position: usize) -> Result<()> {
    let after = begin(dir)?.context("Snapshot directory changed")?;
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
    let mut changes: Vec<Change> = dir.read(INDEX, Vec::new())?;
    let mut records: Vec<Value> = dir.read("messages.json", vec![])?;
    let mut fields = serde_json::Map::new();
    if let Some(last) = records.get_mut(position) {
        fields.insert(
            "label".into(),
            json!(
                last["text"]
                    .as_str()
                    .unwrap_or_default()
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

fn patch(dir: &Store, changes: &[Change], filter: &str) -> Result<Vec<u8>> {
    let last = changes.last().context("No recorded file changes")?;
    let before = if filter == "all" {
        &changes[0].before
    } else {
        &last.before
    };
    for id in [before, &last.after] {
        ensure!(
            matches!(id.len(), 40 | 64) && id.bytes().all(|b| b.is_ascii_hexdigit()),
            "Invalid snapshot"
        );
    }
    let mut cmd = shadow(dir)?;
    cmd.args([
        "diff",
        "--no-ext-diff",
        "--no-textconv",
        "--binary",
        before,
        &last.after,
        "--",
    ]);
    if !matches!(filter, "" | "all") {
        cmd.arg(format!(":(literal){filter}"));
    }
    run(&mut cmd)
}

pub fn diff(dir: &Store, filter: &str) -> Result<()> {
    let changes: Vec<Change> = dir.read(INDEX, Vec::new())?;
    if changes.is_empty() {
        ui_println!("No recorded changes.");
        return Ok(());
    }
    let data = patch(dir, &changes, filter)?;
    ui_println!("{}", String::from_utf8_lossy(&data));
    Ok(())
}

/// A reverse patch checked against the working directory before confirmation.
pub(crate) struct Plan {
    changes: Vec<Change>,
    patch: tempfile::NamedTempFile,
}
fn patch_file(bytes: &[u8]) -> Result<tempfile::NamedTempFile> {
    let mut file = tempfile::NamedTempFile::new()?;
    file.write_all(bytes)?;
    Ok(file)
}
fn apply(dir: &Store, file: &Path, mode: &[&str], index: Option<&Path>) -> Result<()> {
    let mut git = shadow(dir)?;
    if let Some(path) = index {
        git.env("GIT_INDEX_FILE", path);
    }
    let out = git
        .args(["apply", "--binary", "--whitespace=nowarn"])
        .args(mode)
        .arg(file)
        .output()?;
    ensure!(
        out.status.success(),
        "Undo refused. Files changed since the snapshot. {}",
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(())
}
impl Plan {
    fn check(dir: &Store, changes: Vec<Change>, data: Vec<u8>) -> Result<Self> {
        let patch = patch_file(&data)?;
        let stat = run(shadow(dir)?.args(["apply", "--stat"]).arg(patch.path()))?;
        ui_println!(
            "{}",
            crate::terminal::clean(&String::from_utf8_lossy(&stat))
        );
        apply(dir, patch.path(), &["--check"], None)?;
        Ok(Self { changes, patch })
    }
    pub fn commit(self, dir: &Store) -> Result<()> {
        // Git rechecks every hunk. Do not use --reject or overwrite later edits.
        apply(dir, self.patch.path(), &[], None)?;
        if let Err(e) = dir.write(INDEX, &serde_json::to_vec(&self.changes)?) {
            apply(dir, self.patch.path(), &["--reverse"], None)?;
            return Err(e);
        }
        Ok(())
    }
}

fn reverse(dir: &Store, change: &Change) -> Result<Vec<u8>> {
    let mut cmd = shadow(dir)?;
    for id in [&change.before, &change.after] {
        ensure!(
            matches!(id.len(), 40 | 64) && id.bytes().all(|b| b.is_ascii_hexdigit()),
            "Invalid snapshot"
        );
    }
    run(cmd.args([
        "diff",
        "--no-ext-diff",
        "--no-textconv",
        "--binary",
        &change.after,
        &change.before,
        "--",
        ".",
        ":(exclude)external",
    ]))
}
pub fn undo(dir: &Store) -> Result<Plan> {
    let mut changes: Vec<Change> = dir.read(INDEX, vec![])?;
    let last = changes.pop().context("No recorded file changes")?;
    Plan::check(dir, changes, reverse(dir, &last)?)
}

pub fn rewind(dir: &Store, index: usize) -> Result<Option<Plan>> {
    let mut changes: Vec<Change> = dir.read(INDEX, vec![])?;
    let records: Vec<Value> = dir.read("messages.json", vec![])?;
    let commits: std::collections::HashSet<_> = records
        .iter()
        .skip(index)
        .filter_map(|m| m["commit"].as_str())
        .collect();
    let Some(start) = changes
        .iter()
        .position(|c| commits.contains(c.before.as_str()))
    else {
        return Ok(None);
    };
    let after = changes.last().context("No snapshot")?.after.clone();
    ensure!(
        matches!(after.len(), 40 | 64) && after.bytes().all(|b| b.is_ascii_hexdigit()),
        "Invalid snapshot"
    );
    // Combine only this session's patches in a temporary index. A direct tree-to-tree
    // diff would also roll back other people's work between separate turns.
    let tmp = tempfile::tempdir()?;
    let idx = tmp.path().join("index");
    run(shadow(dir)?
        .env("GIT_INDEX_FILE", &idx)
        .args(["read-tree", &after]))?;
    for change in changes[start..]
        .iter()
        .rev()
        .filter(|c| commits.contains(c.before.as_str()))
    {
        let patch = patch_file(&reverse(dir, change)?)?;
        apply(dir, patch.path(), &["--cached"], Some(&idx))?;
    }
    let tree = String::from_utf8(run(shadow(dir)?
        .env("GIT_INDEX_FILE", &idx)
        .arg("write-tree"))?)?
    .trim()
    .to_owned();
    let change = Change {
        before: after,
        after: tree,
        fields: serde_json::Map::new(),
    };
    let data = patch(dir, std::slice::from_ref(&change), "")?;
    if data.is_empty() {
        return Ok(None);
    }
    changes.retain(|c| !commits.contains(c.before.as_str()));
    changes.push(change);
    Plan::check(dir, changes, data).map(Some)
}
