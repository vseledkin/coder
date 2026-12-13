//! Record file changes in a private Git repository without modifying the project index.

// Rust guideline compliant 2026-08-12

use crate::{auth::Store, project::Project};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    env,
    io::Write,
    path::Path,
    process::{Command, Stdio},
};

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

pub fn end(dir: &Store, before: String) -> Result<()> {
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
    if let Some(last) = records.last_mut() {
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

pub fn undo(dir: &Store) -> Result<()> {
    let mut changes: Vec<Change> = dir.read(INDEX, Vec::new())?;
    let data = patch(dir, &changes, "")?;
    // Git apply checks every hunk before changing files. Never use --reject or --force.
    let mut child = shadow(dir)?
        .args(["apply", "--reverse", "--binary", "--whitespace=nowarn", "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn()?;
    child
        .stdin
        .take()
        .context("No patch input")?
        .write_all(&data)?;
    let output = child.wait_with_output()?;
    ensure!(
        output.status.success(),
        "Undo refused. Files changed since the snapshot. {}",
        String::from_utf8_lossy(&output.stderr)
    );
    changes.pop();
    dir.write(INDEX, &serde_json::to_vec(&changes)?)?;
    ui_println!("Undid the last recorded file changes.");
    Ok(())
}
