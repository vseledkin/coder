//! Reverse only changes made during the selected turns in a private Git index.

// Rust guideline compliant 2026-08-12

use super::{
    Change, INDEX, Locked, Store, capture, checked, guard, output, repository, run, session_json,
    shadow, timed_input, validate,
};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet, HashSet},
    env,
    ffi::OsStr,
    fs,
    io::{Seek, Write},
    os::unix::ffi::OsStrExt,
    path::{Path, PathBuf},
    time::Duration,
};
use tempfile::NamedTempFile;

#[derive(Clone, PartialEq)]
struct Version {
    mode: String,
    oid: String,
}

type Tree = BTreeMap<PathBuf, Version>;

fn tree(dir: &Store, id: &str, paths: &[PathBuf]) -> Result<Tree> {
    let mut files = Tree::new();
    for batch in paths.chunks(128) {
        let rows = run(shadow(dir)?
            .args([
                "--literal-pathspecs",
                "ls-tree",
                "-rz",
                "--full-tree",
                id,
                "--",
            ])
            .args(batch))?;
        for row in rows.split(|b| *b == 0).filter(|row| !row.is_empty()) {
            let tab = row
                .iter()
                .position(|b| *b == b'\t')
                .context("Invalid tree entry")?;
            let name = PathBuf::from(OsStr::from_bytes(&row[tab + 1..]));
            ensure!(
                batch.contains(&name),
                "A directory now occupies a snapshot path"
            );
            let mut meta = std::str::from_utf8(&row[..tab])?.split_ascii_whitespace();
            let mode = meta.next().context("Missing mode")?.into();
            ensure!(
                meta.next() == Some("blob"),
                "Cannot restore a nested repository"
            );
            let oid = meta.next().context("Missing object")?.into();
            files.insert(name, Version { mode, oid });
        }
    }
    Ok(files)
}

fn temporary(bytes: &[u8]) -> Result<NamedTempFile> {
    let mut file = NamedTempFile::new()?;
    file.write_all(bytes)?;
    Ok(file)
}

/// Only regular text files have meaningful line-level merges. When both sides
/// changed, preserve the current executable bit and never write conflict markers.
fn merge(
    dir: &Store,
    ours: Option<&Version>,
    base: Option<&Version>,
    theirs: Option<&Version>,
) -> Result<Option<Version>> {
    let (Some(ours), Some(base), Some(theirs)) = (ours, base, theirs) else {
        return Ok(None);
    };
    let mut files = Vec::new();
    for v in [ours, base, theirs] {
        if !matches!(v.mode.as_str(), "100644" | "100755") {
            return Ok(None);
        }
        let bytes = run(shadow(dir)?.args(["cat-file", "blob", &v.oid]))?;
        if bytes.contains(&0) {
            return Ok(None);
        }
        files.push(temporary(&bytes)?);
    }
    let merged = output(
        shadow(dir)?
            .args(["merge-file", "-p"])
            .args(files.iter().map(|f| f.path())),
    )?;
    if matches!(merged.status.code(), Some(1..=127)) {
        return Ok(None);
    }
    let result = temporary(&checked(merged)?)?;
    let oid = run(shadow(dir)?
        .args(["hash-object", "-w", "--no-filters", "--"])
        .arg(result.path()))?;
    Ok(Some(Version {
        mode: ours.mode.clone(),
        oid: String::from_utf8(oid)?.trim().into(),
    }))
}

struct Edits {
    index: PathBuf,
    original: String,
}

impl Edits {
    fn add(&self, dir: &Store, changes: &BTreeMap<PathBuf, Option<Version>>) -> Result<String> {
        let mut input = tempfile::tempfile()?;
        let zeros = "0".repeat(self.original.len());
        for (name, version) in changes {
            if let Some(v) = version {
                write!(input, "{} {}\t", v.mode, v.oid)?;
            } else {
                write!(input, "0 {zeros}\t")?;
            }
            input.write_all(name.as_os_str().as_bytes())?;
            input.write_all(&[0])?;
        }
        input.rewind()?;
        checked(timed_input(
            shadow(dir)?.env("GIT_INDEX_FILE", &self.index).args([
                "update-index",
                "-z",
                "--index-info",
            ]),
            Duration::from_secs(30),
            input.into(),
        )?)?;
        let id = run(shadow(dir)?
            .env("GIT_INDEX_FILE", &self.index)
            .arg("write-tree"))?;
        Ok(String::from_utf8(id)?.trim().into())
    }

    fn change(&self, after: String) -> Change {
        Change {
            before: self.original.clone(),
            after,
            fields: Default::default(),
        }
    }
}

/// Whole-folder snapshots cannot distinguish another concurrent session's writes.
/// Forks copy their parent's checkpoints, so count each only at its original owner.
fn check_overlap(dir: &Store, selected: &[&Change]) -> Result<()> {
    let (Some(start), Some(end)) = (
        selected[0].fields.get("time").and_then(Value::as_f64),
        selected
            .last()
            .and_then(|c| c.fields.get("end_time"))
            .and_then(Value::as_f64),
    ) else {
        return Ok(());
    };
    let cwd = env::current_dir()?.canonicalize()?;
    for entry in fs::read_dir(dir.0.parent().context("Missing sessions directory")?)? {
        let entry = entry?;
        if entry.path() == dir.0 || !entry.file_type()?.is_dir() {
            continue;
        }
        let other = Store(entry.path());
        if matches!(other.0.join(INDEX).symlink_metadata(), Err(e) if e.kind() == std::io::ErrorKind::NotFound)
        {
            continue;
        }
        let Ok(config) = session_json(&other, "config.json", Value::Null) else {
            continue;
        };
        if config["workdir"]
            .as_str()
            .and_then(|s| fs::canonicalize(s).ok())
            .as_ref()
            != Some(&cwd)
        {
            continue;
        }
        let owner = entry.file_name();
        let changes: Vec<Change> = session_json(&other, INDEX, vec![])?;
        for change in changes {
            if change.fields.get("owner").and_then(Value::as_str) == owner.to_str()
                && !selected.iter().any(|c| c.before == change.before)
                && change
                    .fields
                    .get("time")
                    .and_then(Value::as_f64)
                    .unwrap_or(0.)
                    < end
                && change
                    .fields
                    .get("end_time")
                    .and_then(Value::as_f64)
                    .unwrap_or(f64::INFINITY)
                    > start
            {
                anyhow::bail!(
                    "Another session overlapped this turn in the same folder. Review the diff before restoring individual files in Git."
                );
            }
        }
    }
    Ok(())
}

struct Restore {
    change: Change,
    conflicts: Vec<PathBuf>,
    paths: Vec<PathBuf>,
    recovery: Option<Change>,
    actions: String,
}

fn prepare(dir: &Store, selected: &[&Change]) -> Result<Restore> {
    check_overlap(dir, selected)?;
    let mut paths = BTreeSet::new();
    for change in selected {
        validate(&change.before)?;
        validate(&change.after)?;
        let raw = run(shadow(dir)?.args([
            "diff",
            "--name-only",
            "-z",
            "--no-ext-diff",
            "--no-renames",
            &change.before,
            &change.after,
            "--",
            ".",
            ":(exclude)external",
        ]))?;
        paths.extend(
            raw.split(|b| *b == 0)
                .filter(|p| !p.is_empty())
                .map(|p| PathBuf::from(OsStr::from_bytes(p))),
        );
    }
    guard::restore(&paths)?;
    let paths: Vec<_> = paths.into_iter().collect();
    let original = capture(dir)?.context("Cannot restore in this directory")?;
    let _lock = Locked::acquire(&repository(dir)?)?;
    let current = tree(dir, &original, &paths)?;
    let first = tree(dir, &selected[0].before, &paths)?;
    let mut result = current.clone();
    let mut conflicts = BTreeSet::new();
    for change in selected.iter().rev() {
        let before = tree(dir, &change.before, &paths)?;
        let after = tree(dir, &change.after, &paths)?;
        for path in &paths {
            let (old, new) = (before.get(path), after.get(path));
            if old == new || conflicts.contains(path) {
                continue;
            }
            let ours = result.get(path);
            let next = if ours == new {
                old.cloned()
            } else if let Some(v) = merge(dir, ours, new, old)? {
                Some(v)
            } else {
                conflicts.insert(path.clone());
                first.get(path).cloned()
            };
            if let Some(v) = next {
                result.insert(path.clone(), v);
            } else {
                result.remove(path);
            }
        }
    }

    // Build the conflict-only inverse first. Putting a person's work back must
    // leave the other files in their successfully rewound state.
    let paths: Vec<_> = paths
        .into_iter()
        .filter(|p| current.get(p) != result.get(p))
        .collect();
    let actions = paths
        .iter()
        .take(30)
        .map(|path| {
            let action = if !result.contains_key(path) {
                "remove (added)"
            } else if !current.contains_key(path) {
                "restore (deleted)"
            } else {
                "restore"
            };
            format!(
                "{action:<18} {}",
                crate::terminal::clean(&path.to_string_lossy())
            )
        })
        .collect::<Vec<_>>()
        .join("\n");
    let (overwritten, clean): (BTreeMap<_, _>, BTreeMap<_, _>) = paths
        .iter()
        .map(|p| (p.clone(), result.get(p).cloned()))
        .partition(|(p, _)| conflicts.contains(p));
    let tmp = tempfile::tempdir()?;
    let edits = Edits {
        index: tmp.path().join("index"),
        original,
    };
    run(shadow(dir)?
        .env("GIT_INDEX_FILE", &edits.index)
        .args(["read-tree", &edits.original]))?;
    let recovery = if overwritten.is_empty() {
        None
    } else {
        let mut inverse = edits.change(edits.add(dir, &overwritten)?);
        inverse.fields.insert("overwritten".into(), json!(true));
        Some(inverse)
    };
    let change = edits.change(edits.add(dir, &clean)?);
    guard::case_aliases(dir, &edits.index, &paths)?;
    Ok(Restore {
        change,
        conflicts: overwritten.into_keys().collect(),
        paths,
        recovery,
        actions,
    })
}

/// Preview a restore and require the same file contents at confirmation time.
pub(crate) struct Plan {
    changes: Vec<Change>,
    patch: Option<NamedTempFile>,
    original: String,
    paths: Vec<PathBuf>,
    pub(crate) summary: String,
    pub(crate) conflicts: Option<String>,
    pub(crate) put_back: bool,
}

fn apply(dir: &Store, file: &Path, mode: &[&str]) -> Result<()> {
    let out = output(
        shadow(dir)?
            .args(["apply", "--binary", "--whitespace=nowarn"])
            .args(mode)
            .arg(file),
    )?;
    ensure!(
        out.status.success(),
        "Undo refused. Files changed since the snapshot. {}",
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(())
}

impl Plan {
    fn check(
        dir: &Store,
        mut changes: Vec<Change>,
        restore: Restore,
        rewind: bool,
        put_back: bool,
    ) -> Result<Self> {
        let Restore {
            change,
            paths,
            conflicts,
            recovery,
            actions,
        } = restore;
        let original = change.before.clone();
        let data = run(shadow(dir)?.args([
            "diff",
            "--no-ext-diff",
            "--no-textconv",
            "--no-renames",
            "--binary",
            "--no-color",
            &change.before,
            &change.after,
            "--",
        ]))?;
        let conflicts = (!conflicts.is_empty()).then(|| {
            let names = conflicts
                .iter()
                .map(|p| crate::terminal::clean(&p.to_string_lossy()))
                .collect::<Vec<_>>();
            format!("Conflicting changes in {}", names.join(", "))
        });
        let (patch, mut summary) = if data.is_empty() {
            (None, "No file changes to restore.".into())
        } else {
            let file = temporary(&data)?;
            // A file replacing a directory can affect more paths than the
            // proposed edit. Reject any expansion before showing a preview.
            let stats = run(shadow(dir)?
                .args(["apply", "--numstat", "-z"])
                .arg(file.path()))?;
            let actual: BTreeSet<_> = stats
                .split(|b| *b == 0)
                .filter(|r| !r.is_empty())
                .map(|row| row.splitn(3, |b| *b == b'\t').nth(2).unwrap_or_default())
                .collect();
            ensure!(
                actual.len() == paths.len()
                    && paths
                        .iter()
                        .all(|p| actual.contains(p.as_os_str().as_bytes())),
                "Restore would affect additional files. Review the diff in Git."
            );
            let stat = run(shadow(dir)?.args(["apply", "--stat"]).arg(file.path()))?;
            apply(dir, file.path(), &["--check"])?;
            (
                Some(file),
                crate::terminal::clean(&String::from_utf8_lossy(&stat)),
            )
        };
        if let Some(warning) = &conflicts {
            summary = format!("{warning}\n{summary}");
        }
        if !rewind && !actions.is_empty() {
            summary = format!("Restore the files\n{actions}\n{summary}");
        }
        ui_println!("{summary}");
        if let Some(inverse) = recovery {
            changes.push(inverse);
        } else if rewind && patch.is_some() {
            changes.push(change);
        }
        Ok(Self {
            changes,
            patch,
            original,
            paths,
            summary,
            conflicts,
            put_back,
        })
    }

    pub(crate) fn paths(&self) -> &[PathBuf] {
        &self.paths
    }

    pub(crate) fn commit(self, dir: &Store, overwrite: bool) -> Result<()> {
        ensure!(
            self.conflicts.is_none() || overwrite,
            "Undo refused. Conflicting files require interactive confirmation."
        );
        let encoded = serde_json::to_vec(&self.changes)?;
        let _lock = Locked::acquire(&repository(dir)?)?;
        if let Some(file) = self.patch {
            guard::restore(&self.paths)?;
            for batch in self.paths.chunks(128) {
                let check = output(
                    shadow(dir)?
                        .args([
                            "--literal-pathspecs",
                            "diff",
                            "--quiet",
                            "--no-ext-diff",
                            "--no-textconv",
                            &self.original,
                            "--",
                        ])
                        .args(batch),
                )?;
                ensure!(
                    check.status.success(),
                    "Undo refused. Files changed after the preview."
                );
            }
            apply(dir, file.path(), &[])?;
            if let Err(e) = dir.write(INDEX, &encoded) {
                apply(dir, file.path(), &["--reverse"])?;
                return Err(e);
            }
            Ok(())
        } else {
            dir.write(INDEX, &encoded)
        }
    }
}

pub(crate) fn undo(dir: &Store) -> Result<Plan> {
    let mut changes: Vec<Change> = session_json(dir, INDEX, vec![])?;
    let last = changes.pop().context("No recorded file changes")?;
    let put_back = last.fields.get("overwritten") == Some(&Value::Bool(true));
    let restore = prepare(dir, &[&last])?;
    Plan::check(dir, changes, restore, false, put_back)
}

pub(crate) fn rewind(dir: &Store, index: usize) -> Result<Option<Plan>> {
    let mut changes: Vec<Change> = session_json(dir, INDEX, vec![])?;
    let records: Vec<Value> = session_json(dir, "messages.json", vec![])?;
    let commits: HashSet<_> = records
        .iter()
        .skip(index)
        .filter_map(|m| m["commit"].as_str())
        .collect();
    let selected: Vec<_> = changes
        .iter()
        .filter(|c| commits.contains(c.before.as_str()))
        .collect();
    if selected.is_empty() {
        return Ok(None);
    }
    let restore = prepare(dir, &selected)?;
    if restore.paths.is_empty() {
        return Ok(None);
    }
    changes.retain(|c| !commits.contains(c.before.as_str()));
    Plan::check(dir, changes, restore, true, false).map(Some)
}
