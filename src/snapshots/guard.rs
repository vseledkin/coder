//! Protect nested repositories and keep large files out of the shadow index.

// Rust guideline compliant 2026-08-12

use super::{Store, run, shadow};
use anyhow::{Result, ensure};
use icu_normalizer::ComposingNormalizer;
use std::{
    collections::{BTreeSet, HashMap, HashSet},
    ffi::{OsStr, OsString},
    fs,
    io::{ErrorKind, Seek, Write},
    os::unix::{
        ffi::{OsStrExt, OsStringExt},
        fs::MetadataExt,
    },
    path::{Component, Path, PathBuf},
    process::Command,
};

/// Git init probes the volume storing the private repository. A different
/// worktree volume can make a case-only rename look like an added file, and
/// undo would then delete its only copy. Probe existing names without writes.
fn ignores_case(cwd: &Path) -> Option<bool> {
    let entries = fs::read_dir(cwd)
        .ok()?
        .take(200)
        .flatten()
        .map(|e| e.path());
    for path in entries.chain([cwd.to_owned()]) {
        // Changing a Unicode character may expand it or change the way
        // the filesystem compares it. Toggle exactly one ASCII letter.
        let mut other = path.file_name()?.as_bytes().to_vec();
        let Some(letter) = other.iter_mut().find(|b| b.is_ascii_alphabetic()) else {
            continue;
        };
        if letter.is_ascii_lowercase() {
            letter.make_ascii_uppercase();
        } else {
            letter.make_ascii_lowercase();
        }
        let Ok(own) = fs::symlink_metadata(&path) else {
            continue;
        };
        match fs::symlink_metadata(path.with_file_name(OsStr::from_bytes(&other))) {
            Ok(m) => return Some((own.dev(), own.ino()) == (m.dev(), m.ino())),
            Err(e) if e.kind() == ErrorKind::NotFound => return Some(false),
            Err(_) => (),
        }
    }
    None
}

/// An index can already contain both Foo and foo or two spellings of é.
/// If a planned deletion still has an alias in the result, the patch
/// would remove the one physical file that both entries refer to.
pub(super) fn case_aliases(dir: &Store, index: &Path, paths: &[PathBuf]) -> Result<()> {
    let ignore_case = ignores_case(&std::env::current_dir()?).unwrap_or(true);
    // Even a case-sensitive macOS volume can ignore canonical differences.
    if paths.is_empty() || (!ignore_case && !cfg!(target_os = "macos")) {
        return Ok(());
    }
    let nfc = ComposingNormalizer::new_nfc();
    let key = |name: &OsStr| -> OsString {
        if !name.as_bytes().is_ascii()
            && let Some(text) = name.to_str()
        {
            let folded;
            let spelling = if ignore_case {
                folded = text.to_lowercase().to_uppercase();
                &folded
            } else {
                text
            };
            return nfc.normalize(spelling).as_ref().into();
        }
        if ignore_case {
            name.to_ascii_uppercase()
        } else {
            name.to_owned()
        }
    };
    const ERROR: &str =
        "Cannot restore snapshot aliases that differ only in case or Unicode spelling";
    let mut wanted = HashMap::new();
    for path in paths {
        ensure!(wanted.insert(key(path.as_os_str()), path).is_none(), ERROR);
    }
    // Git's icase pathspec can miss Unicode aliases such as É.txt and é.txt.
    // Compare the planned paths against all names in the prospective index.
    let names = run(shadow(dir)?
        .env("GIT_INDEX_FILE", index)
        .args(["ls-files", "-z"]))?;
    for name in names.split(|b| *b == 0).filter(|s| !s.is_empty()) {
        let name = OsStr::from_bytes(name);
        ensure!(
            wanted.get(&key(name)).is_none_or(|p| p.as_os_str() == name),
            ERROR
        );
    }
    Ok(())
}

fn exclude(path: &OsStr) -> OsString {
    let mut bytes = b":(exclude,literal)".to_vec();
    bytes.extend(path.as_bytes());
    OsString::from_vec(bytes)
}

// A name containing LF cannot be encoded in info/exclude, and a project's
// .gitignore can override that file. Persist exact path bytes in the shared
// private repository so shrinking a skipped file never makes it look new.
const LARGE_PATHS: &str = "coder-large-paths";
fn large_paths(repo: &Store) -> Result<BTreeSet<OsString>> {
    let names = match crate::history::files::read(repo, LARGE_PATHS) {
        Ok(names) => names,
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(BTreeSet::new()),
        Err(e) => return Err(e.into()),
    };
    ensure!(names.ends_with(&[0]), "Incomplete snapshot exclusions");
    Ok(names
        .split(|b| *b == 0)
        .filter(|p| !p.is_empty())
        .map(|p| OsStr::from_bytes(p).to_owned())
        .collect())
}

pub(super) fn stage(dir: &Store, repo: &Store, home: Option<&Path>) -> Result<()> {
    let mut exclusions = vec![exclude(OsStr::new("external")), exclude(OsStr::new(".git"))];
    if let Some(home) = home {
        exclusions.push(exclude(home.as_os_str()));
    }
    // Only these operations enumerate the worktree for new index entries.
    // Probe once per checkpoint, including when the working folder changes.
    let ignore_case = ignores_case(&std::env::current_dir()?);
    let scan = || -> Result<Command> {
        let mut git = shadow(dir)?;
        if let Some(value) = ignore_case {
            git.arg("-c").arg(format!("core.ignorecase={value}"));
        }
        Ok(git)
    };
    let others = run(scan()?
        .args([
            "ls-files",
            "--others",
            "--exclude-standard",
            "-z",
            "--",
            ".",
        ])
        .args(&exclusions))?;
    let mut large = large_paths(repo)?;
    let known = large.len();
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
            large.insert(path.as_os_str().to_owned());
        }
    }
    if large.len() != known {
        let mut data = tempfile::NamedTempFile::new_in(&repo.0)?;
        for name in &large {
            data.write_all(name.as_bytes())?;
            data.write_all(&[0])?;
        }
        data.persist(repo.0.join(LARGE_PATHS))?;
    }
    // Keep arbitrarily many literal exclusions out of the argument vector.
    let mut paths = tempfile::tempfile()?;
    paths.write_all(b".\0")?;
    for spec in exclusions
        .into_iter()
        .chain(large.iter().map(|n| exclude(n)))
    {
        paths.write_all(spec.as_bytes())?;
        paths.write_all(&[0])?;
    }
    paths.rewind()?;
    super::checked(super::timed_input(
        scan()?.args(["add", "-A", "--pathspec-from-file=-", "--pathspec-file-nul"]),
        std::time::Duration::from_secs(30),
        paths.into(),
    )?)?;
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
