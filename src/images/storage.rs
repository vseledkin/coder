//! Preserve attachment numbers across saved turns, deletions and rewinds.

// Rust guideline compliant 2026-08-12

use crate::auth::Store;
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use std::{
    fs,
    io::{BufRead, BufReader, ErrorKind, Write},
    os::unix::fs::DirBuilderExt,
    path::{Path, PathBuf},
};

/// A session may have no images yet. Never follow a substituted directory.
pub(crate) fn directory(dir: &Store) -> Result<Option<PathBuf>> {
    let path = dir.0.join("images");
    match path.symlink_metadata() {
        Ok(meta) => {
            ensure!(meta.is_dir(), "Invalid session images directory");
            Ok(Some(path))
        }
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e.into()),
    }
}

pub(crate) fn number(path: &Path) -> Option<u64> {
    let stem = path.file_stem()?.to_str()?;
    if !stem.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    stem.parse().ok()
}

/// Freehand saved counts. Coder also saves names, which may have gaps.
pub(crate) fn after(previous: u64, event: &Value) -> u64 {
    let count = event["images"].as_u64().unwrap_or_default();
    let named = event["pictures"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|name| number(Path::new(name.as_str()?)))
        .max()
        .unwrap_or_default();
    previous.saturating_add(count).max(named)
}

fn reserved(dir: &Store) -> Result<u64> {
    // A deleted final attachment can still be named by a saved message.
    // Consult the untrimmed journal once per batch, including rewound turns.
    let path = dir.0.join("log/journal.jsonl");
    ensure!(!dir.0.join("log").is_symlink(), "Invalid session log");
    match path.symlink_metadata() {
        Ok(meta) => ensure!(meta.is_file(), "Invalid session journal"),
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(0),
        Err(e) => return Err(e.into()),
    }
    let mut last = 0;
    for line in BufReader::new(fs::File::open(path)?).lines() {
        if let Ok(event) = serde_json::from_str::<Value>(&line?)
            && crate::history::kind(&event) == Some("user")
            && event["context_only"] != true
        {
            last = after(last, &event);
        }
    }
    Ok(last)
}

pub(super) fn save(dir: &Store, files: &[(&str, &[u8])]) -> Result<Vec<String>> {
    let mut last = reserved(dir)?;
    let folder = match directory(dir)? {
        Some(folder) => folder,
        None => {
            let path = dir.0.join("images");
            fs::DirBuilder::new().mode(0o700).create(&path)?;
            path
        }
    };
    for entry in fs::read_dir(&folder)? {
        if let Some(n) = number(&entry?.path()) {
            last = last.max(n);
        }
    }
    last.checked_add(files.len() as u64)
        .context("Image index exhausted")?;
    // Write all bytes privately before publishing any final names. This
    // leaves no partial image behind after a failed write.
    let mut staged = Vec::with_capacity(files.len());
    for &(ext, bytes) in files {
        let mut tmp = tempfile::NamedTempFile::new_in(&folder)?;
        tmp.write_all(bytes)?;
        staged.push((ext, tmp));
    }
    let mut names = Vec::with_capacity(files.len());
    for (ext, mut tmp) in staged {
        loop {
            last = last.checked_add(1).context("Image index exhausted")?;
            let name = format!("{last:04}.{ext}");
            match tmp.persist_noclobber(folder.join(&name)) {
                Ok(_) => {
                    names.push(name);
                    break;
                }
                Err(e) if e.error.kind() == ErrorKind::AlreadyExists => tmp = e.file,
                Err(e) => return Err(e.error.into()),
            }
        }
    }
    Ok(names)
}
