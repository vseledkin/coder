//! Resolve explicit session IDs before reading potentially damaged metadata.

// Rust guideline compliant 2026-08-12

use super::{Record, Store};
use anyhow::{Context, Result, ensure};
use std::fs;

pub(super) fn select(
    store: &Store,
    prefix: &str,
    load: fn(&Store) -> Result<Record>,
) -> Result<Record> {
    ensure!(!prefix.trim().is_empty(), "Supply a nonempty session ID");
    let root = store.sessions()?;
    ensure!(root.is_dir(), "No session with that ID");
    let mut selected = None;
    for entry in fs::read_dir(root)? {
        let entry = entry?;
        if entry
            .file_name()
            .as_encoded_bytes()
            .starts_with(prefix.as_bytes())
            && entry.file_type()?.is_dir()
        {
            ensure!(
                selected.is_none(),
                "Ambiguous session ID. Supply more characters."
            );
            selected = Some(entry);
        }
    }
    let entry = selected.context("No session with that ID")?;
    let record = load(&Store(entry.path()))?;
    ensure!(
        entry.file_name() == record.id.as_str(),
        "Session ID mismatch"
    );
    Ok(record)
}
