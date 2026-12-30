//! Release the interactive session between turns and refresh it under the same lock.

// Rust guideline compliant 2026-08-12

use super::{OpenMode, PENDING, Record, STATE, Session, Store};
use crate::history::session_json;
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use std::{fs, io::ErrorKind, os::unix::fs::MetadataExt};

/// Changes to transcript.json *alone* are manual edits. They must still go
/// through validation, rollback and edit accounting in Session::prepare.
#[derive(PartialEq)]
pub(crate) struct Revision {
    files: Vec<Option<(u64, u64, i64, i64)>>,
    recovery_required: bool,
}

fn revision(dir: &Store) -> Result<Revision> {
    let mut files = Vec::new();
    let mut recovery_required = false;
    for name in [
        ".state/meta.json",
        "config.json",
        "prompt.md",
        STATE,
        PENDING,
    ] {
        files.push(match fs::symlink_metadata(dir.0.join(name)) {
            Ok(m) => {
                recovery_required |= matches!(name, STATE | PENDING);
                Some((m.ino(), m.len(), m.mtime(), m.mtime_nsec()))
            }
            Err(e) if e.kind() == ErrorKind::NotFound => None,
            Err(e) => return Err(e.into()),
        });
    }
    Ok(Revision {
        files,
        recovery_required,
    })
}

pub(crate) enum Refresh {
    Current,
    Reloaded,
    InvalidConfig(anyhow::Error),
}

pub(super) fn validate_progress(config: &Value) -> Result<()> {
    ensure!(
        config.get("progress_updates").is_none_or(Value::is_boolean),
        "progress_updates must be true or false"
    );
    Ok(())
}

fn saved_config(dir: &Store) -> Result<Value> {
    let config = session_json(dir, "config.json", Value::Null)?;
    ensure!(config.is_object(), "Expected a session config.json object");
    validate_progress(&config)?;
    crate::compaction::validate_settings(&config["compaction"])?;
    Ok(config)
}

impl Session {
    pub(crate) fn idle(&self) -> Result<Revision> {
        let before = revision(&self.dir)?;
        self.lock.file().unlock()?;
        Ok(before)
    }

    /// Never create a missing directory here. An idle session may have been
    /// moved to the trash by another process while the prompt was visible.
    pub(crate) fn reclaim(&self) -> Result<bool> {
        match self.lock.file().try_lock() {
            Err(fs::TryLockError::WouldBlock) => return Ok(false),
            Err(fs::TryLockError::Error(e)) => return Err(e.into()),
            Ok(()) => (),
        }
        self.check_lock()?;
        Ok(true)
    }

    pub(super) fn check_lock(&self) -> Result<()> {
        let path = fs::symlink_metadata(self.dir.0.join(".state/session.lock"))
            .context("This session was removed while the prompt was open")?;
        let held = self.lock.file().metadata()?;
        ensure!(
            (path.dev(), path.ino()) == (held.dev(), held.ino()),
            "Session lock was replaced"
        );
        Ok(())
    }

    /// Load completed turns, pending tool results and usage as a single unit.
    /// Reusing the held descriptor leaves no gap before the next submission.
    pub(crate) fn refresh(
        &mut self,
        store: &Store,
        settings: &Value,
        before: Option<Revision>,
    ) -> Result<Refresh> {
        crate::git::verify_session(&self.record)?;
        ensure!(
            !self.dir.0.is_symlink() && !self.dir.0.join(".state").is_symlink(),
            "Invalid session directory"
        );
        // A broken settings file is recoverable while the editor stays open.
        // Session identity, connection and lock failures still abort the reload.
        let saved = match saved_config(&self.dir) {
            Ok(config) => config,
            Err(error) => return Ok(Refresh::InvalidConfig(error)),
        };
        // An edit during inference predates the idle snapshot. Apply it
        // through the same guarded reload as an idle edit.
        if let Some(before) = before
            && revision(&self.dir)? == before
            // A failed turn can predate both snapshots. Recover its charge and
            // transcript before another input advances the generation or a
            // summary replaces the last billing ID.
            && !before.recovery_required
            && !self.checkpoint_failed
            && self.published.is_none()
            // Equal-length edits can share an mtime. Compare against the last
            // load or write, not a snapshot taken after the previous turn.
            && super::stored_prompt(&self.dir)?.as_deref().map(super::prompt_hash) == self.prompt_hash
            // A temporary --model can legitimately use a different window.
            && (self.run_options.model.is_some()
                || saved["context_window"] == self.record.config["context_window"])
            // Compare the same effective value that open_locked inherits.
            // Otherwise a missing saved setting can force a reload on every
            // Enter, invalidating even a newly drawn completion badge.
            && saved.get("compaction").or_else(|| settings.get("compaction").filter(|v| !v.is_null()))
                == self.record.config.get("compaction")
            && ["progress_updates", "status_line", "pricing_per_token"]
            .iter()
            .all(|key| saved.get(key) == self.record.config.get(key))
        {
            let info = session_json(&self.dir, "session.json", Value::Null)?;
            // A rename need not force a reload, so revision excludes session.json.
            // Check its identity even when the other files are unchanged.
            ensure!(
                info["id"].as_str() == Some(self.record.id.as_str())
                    && info["cwd"].as_str().map(std::path::Path::new)
                        == Some(self.record.cwd.as_path()),
                "Session identity changed"
            );
            if let Some(title) = info["title"].as_str() {
                self.record.title = title.to_owned();
            }
            return Ok(Refresh::Current);
        }
        let mut record = Record::load(&self.dir)?;
        ensure!(
            record.id == self.record.id && record.cwd == self.record.cwd,
            "Session identity changed"
        );
        ensure!(
            self.record.route.permits_refresh(&record.route),
            "The session connection changed. Reopen the session to use its new settings."
        );
        if let Err(error) = super::checked_meter(store, &record.route, &record.config) {
            return Ok(Refresh::InvalidConfig(error));
        }
        if self.record.config["project_instructions"] == false {
            record.config["project_instructions"] = Value::Bool(false);
        }
        let mut next = Self::open_locked(
            store,
            settings,
            record,
            OpenMode::Resume,
            false,
            Some(self.lock.clone()),
        )?;
        next.set_bash(self.record.agent)?;
        // A different transcript protocol requires an explicit conversion.
        // Do not silently convert another terminal's work on a refresh.
        if self.run_options.model.is_some() {
            ensure!(
                self.record.route.provider == next.record.route.provider,
                "The session protocol changed. Reopen the session to apply --model."
            );
        }
        next.apply_run_options(store, self.run_options.clone())?;
        next.checkpoints = std::mem::take(&mut self.checkpoints);
        *self = next;
        Ok(Refresh::Reloaded)
    }

    /// A background title must not overwrite another process's rename or
    /// save this terminal's older model configuration over a newer one.
    pub(crate) fn suggest_title(&mut self, fallback: &str, title: &str) -> Result<()> {
        if !self.reclaim()? {
            return Ok(());
        }
        let updated = crate::history::rename(&self.dir, title, Some(fallback));
        self.lock.file().unlock()?;
        if updated? {
            self.record.title = title.to_owned();
        }
        Ok(())
    }
}
