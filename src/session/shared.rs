//! Release the interactive session between turns and refresh it under the same lock.

// Rust guideline compliant 2026-08-12

use super::{OpenMode, PENDING, Record, STATE, Session, Store};
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use std::{fs, io::ErrorKind, os::unix::fs::MetadataExt};

/// Changes to transcript.json *alone* are manual edits. They must still go
/// through validation, rollback and edit accounting in Session::prepare.
#[derive(PartialEq)]
pub(crate) struct Revision(Vec<Option<(u64, u64, i64, i64)>>);

fn revision(dir: &Store) -> Result<Revision> {
    let mut files = Vec::new();
    for name in [
        ".state/meta.json",
        "config.json",
        "prompt.md",
        STATE,
        PENDING,
    ] {
        files.push(match fs::metadata(dir.0.join(name)) {
            Ok(m) => Some((m.ino(), m.len(), m.mtime(), m.mtime_nsec())),
            Err(e) if e.kind() == ErrorKind::NotFound => None,
            Err(e) => return Err(e.into()),
        });
    }
    Ok(Revision(files))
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
        let path = fs::metadata(self.dir.0.join(".state/session.lock"))
            .context("This session was removed while the prompt was open")?;
        let held = self.lock.file().metadata()?;
        ensure!(
            (path.dev(), path.ino()) == (held.dev(), held.ino()),
            "Session lock was replaced"
        );
        Ok(true)
    }

    /// Load completed turns, pending tool results and usage as a single unit.
    /// Reusing the held descriptor leaves no gap before the next submission.
    pub(crate) fn refresh(
        &mut self,
        store: &Store,
        settings: &Value,
        before: Revision,
    ) -> Result<bool> {
        if revision(&self.dir)? == before {
            let info: Value = self.dir.read("session.json", Value::Null)?;
            if let Some(title) = info["title"].as_str() {
                self.record.title = title.to_owned();
            }
            return Ok(false);
        }
        let mut record = Record::load(&self.dir)?;
        ensure!(
            record.id == self.record.id && record.cwd == self.record.cwd,
            "Session identity changed"
        );
        // A model change can select another protocol on the same gateway.
        // Never silently redirect this process's credentials to a new service.
        let mut expected = self.record.route.clone();
        expected.select_model(&record.route.model);
        ensure!(
            expected.provider == record.route.provider
                && expected.base == record.route.base
                && expected.key == record.route.key
                && expected.mode == record.route.mode
                && expected.gateway == record.route.gateway,
            "The session connection changed. Reopen the session to use its new settings."
        );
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
        Ok(true)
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
