//! Remember a terminal user's explicit Bash choice, never a transcript's agent flag.

// Rust guideline compliant 2026-08-12

use crate::{auth::Store, history, session::Session};
use anyhow::{Result, ensure};
use sha2::{Digest, Sha256};
use std::{
    fs,
    io::{self, IsTerminal},
    os::unix::fs::{DirBuilderExt, MetadataExt},
};

// Keep grants outside sessions so exporting, copying or editing a session
// cannot supply one. Directory identities also distinguish replacements at
// the same path. Don't store connection details or credentials in the grant.
fn fingerprint(s: &Session) -> Result<String> {
    let record = &s.record;
    let dir = fs::metadata(&s.dir.0)?;
    let cwd = fs::metadata(&record.cwd)?;
    let route = &record.route;
    let identity = serde_json::to_vec(&(
        &record.id,
        dir.dev(),
        dir.ino(),
        &record.cwd,
        cwd.dev(),
        cwd.ino(),
        &route.provider,
        &route.base,
        &route.mode,
        &route.key,
        &route.gateway,
        &record.config["connection_id"],
    ))?;
    Ok(crate::session::hex(&Sha256::digest(identity)))
}

/// Called under the selected session's lock, before hooks or the first turn.
/// A flag targets the launch selection only. A subsequent /resume looks up
/// its own grant; --no-bash also suppresses restoration throughout this run.
pub(super) fn resolve(store: &Store, s: &Session, cli: &crate::Cli, launch: bool) -> Result<bool> {
    if cli.prompt.is_some()
        || !(io::stdin().is_terminal() && io::stdout().is_terminal() && io::stderr().is_terminal())
    {
        return Ok(cli.allow_bash);
    }
    let allow = launch && cli.allow_bash;
    if !s.record.interactive() || (!launch && cli.no_bash) {
        return Ok(allow);
    }
    let grants = Store(store.0.join("bash-grants"));
    if allow {
        match fs::DirBuilder::new().mode(0o700).create(&grants.0) {
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => (),
            result => result?,
        }
    }
    match fs::symlink_metadata(&grants.0) {
        Ok(m) => ensure!(
            m.is_dir() && m.mode() & 0o077 == 0,
            "Invalid private Bash grants folder"
        ),
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(false),
        Err(e) => return Err(e.into()),
    }
    let name = crate::session::hex(&Sha256::digest(s.record.id.as_bytes()));
    if cli.no_bash {
        match fs::remove_file(grants.0.join(name)) {
            Err(e) if e.kind() == io::ErrorKind::NotFound => (),
            result => result?,
        }
        return Ok(false);
    }
    if allow {
        grants.write(&name, &serde_json::to_vec(&fingerprint(s)?)?)?;
        return Ok(true);
    }
    let saved = history::session_json(&grants, &name, None::<String>)?;
    Ok(saved.as_deref() == Some(&fingerprint(s)?))
}
