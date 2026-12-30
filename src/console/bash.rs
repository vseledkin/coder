//! Remember a terminal user's explicit Bash choice, never a transcript's agent flag.

// Rust guideline compliant 2026-08-12

use crate::{
    auth::Store,
    control::Control,
    history,
    session::Session,
    terminal::{self, dialog},
};
use anyhow::{Context, Result, ensure};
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum Choice {
    Inherit,
    Allow,
    Revoke,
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
    let choice = if allow {
        Choice::Allow
    } else if cli.no_bash {
        Choice::Revoke
    } else {
        Choice::Inherit
    };
    grant(store, s, choice)
}

fn grant(store: &Store, s: &Session, choice: Choice) -> Result<bool> {
    let grants = Store(store.0.join("bash-grants"));
    if choice == Choice::Allow {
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
        Err(e) if e.kind() == io::ErrorKind::NotFound && choice != Choice::Allow => {
            return Ok(false);
        }
        Err(e) => return Err(e.into()),
    }
    let name = crate::session::hex(&Sha256::digest(s.record.id.as_bytes()));
    if choice == Choice::Revoke {
        match fs::remove_file(grants.0.join(name)) {
            Err(e) if e.kind() == io::ErrorKind::NotFound => (),
            result => result?,
        }
        return Ok(false);
    }
    if choice == Choice::Allow {
        grants.write(&name, &serde_json::to_vec(&fingerprint(s)?)?)?;
        return Ok(true);
    }
    let saved = history::session_json(&grants, &name, None::<String>)?;
    Ok(saved.as_deref() == Some(&fingerprint(s)?))
}

/// Change only the idle, selected chat. Never treat command text as consent.
pub(super) fn tools(
    store: &Store,
    s: &mut Session,
    control: &mut Control,
    no_bash: bool,
) -> Result<()> {
    ensure!(
        terminal::enabled(),
        "Use /tools in full-screen chat or start with --allow-bash."
    );
    ensure!(!no_bash, "Bash is locked off by --no-bash for this run.");
    let _questions = dialog::Questions;
    let persistent = s.record.interactive() && control.session_program.is_none();
    let scope = if persistent {
        "Remembered for this chat and connection."
    } else {
        "Applies to this open chat only."
    };
    let selected = dialog::select_at(
        if s.record.agent {
            "Tools · Bash is on"
        } else {
            "Tools · Bash is off"
        },
        &format!(
            "{scope}\nThe model can run commands as you, without a sandbox or further confirmation. Output goes to the provider."
        ),
        vec![
            ("off".into(), "Disable Bash".into()),
            ("on".into(), "Enable Bash".into()),
        ],
        false,
        usize::from(s.record.agent),
    );
    let Some(selected) = selected else {
        return Ok(());
    };
    let enabled = selected == "on";
    // Disable must retry a failed durable revocation even when locally off.
    if enabled && s.record.agent {
        return Ok(());
    }
    // A failed write must not enable execution. A failed removal must not
    // leave this terminal running commands while the user repairs storage.
    if enabled && persistent {
        grant(store, s, Choice::Allow)?;
    }
    s.set_bash(enabled)?;
    control.set_bash(enabled);
    if !enabled && persistent {
        grant(store, s, Choice::Revoke)
            .context("Bash is off here, but the saved grant could not be removed")?;
    }
    ui_println!(
        "Bash is {} for this chat.",
        if enabled { "on" } else { "off" }
    );
    Ok(())
}
