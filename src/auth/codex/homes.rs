//! Keep the standalone Codex account separate from a Coder-owned sign-in.

// Rust guideline compliant 2026-08-12

use super::{Control, Data, LINK, PRIVATE, RETRY, Store, file, read};
use anyhow::{Context, Result, ensure};
use std::{
    env, fs,
    os::unix::fs::{DirBuilderExt, PermissionsExt},
    path::{Path, PathBuf},
};

pub(super) fn shared(store: &Store) -> Result<PathBuf> {
    let home = env::var_os("CODEX_HOME")
        .filter(|p| !p.is_empty())
        .map(PathBuf::from)
        .or_else(|| env::home_dir().map(|p| p.join(".codex")))
        .context("Set HOME to use Codex.")?;
    ensure!(
        home.is_absolute(),
        "Use an absolute CODEX_HOME for Codex login."
    );
    let home = if home.try_exists()? {
        home.canonicalize()?
    } else {
        home
    };
    ensure!(
        home != store.0 && home != store.0.join("codex"),
        "CODEX_HOME must be separate from Coder's credential directories."
    );
    Ok(home)
}

pub(super) fn private(store: &Store) -> Result<PathBuf> {
    let home = store.0.join("codex");
    ensure!(
        !home.is_symlink() && !home.join("auth.json").is_symlink(),
        "Refusing a symbolic link in Coder's private Codex credentials."
    );
    ensure!(
        home != shared(store)?,
        "Codex credential directories overlap."
    );
    Ok(home)
}

fn local(data: &Data) -> bool {
    data.extra.get(PRIVATE).is_some_and(|v| v == true)
}

pub(super) fn install(store: &Store, staging: &Path) -> Result<()> {
    // Publish only the new login's own auth file, never the external cache
    // or any extra Codex state created during the interactive login.
    let file::Session::Active(grant) = file::cached(staging)? else {
        anyhow::bail!("Codex did not save a usable ChatGPT session in Coder's private directory.");
    };
    let _guard = store.lock("codex.lock")?;
    let home = private(store)?;
    fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(&home)?;
    fs::set_permissions(&home, fs::Permissions::from_mode(0o700))?;
    let target = home.join("auth.json");
    let previous = if target.try_exists()? {
        Some(fs::read(&target)?)
    } else {
        None
    };
    let cache = Store(home);
    cache.write("auth.json", &fs::read(staging.join("auth.json"))?)?;
    if let Err(error) = store.set_codex_link(Some(&grant.fingerprint), true) {
        match previous {
            Some(bytes) => cache.write("auth.json", &bytes)?,
            None => fs::remove_file(target)?,
        }
        return Err(error);
    }
    Ok(())
}

// Promote a matching login once. A later logout in the shared client must
// not silently resurrect the old local account.
pub(super) fn select(store: &Store, link: &str, control: Option<&Control>) -> Result<PathBuf> {
    let external = shared(store)?;
    if !local(&store.load()?) {
        return Ok(external);
    }
    let candidate = read(&external, false, control);
    if let Some(control) = control {
        control.check()?;
    }
    if let Ok(Some(grant)) = candidate
        && grant.fingerprint == link
    {
        let _guard = store.lock("auth.lock")?;
        let mut data = store.load()?;
        ensure!(data.codex_link() == Some(link), RETRY);
        data.extra.remove(PRIVATE);
        store.save(&data)?;
        return Ok(external);
    }
    private(store)
}

pub(crate) fn forget_private(store: &Store) -> Result<()> {
    let _guard = store.lock("codex.lock")?;
    let path = private(store)?.join("auth.json");
    let _auth = store.lock("auth.lock")?;
    let mut data = store.load()?;
    if path.try_exists()? {
        fs::remove_file(path)?;
    }
    if local(&data) {
        data.extra.remove(PRIVATE);
        data.extra.remove(LINK);
        store.save(&data)?;
    }
    ui_println!("Removed Coder's private Codex login. Standalone Codex was left unchanged.");
    Ok(())
}

pub(crate) fn status(store: &Store, data: &Data) -> bool {
    let linked = data.codex_link().is_some();
    if linked {
        let source = if local(data) {
            "private Coder login"
        } else {
            "shared Codex login"
        };
        ui_println!("ChatGPT (codex): linked · {source}.");
    }
    if store.0.join("codex/auth.json").is_file() {
        ui_println!("Private Codex credentials saved. Remove with coder logout codex-local.");
    }
    linked
}
