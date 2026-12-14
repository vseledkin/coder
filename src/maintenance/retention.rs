//! Cleanup eligibility for snapshot repositories and session data.

// Rust guideline compliant 2026-08-12

use std::{fs, io, os::unix::fs::OpenOptionsExt, path::Path};

/// Only the last newline belongs to the record, even when the name ends in one.
pub(super) fn missing_workdir(marker: &str) -> bool {
    let work = marker.strip_suffix('\n').unwrap_or(marker);
    let path = Path::new(work);
    path.is_absolute()
        && matches!(path.try_exists(), Ok(false))
        && (work == marker || matches!(Path::new(marker).try_exists(), Ok(false)))
}

/// A missing lock is normal for a preview or an older trash entry. A busy
/// or unreadable one must prevent both removal and a promise of removal.
pub(super) fn guard(path: &Path, create: bool) -> io::Result<Option<fs::File>> {
    let opened = fs::OpenOptions::new()
        .read(true)
        .write(create)
        .create(create)
        .mode(0o600)
        .custom_flags(nix::libc::O_NOFOLLOW | nix::libc::O_NONBLOCK)
        .open(path);
    let file = match opened {
        Err(e) if !create && e.kind() == io::ErrorKind::NotFound => return Ok(None),
        other => other?,
    };
    if !file.metadata()?.is_file() {
        return Err(io::ErrorKind::InvalidData.into());
    }
    file.try_lock()?;
    Ok(Some(file))
}
