//! Local window activation, shared by the CLI and optional desktop.
//!
//! This lock conveys a focus request only, never authority or session data.

// Rust guideline compliant 2026-08-12

pub mod dispatch;
pub mod hub;
pub mod packet;
pub mod pair;

use rustix::fs::{Mode, OFlags, open, openat};
use std::{
    fs::{self, File},
    io,
    os::unix::fs::MetadataExt,
    path::Path,
    time::{Duration, SystemTime},
};

/// Request Sessions if a viewer already owns the private lock.
///
/// # Errors
/// Returns validation or OS errors other than missing files.
pub fn focus(home: &Path) -> io::Result<bool> {
    match Lease::open(home, false) {
        Ok(lease) => Ok(lease.is_none()),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(e),
    }
}

/// An exclusive window lease, automatically released on process exit.
#[derive(Debug)]
pub struct Lease {
    file: File,
    home: [u8; 16],
    seen: SystemTime,
}

impl Lease {
    // Never write a PID, session ID or request payload. The kernel releases
    // the lock on exit; keep the inode in place, even after a crash.
    /// Claim the window or request that the current owner show Sessions.
    ///
    /// # Errors
    /// Rejects untrusted directories, invalid lease files, and OS failures.
    pub fn acquire(home: &Path) -> io::Result<Option<Self>> {
        Self::open(home, true)
    }

    fn open(home: &Path, create: bool) -> io::Result<Option<Self>> {
        let flags = OFlags::CLOEXEC | OFlags::NONBLOCK | OFlags::NOFOLLOW;
        let dir = File::from(open(
            home,
            flags | OFlags::DIRECTORY | OFlags::RDONLY,
            Mode::empty(),
        )?);
        let owner = rustix::process::geteuid().as_raw();
        let metadata = dir.metadata()?;
        if metadata.uid() != owner || metadata.mode() & 0o077 != 0 {
            return Err(io::ErrorKind::PermissionDenied.into());
        }
        let file = File::from(openat(
            dir,
            ".scope-window",
            flags
                | OFlags::RDWR
                | if create {
                    OFlags::CREATE
                } else {
                    OFlags::empty()
                },
            Mode::RUSR | Mode::WUSR,
        )?);
        let meta = file.metadata()?;
        if !meta.is_file()
            || meta.uid() != owner
            || meta.mode() & 0o077 != 0
            || meta.nlink() != 1
            || meta.len() != 0
        {
            return Err(io::ErrorKind::PermissionDenied.into());
        }
        let seen = meta.modified()?;
        // A short shared probe (the CLI) can race a new desktop. It is
        // not a viewer: only refresh on conflict with an exclusive owner.
        let mut lock = file.try_lock_shared();
        if create && lock.is_ok() {
            file.unlock()?;
            for _ in 0..10 {
                lock = file.try_lock();
                if !matches!(lock, Err(fs::TryLockError::WouldBlock)) {
                    break;
                }
                match file.try_lock_shared() {
                    Ok(()) => {
                        file.unlock()?;
                        std::thread::sleep(Duration::from_millis(1));
                        lock = Err(fs::TryLockError::Error(io::ErrorKind::WouldBlock.into()));
                    }
                    Err(fs::TryLockError::WouldBlock) => break,
                    Err(fs::TryLockError::Error(e)) => return Err(e),
                }
            }
        }
        match lock {
            Ok(()) => Ok(Some(Self {
                file,
                seen,
                home: hub::binding(&metadata),
            })),
            Err(fs::TryLockError::WouldBlock) => {
                // Advance by at least one second even on coarse filesystems.
                let next = seen
                    .checked_add(Duration::from_secs(1))
                    .ok_or(io::ErrorKind::InvalidData)?;
                file.set_modified(SystemTime::now().max(next))?;
                Ok(None)
            }
            Err(fs::TryLockError::Error(err)) => Err(err),
        }
    }
    /// Consume coalesced focus requests without reading any payload.
    pub fn requested(&mut self) -> bool {
        let Ok(now) = self.file.metadata().and_then(|m| m.modified()) else {
            return false;
        };
        now != std::mem::replace(&mut self.seen, now)
    }
}
