//! Rendezvous for a paired terminal relay and the same installed desktop.
//!
//! A public address is never a capability. Verify both peer executables and
//! the home binding before accepting an observation. This is not a sandbox for
//! hostile code running with control of the desktop account.

// Rust guideline compliant 2026-08-12

use crate::pair::{check, credentials, expect, rejected};
use std::{
    fs,
    io::{self, Read, Write},
    os::unix::{
        fs::{DirBuilderExt, MetadataExt},
        net::{UnixListener, UnixStream},
    },
    path::{Path, PathBuf},
};

const MAGIC: &[u8] = b"scope-hub/2:";

#[cfg(target_os = "macos")]
fn image(stream: &UnixStream, _pid: i32) -> io::Result<PathBuf> {
    use nix::sys::socket::{audit_token_t, getsockopt, sockopt::LocalPeerToken};
    use std::{ffi::OsStr, os::unix::ffi::OsStrExt};
    // libproc.h, macOS 11+. Use the kernel token rather than resolving a
    // numeric PID after an exit and possible PID reuse.
    unsafe extern "C" {
        fn proc_pidpath_audittoken(
            token: *mut audit_token_t,
            buffer: *mut std::ffi::c_void,
            size: u32,
        ) -> i32;
    }
    let mut token = getsockopt(stream, LocalPeerToken)?;
    let mut bytes = [0u8; 4096];
    // SAFETY: nix's repr(C) token is the unmodified LOCAL_PEERTOKEN result.
    // The buffer is writable for the stated length. Neither pointer escapes.
    let n = unsafe {
        proc_pidpath_audittoken(&mut token, bytes.as_mut_ptr().cast(), bytes.len() as u32)
    };
    if n <= 0 {
        return Err(rejected());
    }
    let end = bytes.iter().position(|&b| b == 0).ok_or_else(rejected)?;
    Ok(PathBuf::from(OsStr::from_bytes(&bytes[..end])))
}

#[cfg(target_os = "linux")]
fn image(_: &UnixStream, pid: i32) -> io::Result<PathBuf> {
    fs::read_link(format!("/proc/{pid}/exe"))
}

#[cfg(not(any(target_os = "macos", target_os = "linux")))]
fn image(_: &UnixStream, _: i32) -> io::Result<PathBuf> {
    Err(rejected())
}

fn verify(stream: &UnixStream) -> io::Result<()> {
    let (_, pid) = credentials(stream)?;
    check(stream, u32::try_from(pid).map_err(|_| rejected())?)?;
    let own = std::env::current_exe()?.canonicalize()?;
    if image(stream, pid)? != own {
        return Err(rejected());
    }
    #[cfg(target_os = "linux")]
    {
        let a = fs::metadata("/proc/self/exe")?;
        let b = fs::metadata(format!("/proc/{pid}/exe"))?;
        if (a.dev(), a.ino()) != (b.dev(), b.ino()) {
            return Err(rejected());
        }
    }
    Ok(())
}

/// Per-home address with no saved session ID or bearer token.
#[derive(Debug)]
pub struct Address {
    path: PathBuf,
    home: [u8; 16],
}

pub(super) fn binding(meta: &fs::Metadata) -> [u8; 16] {
    let mut bytes = [0; 16];
    bytes[..8].copy_from_slice(&meta.dev().to_be_bytes());
    bytes[8..].copy_from_slice(&meta.ino().to_be_bytes());
    bytes
}

impl Address {
    /// Resolve the private per-home directory outside the project.
    ///
    /// # Errors
    /// Rejects redirects, unsafe homes, unsafe temp roots and nonprivate paths.
    pub fn new(home: &Path) -> io::Result<Self> {
        let uid = rustix::process::geteuid().as_raw();
        let meta = home.symlink_metadata()?;
        let tmp = Path::new("/tmp").canonicalize()?;
        let root = tmp.symlink_metadata()?;
        if !meta.is_dir()
            || meta.uid() != uid
            || meta.mode() & 0o077 != 0
            || root.uid() != 0
            || root.mode() & 0o1000 == 0
        {
            return Err(rejected());
        }
        let dir = tmp.join(format!("scope-{uid}-{:x}-{:x}", meta.dev(), meta.ino()));
        if let Err(e) = fs::DirBuilder::new().mode(0o700).create(&dir)
            && e.kind() != io::ErrorKind::AlreadyExists
        {
            return Err(e);
        }
        let m = dir.symlink_metadata()?;
        if !m.is_dir() || m.uid() != uid || m.mode() & 0o077 != 0 {
            return Err(rejected());
        }
        Ok(Self {
            path: dir.join("window"),
            home: binding(&meta),
        })
    }

    /// Bind only while holding this home's exclusive window lease.
    ///
    /// # Errors
    /// Returns binding errors. Never replace a non-socket or foreign entry.
    pub fn listen(&self, lease: &crate::Lease) -> io::Result<UnixListener> {
        use std::os::unix::fs::FileTypeExt;
        if self.home != lease.home {
            return Err(rejected());
        }
        if let Ok(m) = self.path.symlink_metadata() {
            if !m.file_type().is_socket() || m.uid() != rustix::process::geteuid().as_raw() {
                return Err(rejected());
            }
            fs::remove_file(&self.path)?;
        }
        UnixListener::bind(&self.path)
    }

    /// Verify a desktop and grant it one structural feed. No other data is read.
    ///
    /// # Errors
    /// Returns connection, identity, version or challenge errors.
    pub fn send_to(&self, revision: &str, alias: u64, base: u64) -> io::Result<UnixStream> {
        let mut s = UnixStream::connect(&self.path)?;
        verify(&s)?;
        s.write_all(MAGIC)?;
        s.write_all(revision.as_bytes())?;
        let mut nonce = [0; 32];
        getrandom::fill(&mut nonce).map_err(|_| rejected())?;
        s.write_all(&nonce)?;
        expect(&mut s, &self.home)?;
        expect(&mut s, &nonce)?;
        verify(&s)?;
        s.write_all(&alias.to_be_bytes())?;
        s.write_all(&base.to_be_bytes())?;
        expect(&mut s, b"ready")?;
        Ok(s)
    }

    /// Authenticate the relay before allocating a new desktop feed.
    ///
    /// # Errors
    /// Rejects foreign processes, mismatched revisions and invalid aliases.
    pub fn admit(&self, s: &mut UnixStream, revision: &str) -> io::Result<(u64, u64)> {
        verify(s)?;
        expect(s, MAGIC)?;
        expect(s, revision.as_bytes())?;
        let mut nonce = [0; 32];
        s.read_exact(&mut nonce)?;
        s.write_all(&self.home)?;
        s.write_all(&nonce)?;
        let mut id = [0; 8];
        s.read_exact(&mut id)?;
        let alias = u64::from_be_bytes(id);
        s.read_exact(&mut id)?;
        if alias == 0 {
            return Err(rejected());
        }
        verify(s)?;
        s.set_read_timeout(None)?;
        s.write_all(b"ready")?;
        Ok((alias, u64::from_be_bytes(id)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::PermissionsExt;

    #[test]
    fn bind_only_the_leased_home_and_reject_revision_or_home_mismatch() {
        let mut rand = [0; 16];
        getrandom::fill(&mut rand).unwrap();
        let root =
            PathBuf::from("/tmp").join(format!("scope-test-{:x}", u128::from_be_bytes(rand)));
        fs::DirBuilder::new().mode(0o700).create(&root).unwrap();
        let other = root.join("other");
        fs::DirBuilder::new().mode(0o700).create(&other).unwrap();
        let a = Address::new(&root).unwrap();
        let b = Address::new(&other).unwrap();
        let lease = crate::Lease::acquire(&root).unwrap().unwrap();
        assert!(b.listen(&lease).is_err());
        let listener = a.listen(&lease).unwrap();
        for (peer, rev, ok) in [(&a, "A", true), (&a, "B", false), (&b, "A", false)] {
            std::thread::scope(|scope| {
                let server = scope.spawn(|| {
                    let (mut s, _) = listener.accept().unwrap();
                    peer.admit(&mut s, "A")
                });
                let result = a.send_to(rev, 17, 5);
                assert_eq!(result.is_ok(), ok);
                drop(result);
                let receipt = server.join().unwrap();
                assert_eq!(receipt.ok(), ok.then_some((17, 5)));
            });
        }
        drop(listener);
        fs::remove_file(&a.path).unwrap();
        fs::write(&a.path, b"unrelated").unwrap();
        assert!(a.listen(&lease).is_err());
        assert_eq!(fs::read(&a.path).unwrap(), b"unrelated");
        fs::remove_file(&a.path).unwrap();
        for addr in [a, b] {
            fs::remove_dir(addr.path.parent().unwrap()).unwrap();
        }
        fs::set_permissions(&other, fs::Permissions::from_mode(0o755)).unwrap();
        assert!(Address::new(&other).is_err());
        fs::remove_dir_all(root).unwrap();
    }
}
