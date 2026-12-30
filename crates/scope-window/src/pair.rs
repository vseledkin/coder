//! One-shot local pairing for a dedicated, read-only terminal viewer.
//!
//! The rendezvous name is public. Neither the name nor a window lease grants
//! access. Check kernel credentials in both directions before the challenge.

// Rust guideline compliant 2026-08-12

use nix::unistd::{Uid, getppid};
use std::{
    io::{self, Read, Write},
    net::Shutdown,
    os::unix::net::UnixStream,
    path::Path,
    time::Duration,
};

// Distinct from the general discovery/pull protocol. One immutable revision.
const VERSION: &[u8] = b"scope-terminal/2:";
const TIMEOUT: Duration = Duration::from_secs(2);

pub(super) fn rejected() -> io::Error {
    io::ErrorKind::PermissionDenied.into()
}

#[cfg(target_os = "macos")]
pub(super) fn credentials(stream: &UnixStream) -> io::Result<(u32, i32)> {
    use nix::sys::socket::{getsockopt, sockopt::LocalPeerPid};
    let (uid, _) = nix::unistd::getpeereid(stream)?;
    Ok((uid.as_raw(), getsockopt(stream, LocalPeerPid)?))
}

#[cfg(target_os = "linux")]
pub(super) fn credentials(stream: &UnixStream) -> io::Result<(u32, i32)> {
    use nix::sys::socket::{getsockopt, sockopt::PeerCredentials};
    let peer = getsockopt(stream, PeerCredentials)?;
    Ok((peer.uid(), peer.pid()))
}

#[cfg(not(any(target_os = "macos", target_os = "linux")))]
pub(super) fn credentials(_: &UnixStream) -> io::Result<(u32, i32)> {
    Err(io::ErrorKind::Unsupported.into())
}

/// Terminal eligibility is separate from authentication of the child process.
#[must_use]
pub fn eligible(
    requested: bool,
    reviewed_chat: bool,
    local_tty: bool,
    grant_valid: bool,
    hooks_absent: bool,
) -> bool {
    requested && reviewed_chat && local_tty && grant_valid && hooks_absent
}

fn matches_peer(uid: u32, pid: i32, expected: u32) -> bool {
    expected > 1 && uid == Uid::effective().as_raw() && u32::try_from(pid).ok() == Some(expected)
}

pub(super) fn check(stream: &UnixStream, expected: u32) -> io::Result<()> {
    let (uid, pid) = credentials(stream)?;
    if !matches_peer(uid, pid, expected) {
        return Err(rejected());
    }
    // Darwin inherits the listener's O_NONBLOCK on accept. Only the bounded
    // startup handshake may wait. Publication below is always nonblocking.
    stream.set_nonblocking(false)?;
    stream.set_read_timeout(Some(TIMEOUT))?;
    stream.set_write_timeout(Some(TIMEOUT))
}

pub(super) fn expect(stream: &mut UnixStream, bytes: &[u8]) -> io::Result<()> {
    let mut buf = [0; 64];
    let dst = buf.get_mut(..bytes.len()).ok_or_else(rejected)?;
    stream.read_exact(dst)?;
    if dst != bytes {
        return Err(rejected());
    }
    Ok(())
}

/// Verify the unreaped viewer child and disable further input to Coder.
///
/// # Errors
/// Rejects mismatched peer credentials, revision, challenge or socket errors.
pub fn authorize(mut stream: UnixStream, child: u32, revision: &str) -> io::Result<UnixStream> {
    check(&stream, child)?;
    expect(&mut stream, VERSION)?;
    expect(&mut stream, revision.as_bytes())?;
    let mut challenge = [0; 32];
    getrandom::fill(&mut challenge).map_err(|_| rejected())?;
    stream.write_all(&challenge)?;
    expect(&mut stream, &challenge)?;
    // Require the peer to relinquish its write half. A second shutdown of
    // that direction can fail with ENOTCONN on Darwin.
    if stream.read(&mut [0])? != 0 {
        return Err(rejected());
    }
    stream.set_nonblocking(true)?;
    Ok(stream)
}

/// Connect only to the spawning parent, then relinquish the write direction.
///
/// # Errors
/// Rejects mismatched parent credentials or unavailable handshakes.
pub fn connect(path: &Path, revision: &str) -> io::Result<UnixStream> {
    let parent = u32::try_from(getppid().as_raw()).map_err(|_| rejected())?;
    let mut stream = UnixStream::connect(path)?;
    check(&stream, parent)?;
    let mut challenge = [0; 32];
    stream.write_all(VERSION)?;
    stream.write_all(revision.as_bytes())?;
    stream.read_exact(&mut challenge)?;
    stream.write_all(&challenge)?;
    stream.shutdown(Shutdown::Write)?;
    stream.set_read_timeout(None)?;
    Ok(stream)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dispatch::{
        Message,
        Phase::{Failed, Returned, Running},
        Validator, Visit,
    };

    #[test]
    fn guard_and_nested_stream_receipt() {
        let mut rows = Vec::new();
        for mask in [0u32, 255, 254, 253, 251, 247, 239, 223, 191, 127] {
            let bit = |n: u32| mask & (1u32 << n) != 0;
            let uid = Uid::effective().as_raw() ^ u32::from(!bit(5));
            let pid = if bit(6) { 42 } else { 41 };
            let (mut parent, mut child) = UnixStream::pair().unwrap();
            child.write_all(&[u8::from(bit(7)); 32]).unwrap();
            let admitted = eligible(bit(0), bit(1), bit(2), bit(3), bit(4))
                && matches_peer(uid, pid, 42)
                && expect(&mut parent, &[1; 32]).is_ok();
            rows.push([0, mask, u32::from(admitted)]);
        }
        let v = |phase, site, id, frame| {
            Message::Visit(Visit {
                phase,
                site,
                id,
                frame,
            })
        };
        let mut validator = Validator::default();
        for (i, event) in [
            v(Running, 7, 1, 0),
            v(Running, 32, 2, 1),
            v(Returned, 7, 1, 0),
            v(Running, 33, 3, 2),
            v(Returned, 32, 2, 1),
            v(Running, 33, 3, 1),
            v(Failed, 33, 3, 1),
            Message::End,
            v(Failed, 7, 1, 0),
            v(Running, 8, 5, 0),
            v(Running, 8, 4, 0),
            v(Returned, 7, 4, 0),
            v(Returned, 8, 4, 0),
            Message::End,
            v(Running, 1, 5, 0),
        ]
        .into_iter()
        .enumerate()
        {
            let accepted = Message::decode(event.encode()).is_some_and(|m| validator.accept(m));
            rows.push([1, i as u32 + 1, u32::from(accepted)]);
        }
        assert_eq!(rows.iter().filter(|r| r[0] == 0 && r[2] == 1).count(), 1);
        if let Some(dir) = std::env::var_os("SCOPE_TEST_RECEIPTS") {
            let file = std::fs::File::create_new(Path::new(&dir).join("scopeAttach.json")).unwrap();
            serde_json::to_writer(file, &rows).unwrap();
        }
    }
}
