//! Send complete JSON-RPC lines within the same deadline as their replies.

// Rust guideline compliant 2026-08-12

use nix::{
    errno::Errno,
    fcntl::{FcntlArg, OFlag, fcntl},
    poll::{PollFd, PollFlags, poll},
};
use serde_json::Value;
use std::{
    io::{self, Write},
    os::fd::AsFd,
    process::ChildStdin,
    time::Instant,
};

pub(super) fn send(input: &mut ChildStdin, packet: &Value, deadline: Instant) -> io::Result<()> {
    // Poll alone cannot bound a blocking write larger than the available pipe space.
    let flags = OFlag::from_bits_retain(fcntl(&*input, FcntlArg::F_GETFL)?);
    if !flags.contains(OFlag::O_NONBLOCK) {
        fcntl(&*input, FcntlArg::F_SETFL(flags | OFlag::O_NONBLOCK))?;
    }
    let mut data = serde_json::to_vec(packet).map_err(io::Error::other)?;
    data.push(b'\n');
    let mut pending = data.as_slice();
    while !pending.is_empty() {
        let left = deadline.saturating_duration_since(Instant::now());
        if left.is_zero() {
            return Err(io::ErrorKind::TimedOut.into());
        }
        match input.write(pending) {
            Ok(0) => return Err(io::ErrorKind::WriteZero.into()),
            Ok(n) => pending = &pending[n..],
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                let mut fds = [PollFd::new(input.as_fd(), PollFlags::POLLOUT)];
                let ms = left.as_millis().clamp(1, u128::from(u16::MAX)) as u16;
                match poll(&mut fds, ms) {
                    Ok(_) | Err(Errno::EINTR) => (),
                    Err(e) => return Err(e.into()),
                }
            }
            Err(e) => return Err(e),
        }
    }
    Ok(())
}
