//! The paired child survives closing the desktop. Never read session files or
//! accept any command. Keep only a bounded in-memory suffix for reattachment.

// Rust guideline compliant 2026-08-12

use super::REVIEWED;
use scope_window::{
    hub::Address,
    packet::{History, Packet, Stream},
};
use std::{
    io::{self, Read, Write},
    os::unix::net::UnixStream,
    path::{Path, PathBuf},
    process::Command,
    sync::mpsc,
    thread,
    time::{Duration, Instant},
};

const RETRY: Duration = Duration::from_millis(350);

fn replay(history: &History, address: &Address, alias: u64) -> io::Result<UnixStream> {
    let mut socket = address.send_to(REVIEWED, alias, history.base())?;
    for packet in history.records() {
        send(&mut socket, packet)?;
    }
    socket.set_read_timeout(Some(Duration::from_millis(1)))?;
    Ok(socket)
}

fn send(socket: &mut UnixStream, packet: Packet) -> io::Result<()> {
    socket.write_all(&packet.encode().ok_or(io::ErrorKind::InvalidData)?)
}

fn pump(rx: mpsc::Receiver<Packet>, address: Address, alias: u64, base: u64) -> io::Result<()> {
    let mut history = History::after(base);
    let mut output = None;
    let start = Instant::now();
    let mut retry = start;
    loop {
        if output.is_none() && Instant::now() >= retry {
            output = replay(&history, &address, alias).ok();
            retry = Instant::now() + RETRY;
        }
        match rx.recv_timeout(RETRY) {
            Ok(packet) => {
                history.push(packet)?;
                if output
                    .as_mut()
                    .is_some_and(|socket| send(socket, packet).is_err())
                {
                    output = None;
                }
                if packet == Packet::End {
                    // A short chat may finish before the first window binds.
                    while output.is_none() && start.elapsed() < Duration::from_secs(4) {
                        thread::sleep(RETRY);
                        output = replay(&history, &address, alias).ok();
                    }
                    return Ok(());
                }
            }
            Err(mpsc::RecvTimeoutError::Timeout) => {
                // A desktop must be silent after admission. EOF also detaches it.
                if let Some(s) = &mut output
                    && !matches!(s.read(&mut [0]),Err(e) if matches!(e.kind(),io::ErrorKind::TimedOut|io::ErrorKind::WouldBlock))
                {
                    output = None;
                }
            }
            Err(mpsc::RecvTimeoutError::Disconnected) => {
                return Err(io::ErrorKind::UnexpectedEof.into());
            }
        }
    }
}

/// Start the installed desktop once on explicit opt-in. Afterwards only
/// reconnect when the user opens it again. Never relaunch on close.
///
/// # Errors
/// Returns pairing, home validation, stream or startup failures.
pub fn run(path: &Path) -> io::Result<()> {
    run_from(path, None)
}

/// Restore a paired relay without launching or focusing a desktop.
///
/// # Errors
/// Rejects invalid pairing, home, and transport state.
pub fn restore(path: &Path, base: u64) -> io::Result<()> {
    run_from(path, Some(base))
}

fn run_from(path: &Path, resume: Option<u64>) -> io::Result<()> {
    let home = PathBuf::from(std::env::var_os("CODER_HOME").ok_or(io::ErrorKind::NotFound)?);
    let address = Address::new(&home)?;
    let mut stream = scope_window::pair::connect(path, REVIEWED)?;
    if resume.is_none() && !scope_window::focus(&home)? {
        let mut window = Command::new(std::env::current_exe()?)
            .arg("--sessions")
            .spawn()?;
        thread::Builder::new()
            .name("scope-reaper".into())
            .spawn(move || {
                let _ = window.wait();
            })?;
    }
    let mut id = [0; 8];
    stream.read_exact(&mut id)?;
    let alias = u64::from_be_bytes(id);
    if alias == 0 {
        return Err(io::ErrorKind::InvalidData.into());
    }
    let base = resume.unwrap_or_default();
    let (tx, rx) = mpsc::sync_channel(512);
    thread::Builder::new()
        .name("terminal-observations".into())
        .spawn(move || {
            let mut validator = Stream::after(base);
            let mut bytes = [0; 64];
            while stream.read_exact(&mut bytes).is_ok() {
                let Some(packet) = Packet::decode(bytes).filter(|p| validator.accept(*p)) else {
                    break;
                };
                if tx.send(packet).is_err() || packet == Packet::End {
                    break;
                }
            }
        })?;
    pump(rx, address, alias, base)
}

#[cfg(test)]
mod tests {
    use super::*;
    use scope_window::dispatch::{Phase, Visit};
    #[test]
    fn a_replay_discards_whole_nested_groups_and_preserves_absolute_ids() {
        let mut history = History::default();
        let mut validator = Stream::default();
        for id in (1..=4096).step_by(2) {
            for (site, visit, frame, phase) in [
                (7, id, 0, Phase::Running),
                (32, id + 1, id, Phase::Running),
                (32, id + 1, id, Phase::Returned),
                (7, id, 0, Phase::Returned),
            ] {
                let packet = Packet::Visit(
                    Visit {
                        site,
                        id: visit,
                        frame,
                        phase,
                    },
                    id,
                );
                assert!(validator.accept(packet));
                history.push(packet).unwrap();
                assert!(history.records().len() <= 2048);
            }
        }
        assert_eq!(history.base(), 3072);
        let mut replay = Stream::after(history.base());
        assert!(history.records().all(|packet| replay.accept(packet)));
        assert!(replay.accept(Packet::End));
    }
}
