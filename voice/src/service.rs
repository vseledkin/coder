//! Admit one connection at a time, including while loading or draining.

// Rust guideline compliant 2026-08-12

use super::link::{self, Hello, Packet, Request, VERSION};
use anyhow::{Result, ensure};
use std::{
    fs,
    io::BufReader,
    os::unix::{
        fs::PermissionsExt,
        net::{UnixListener, UnixStream},
    },
    path::{Path, PathBuf},
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
        mpsc,
    },
    time::{Duration, Instant},
};

struct Bound {
    path: PathBuf,
    identity: Option<(u64, u64)>,
    retired: Arc<AtomicBool>,
}

impl Drop for Bound {
    fn drop(&mut self) {
        self.retired.store(true, Ordering::Release);
        if link::identity(&self.path).ok() == Some(self.identity) {
            // Wake the acceptor and unlink only this listener's inode.
            let _ = UnixStream::connect(&self.path);
            let _ = fs::remove_file(&self.path);
        }
    }
}

fn listen(home: &Path) -> Result<(Bound, mpsc::Receiver<UnixStream>)> {
    let path = link::endpoint(home)?;
    // Only the holder of the inherited lifetime lock reaches this point.
    if link::identity(&path)?.is_some() {
        fs::remove_file(&path)?;
    }
    let listener = UnixListener::bind(&path)?;
    let retired = Arc::new(AtomicBool::new(false));
    let bound = Bound {
        identity: link::identity(&path)?,
        path,
        retired: retired.clone(),
    };
    fs::set_permissions(&bound.path, fs::Permissions::from_mode(0o600))?;
    // A zero-capacity rendezvous has no waiting list, even on a cold start.
    let (tx, rx) = mpsc::sync_channel(0);
    std::thread::Builder::new()
        .name("voice-accept".into())
        .spawn(move || {
            for socket in listener.incoming() {
                if retired.load(Ordering::Acquire) {
                    break;
                }
                let socket = match socket {
                    Ok(s) => s,
                    Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                    Err(_) => break,
                };
                if link::authenticate(&socket).is_err() {
                    continue;
                }
                match tx.try_send(socket) {
                    Err(mpsc::TrySendError::Full(socket)) => {
                        let _ = link::send(
                            &socket,
                            &Hello {
                                version: VERSION,
                                ticket: None,
                            },
                        );
                    }
                    Err(mpsc::TrySendError::Disconnected(_)) => break,
                    Ok(()) => {}
                }
            }
        })?;
    Ok((bound, rx))
}

pub struct Session {
    pub ticket: String,
    pub reader: BufReader<UnixStream>,
}

fn begin(socket: UnixStream, ticket: String) -> Result<(Session, Request)> {
    socket.set_read_timeout(Some(link::HANDSHAKE))?;
    socket.set_write_timeout(Some(link::HANDSHAKE))?;
    link::send(
        &socket,
        &Hello {
            version: VERSION,
            ticket: Some(ticket.clone()),
        },
    )?;
    let mut reader = BufReader::new(socket);
    let packet: Packet<Request> = link::read(&mut reader)?;
    ensure!(
        packet.ticket == ticket && packet.body.version == VERSION,
        "Invalid voice request"
    );
    reader.get_ref().set_read_timeout(None)?;
    Ok((Session { ticket, reader }, packet.body))
}

pub fn run(
    home: &Path,
    first: UnixStream,
    idle_ms: u64,
    mut record: impl FnMut(Session, Request) -> Result<()>,
) -> Result<()> {
    let (_bound, requests) = listen(home)?;
    let boot =
        getrandom::u64().map_err(|_| anyhow::anyhow!("Cannot initialize recording tickets"))?;
    let mut socket = first;
    let mut idle = Instant::now();
    for sequence in 1..=u64::MAX {
        if let Ok((session, request)) = begin(socket, format!("{boot:016x}-{sequence}")) {
            record(session, request)?;
            idle = Instant::now();
        } else if sequence == 1 {
            break;
        }
        let limit = Duration::from_millis(idle_ms + 1);
        socket = match requests.recv_timeout(limit.saturating_sub(idle.elapsed())) {
            Ok(s) if idle.elapsed() < limit => s,
            _ => break,
        };
    }
    Ok(())
}
