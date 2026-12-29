//! Start a shared helper only for an explicit recording. Dropping a connection cancels it.

// Rust guideline compliant 2026-08-12

use super::{
    Event, MODEL_SHA1, Settings, helper_path, isolator_path,
    link::{self, Hello, Packet, Request, VERSION},
};
use anyhow::{Context, Result, ensure};
use std::{
    fs::{File, OpenOptions, TryLockError},
    io::BufReader,
    net::Shutdown,
    os::{
        fd::OwnedFd,
        unix::{fs::OpenOptionsExt, net::UnixStream, process::CommandExt},
    },
    path::Path,
    process::{Command, Stdio},
    sync::{Arc, OnceLock, mpsc},
};

pub(super) fn request(home: &Path, s: &Settings) -> Result<Request> {
    Ok(Request {
        version: VERSION,
        model: std::path::absolute(s.model(home))?,
        sha1: s.model_path.is_none().then(|| MODEL_SHA1.into()),
        isolate: std::path::absolute(isolator_path(home))?,
        input_wav: std::env::var_os("CODER_VOICE_INPUT_WAV")
            .map(std::path::absolute)
            .transpose()?,
        language: s.language.clone(),
        partial_ms: s.partial_ms,
        pause_ms: s.pause_ms,
        silence_stop_ms: s.silence_stop_ms,
        bindings: s.command_config(),
    })
}

fn launch(home: &Path, program: &Path, lock: File) -> Result<UnixStream> {
    // The inherited descriptor retains the same flock across exec, including
    // if the launcher dies before the service starts accepting connections.
    let (client, first) = UnixStream::pair()?;
    let mut child = Command::new(program)
        .arg("daemon")
        .arg(home)
        .process_group(0)
        .stdin(Stdio::from(lock))
        .stdout(Stdio::from(OwnedFd::from(first)))
        .stderr(super::diagnostics())
        .spawn()
        .context("Could not start coder-voice. Install the matching helper")?;
    std::thread::Builder::new()
        .name("voice-reap".into())
        .spawn(move || {
            let _ = child.wait();
        })?;
    Ok(client)
}

pub(super) fn connect(home: &Path, program: &Path) -> Result<Option<UnixStream>> {
    let root = home.canonicalize()?;
    let path = link::endpoint(&root)?;
    let lock = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .custom_flags(nix::libc::O_NOFOLLOW)
        .mode(0o600)
        .open(root.join("voice.lock"))?;
    match lock.try_lock() {
        Ok(()) => launch(&root, program, lock).map(Some),
        Err(TryLockError::WouldBlock) => {
            if link::identity(&path)?.is_none() {
                return Ok(None);
            }
            match UnixStream::connect(path) {
                Ok(s) => {
                    link::authenticate(&s)?;
                    Ok(Some(s))
                }
                Err(e)
                    if matches!(
                        e.kind(),
                        std::io::ErrorKind::ConnectionRefused | std::io::ErrorKind::NotFound
                    ) =>
                {
                    Ok(None)
                }
                Err(e) => Err(e.into()),
            }
        }
        Err(e) => Err(e.into()),
    }
}

pub(super) struct Recording {
    socket: UnixStream,
    ticket: Arc<OnceLock<String>>,
    pub events: mpsc::Receiver<Event>,
}

impl Drop for Recording {
    fn drop(&mut self) {
        let _ = self.socket.shutdown(Shutdown::Both);
    }
}

impl Recording {
    pub fn start(home: &Path, settings: &Settings) -> Result<Option<Self>> {
        let req = request(home, settings)?;
        let Some(socket) = connect(home, &helper_path(settings))? else {
            return Ok(None);
        };
        Self::attach(socket, req).map(Some)
    }

    pub(super) fn attach(socket: UnixStream, req: Request) -> Result<Self> {
        let ticket = Arc::new(OnceLock::new());
        let key = ticket.clone();
        let (tx, events) = mpsc::sync_channel(128);
        let read = socket.try_clone()?;
        std::thread::Builder::new()
            .name("voice-recording".into())
            .spawn(move || {
                if let Err(error) = receive(read, req, &key, &tx) {
                    let _ = tx.send(Event::Error {
                        message: error.to_string(),
                        fatal: true,
                    });
                }
            })?;
        Ok(Self {
            socket,
            ticket,
            events,
        })
    }

    pub fn stop(&self) -> Result<()> {
        let ticket = self.ticket.get().context("Voice is still loading")?.clone();
        link::send(
            &self.socket,
            &Packet {
                ticket,
                body: link::Control::Stop,
            },
        )
    }
}

fn receive(
    socket: UnixStream,
    req: Request,
    key: &OnceLock<String>,
    tx: &mpsc::SyncSender<Event>,
) -> Result<()> {
    // macOS can reject SO_RCVTIMEO after the service has sent Busy and
    // closed. Drain that buffered reply without risking a blocking read.
    if let Err(error) = socket.set_read_timeout(Some(link::HANDSHAKE)) {
        if error.kind() != std::io::ErrorKind::InvalidInput {
            return Err(error.into());
        }
        socket.set_nonblocking(true)?;
    }
    let mut reader = BufReader::new(socket);
    let hello: Hello = link::read(&mut reader)
        .context("Cannot connect to coder-voice. Install the matching helper")?;
    ensure!(
        hello.version == VERSION,
        "Update coder-voice to match Coder"
    );
    let Some(ticket) = hello.ticket else {
        let _ = tx.send(Event::Busy);
        return Ok(());
    };
    reader.get_ref().set_nonblocking(false)?;
    reader.get_ref().set_read_timeout(None)?;
    reader.get_ref().set_write_timeout(Some(link::HANDSHAKE))?;
    let _ = key.set(ticket.clone());
    link::send(
        reader.get_ref(),
        &Packet {
            ticket: ticket.clone(),
            body: req,
        },
    )?;
    loop {
        let packet: Packet<Event> = link::read(&mut reader)?;
        ensure!(packet.ticket == ticket, "Stale voice response");
        let done = matches!(
            packet.body,
            Event::Final { .. }
                | Event::Error { fatal: true, .. }
                | Event::IsolationDamaged
                | Event::ModelDamaged
                | Event::Cancelled
        );
        ensure!(
            done || matches!(
                packet.body,
                Event::Recording
                    | Event::Level { .. }
                    | Event::Rewind { .. }
                    | Event::Partial { .. }
                    | Event::Error { .. }
            ),
            "Unexpected voice response"
        );
        if tx.send(packet.body).is_err() || done {
            return Ok(());
        }
    }
}
