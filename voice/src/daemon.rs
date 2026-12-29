//! One model pair per trusted home, one fresh audio pipeline per recording.

// Rust guideline compliant 2026-08-12

use crate::{
    Control, Event, Ingest, Options, Out, audio, engine, ingest, isolation,
    link::{self, Packet, Request},
    read_commands, serve_model,
    service::{self, Session},
    work,
};
use anyhow::{Context, Result, ensure};
use std::{
    fs::{self, File},
    io::Read,
    net::Shutdown,
    os::{
        fd::AsFd,
        unix::{fs::MetadataExt, net::UnixStream},
    },
    path::{Path, PathBuf},
    sync::mpsc,
};

// SharedVoice.idleLimit in monotonic milliseconds.
const IDLE_MS: u64 = 300_000;

pub fn run(home: &Path) -> Result<()> {
    let lock = File::from(std::io::stdin().as_fd().try_clone_to_owned()?);
    let owner = lock.metadata()?;
    let actual = home.join("voice.lock").symlink_metadata()?;
    ensure!(
        owner.is_file() && (owner.dev(), owner.ino()) == (actual.dev(), actual.ino()),
        "Expected the Coder voice lock"
    );
    lock.try_lock().context("Voice service already running")?;
    // A panic in either model owner must not leave the other holding capture.
    let report = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        report(info);
        std::process::exit(1);
    }));
    // stdout is the private bootstrap socket. Close both copies with shutdown.
    let first = UnixStream::from(std::io::stdout().as_fd().try_clone_to_owned()?);
    let mut loaded = None;
    service::run(home, first, IDLE_MS, |session, req| {
        let socket = session.reader.get_ref().try_clone()?;
        let ticket = session.ticket.clone();
        let outcome = record(&mut loaded, session, req);
        let event = match &outcome {
            Ok(event) => event.clone(),
            Err(e) => Some(Event::Error {
                message: format!("{e:#}"),
                fatal: true,
            }),
        };
        if let Some(body) = event {
            let _ = link::send(&socket, &Packet { ticket, body });
        }
        let _ = socket.shutdown(Shutdown::Both);
        outcome.map(|_| ())
    })
}

#[derive(PartialEq)]
struct Asset {
    path: PathBuf,
    device: u64,
    inode: u64,
    bytes: u64,
    modified: std::time::SystemTime,
    changed: (i64, i64),
}

fn asset(path: &Path) -> Result<Asset> {
    let m = fs::metadata(path)?;
    ensure!(m.is_file(), "Expected a regular voice model");
    Ok(Asset {
        path: path.canonicalize()?,
        device: m.dev(),
        inode: m.ino(),
        bytes: m.len(),
        modified: m.modified()?,
        changed: (m.ctime(), m.ctime_nsec()),
    })
}

struct Models {
    key: (Asset, Asset, Option<String>),
    whisper: engine::Whisper,
    frontend: isolation::Frontend,
}

fn record(
    loaded: &mut Option<Models>,
    mut session: Session,
    req: Request,
) -> Result<Option<Event>> {
    let mut options = Options {
        model: Some(req.model.to_str().context("Invalid model path")?.into()),
        sha1: req.sha1.clone(),
        language: (req.language != "auto").then_some(req.language),
        threads: std::thread::available_parallelism().map_or(4, |n| n.get().min(8)),
        ..Options::default()
    };
    options.settings.partial_every_ms = req.partial_ms;
    options.settings.pause_ms = req.pause_ms;
    options.settings.silence_stop_ms = req.silence_stop_ms;
    read_commands(
        &mut serde_json::to_vec(&req.bindings)?.as_slice(),
        &mut options.settings,
    )?;
    let identity =
        || -> Result<_> { Ok((asset(&req.model)?, asset(&req.isolate)?, req.sha1.clone())) };
    let key = identity()?;
    if loaded.as_ref().is_none_or(|m| m.key != key) {
        *loaded = None;
        let Some(whisper) = serve_model(&options)? else {
            return Ok(Some(Event::ModelDamaged));
        };
        let Some(frontend) = isolation::Frontend::open(&req.isolate, false)? else {
            return Ok(Some(Event::IsolationDamaged));
        };
        ensure!(identity()? == key, "Voice model changed during load");
        *loaded = Some(Models {
            key,
            whisper,
            frontend,
        });
    } else if let Some(m) = loaded {
        m.whisper.set_language(options.language);
    }
    // Cancellation closes the peer, even while native weights are loading.
    let socket = session.reader.get_ref().try_clone()?;
    socket.set_nonblocking(true)?;
    let pending = session.reader.read(&mut [0]);
    socket.set_nonblocking(false)?;
    if !matches!(pending, Err(ref error) if error.kind() == std::io::ErrorKind::WouldBlock) {
        return Ok(None);
    }
    let models = loaded.as_mut().context("Voice model unavailable")?;
    let result = capture(models, session, socket, req.input_wav, options.settings)?;
    models.whisper.reset()?;
    Ok(result)
}

fn capture(
    models: &mut Models,
    mut session: Session,
    socket: UnixStream,
    wav: Option<PathBuf>,
    settings: crate::Settings,
) -> Result<Option<Event>> {
    let (tx, rx) = mpsc::channel();
    let (audio_tx, audio_rx) = mpsc::channel();
    let (work_tx, work_rx) = mpsc::channel();
    let ticket = session.ticket.clone();
    let send = |body| {
        link::send(
            &socket,
            &Packet {
                ticket: ticket.clone(),
                body,
            },
        )
    };
    let out = Out::Shared(tx.clone());
    let levels = out.clone();
    let finished = tx.clone();
    let Models {
        whisper, frontend, ..
    } = models;
    std::thread::scope(|scope| {
        let ingest_thread = scope.spawn(move || {
            let result = ingest(audio_rx, work_tx, &levels, frontend);
            if result.is_err() {
                let _ = finished.send(Control::Closed);
            }
            result
        });
        let done = tx.clone();
        let decoder = scope.spawn(move || work(work_rx, whisper, settings, out, done));
        let command = scope.spawn(move || {
            let mut stopped = false;
            while let Ok(packet) = link::read::<Packet<link::Control>>(&mut session.reader) {
                if !stopped && packet.ticket == session.ticket {
                    if tx.send(Control::Command(crate::Command::Stop)).is_err() {
                        return;
                    }
                    stopped = true;
                }
            }
            let _ = tx.send(Control::Closed);
        });
        let _ = audio_tx.send(Ingest::Start(String::new()));
        let opened = match wav {
            Some(path) => audio::file(path.to_str().unwrap_or_default(), audio_tx.clone()),
            None => audio::microphone(audio_tx.clone()),
        };
        let mut input = None;
        let mut result = None;
        match opened {
            Err(e) => {
                result = Some(Event::Error {
                    message: format!("{e:#}"),
                    fatal: true,
                })
            }
            Ok(stream) => {
                input = Some(stream);
                if send(Event::Recording).is_ok() {
                    for message in rx {
                        match message {
                            Control::Command(crate::Command::Stop) if input.is_some() => {
                                drop(input.take());
                                let _ = audio_tx.send(Ingest::Stop);
                            }
                            Control::Output(event @ Event::Final { .. }) => {
                                result = Some(event);
                                break;
                            }
                            Control::Output(event) => {
                                if send(event).is_err() {
                                    break;
                                }
                            }
                            Control::Closed => break,
                            _ => {}
                        }
                    }
                }
            }
        }
        // Lifetime barrier for all result paths, including spoken commands.
        // A wedged native call cannot safely be reused. The timeout only
        // applies after capture is finished or the client has disconnected.
        let (reset, wait) = mpsc::channel::<()>();
        scope.spawn(move || {
            if let Err(mpsc::RecvTimeoutError::Timeout) =
                wait.recv_timeout(std::time::Duration::from_secs(30))
            {
                std::process::exit(1);
            }
        });
        drop(input);
        let _ = socket.shutdown(Shutdown::Read);
        let _ = audio_tx.send(Ingest::Cancel);
        drop(audio_tx);
        command
            .join()
            .map_err(|_| anyhow::anyhow!("Voice control thread failed"))?;
        ingest_thread
            .join()
            .map_err(|_| anyhow::anyhow!("Voice input thread failed"))??;
        decoder
            .join()
            .map_err(|_| anyhow::anyhow!("Dictation thread failed"))?;
        drop(reset);
        Ok(result)
    })
}
