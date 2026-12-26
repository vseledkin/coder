//! Multiplex authenticated phone sessions without sharing workers or process directories.

// Rust guideline compliant 2026-08-12

mod coordinator;
mod directory;
mod lan;
mod ledger;
mod peer;
mod process;
mod recovery;
mod worker;

use crate::{Cli, auth::Store, history};
use anyhow::{Context, Result, ensure};
use directory::{Browser, Folder};
use ledger::Ledger;
use serde_json::{Value, json};
use std::{
    collections::HashMap,
    env, fs,
    io::{self, BufRead, Read, Write},
    net::Ipv4Addr,
    os::unix::fs::{DirBuilderExt, MetadataExt},
    path::PathBuf,
    process::ChildStdin,
    sync::mpsc::{self, SyncSender},
    thread,
};
use uuid::Uuid;

// Shared with the bounded SCTP channel and Swift parser.
const FRAME: usize = 65_536;
// Every active job is a separate process. Bound pressure on the host.
const WORKERS: usize = 4;

#[derive(clap::Args)]
pub(crate) struct Options {
    /// Optional starting location for the phone's Mac directory picker
    #[arg(long)]
    workdir: Option<PathBuf>,
    /// Permit unsandboxed tools in phone sessions as the current user
    #[arg(long)]
    allow_bash: bool,
    /// Use this Mac LAN IPv4 address instead of automatic selection
    #[arg(long, conflicts_with = "stdio")]
    bind: Option<Ipv4Addr>,
    /// Local v2 client over stdin/stdout only; never opens a network listener
    #[arg(long)]
    stdio: bool,
    /// Internal isolated turn process
    #[arg(long, hide = true, conflicts_with = "stdio")]
    worker: bool,
}

enum Event {
    Shortcut(PathBuf),
    Connected(u64, tokio::sync::mpsc::Sender<Vec<u8>>),
    Input(u64, Vec<u8>),
    Disconnected(u64),
    Update(String, Value),
    Revoke,
    Exit,
    Failed,
}

struct Active {
    folder: Folder,
    input: Option<ChildStdin>,
}

struct Host {
    ledger: Ledger,
    browser: Browser,
    launch: PathBuf,
    shortcuts: Vec<PathBuf>,
    started: bool,
    cli: Cli,
    home: Store,
    active: HashMap<String, Active>,
    sender: SyncSender<Event>,
    // Generation zero denotes only the explicitly selected local transport.
    generation: u64,
    ready: bool,
    activity: Option<lan::Console>,
    outgoing: Option<tokio::sync::mpsc::Sender<Vec<u8>>>,
}

pub(crate) fn run(
    mut cli: Cli,
    home: Store,
    client: reqwest::blocking::Client,
    options: Options,
) -> Result<()> {
    cli.allow_bash |= options.allow_bash;
    if options.worker {
        return worker::entry(cli, home, client);
    }
    drop(client);
    let launch = options
        .workdir
        .unwrap_or(env::current_dir()?)
        .canonicalize()?;
    ensure!(
        launch.is_dir() && launch.to_str().is_some(),
        "Expected a valid picker directory"
    );
    let root = Store(home.0.join("phone"));
    fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(&root.0)?;
    let meta = root.0.symlink_metadata()?;
    ensure!(
        meta.is_dir()
            && meta.uid() == nix::unistd::Uid::effective().as_raw()
            && meta.mode() & 0o077 == 0,
        "Invalid phone directory"
    );
    let lock = history::open_lock(&root, "host.lock")?;
    match lock.try_lock() {
        Ok(()) => (),
        Err(std::fs::TryLockError::WouldBlock) if !options.stdio => {
            ensure!(
                !cli.allow_bash
                    && options.bind.is_none()
                    && cli.model.is_none()
                    && cli.effort.is_none()
                    && cli.provider.is_none()
                    && cli.api_base.is_none()
                    && cli.api_key_env.is_none()
                    && cli.auth.is_none()
                    && cli.timeout_s.is_none()
                    && cli.max_cost_usd.is_none()
                    && cli.max_turns.is_none(),
                "A host is already running. Join without changing host settings."
            );
            coordinator::join(&root, &launch)?;
            eprintln!(
                "Added this folder to the running host. Reconnect the phone to refresh shortcuts."
            );
            return Ok(());
        }
        Err(e) => return Err(e).context("Cannot obtain exclusive phone host lock"),
    }
    let (sender, events) = mpsc::sync_channel(128);
    let ledger = Ledger::open(
        &root.0.join(if options.stdio {
            "local.sqlite"
        } else {
            "jobs.sqlite"
        }),
        &home,
    )?;
    let mut host = Host {
        ledger,
        browser: Browser::new(launch.clone()),
        launch,
        shortcuts: Vec::new(),
        started: false,
        cli,
        home,
        active: HashMap::new(),
        sender: sender.clone(),
        generation: 0,
        ready: false,
        activity: None,
        outgoing: None,
    };
    let _coordinator;
    if options.stdio {
        thread::spawn(move || {
            let result = read_local(&sender);
            let _ = sender.send(if result.is_ok() {
                Event::Exit
            } else {
                Event::Failed
            });
        });
    } else {
        host.activity = Some(lan::start(
            Store(root.0.clone()),
            options.bind,
            host.cli.allow_bash,
            sender.clone(),
        )?);
        _coordinator = coordinator::listen(&root, sender)?;
    }
    for event in events {
        match event {
            Event::Shortcut(path) => {
                host.log("Launch shortcut added.");
                // Keep the hello envelope small even with escaped long paths.
                host.shortcuts.retain(|p| p != &path);
                if path != host.launch {
                    host.shortcuts.insert(0, path);
                }
                while serde_json::to_vec(&host.shortcuts)?.len() > FRAME / 2 {
                    host.shortcuts.pop();
                }
            }
            Event::Connected(generation, _) if generation <= host.generation => continue,
            Event::Connected(generation, outgoing) => {
                host.generation = generation;
                host.ready = false;
                host.outgoing = Some(outgoing);
                host.browser = Browser::new(host.launch.clone());
            }
            Event::Disconnected(generation) if host.generation == generation => {
                host.connection(false);
                host.ready = false;
                host.outgoing = None;
            }
            Event::Input(generation, bytes)
                if host.generation == generation
                    && (generation == 0 || host.outgoing.is_some()) =>
            {
                let frame = serde_json::from_slice(&bytes).unwrap_or(Value::Null);
                let reply = host.request(&frame).unwrap_or_else(|_| rejected(&frame));
                host.send(reply)?;
            }
            Event::Input(..) | Event::Disconnected(..) => continue,
            Event::Update(id, event) => {
                if !host.active.contains_key(&id) {
                    continue;
                }
                let state = event["type"].as_str().unwrap_or("interrupted");
                if state != "progress" {
                    host.active.remove(&id);
                }
                let reply = if state == "interrupted" {
                    host.ledger.recover(&host.home, &id)?
                } else {
                    host.ledger.record(&id, &event)?
                };
                host.send(reply)?;
            }
            Event::Failed => anyhow::bail!("Phone transport stopped unexpectedly"),
            Event::Revoke => {
                host.ledger.revoke()?;
                for worker in host.active.values_mut() {
                    worker.input.take();
                }
                break;
            }
            Event::Exit => break,
        }
        if host.started {
            host.schedule()?;
        }
    }
    Ok(())
}

fn read_local(sender: &SyncSender<Event>) -> Result<()> {
    let mut input = io::stdin().lock();
    loop {
        let mut bytes = Vec::new();
        if input
            .by_ref()
            .take(FRAME as u64 + 1)
            .read_until(b'\n', &mut bytes)?
            == 0
        {
            break;
        }
        if bytes.last() == Some(&b'\n') {
            bytes.pop();
        }
        ensure!(bytes.len() <= FRAME, "Oversized frame");
        sender
            .send(Event::Input(0, bytes))
            .map_err(|_| anyhow::anyhow!("Host closed"))?;
    }
    Ok(())
}

fn field<'a>(value: &'a Value, key: &str) -> Result<&'a str> {
    value[key]
        .as_str()
        .filter(|s| !s.is_empty() && s.len() <= 128)
        .context("Invalid field")
}

fn envelope(request: &Value, kind: &str, body: Value) -> Value {
    let mut result =
        json!({"v":2,"type":kind,"id":field(request,"id").unwrap_or_default(),"body":body});
    for key in ["workspace", "session"] {
        if let Ok(value) = field(request, key) {
            result[key] = json!(value);
        }
    }
    result
}

fn rejected(request: &Value) -> Value {
    let (code, message) = match request["type"].as_str() {
        Some("directory.list" | "directory.resolve" | "session.create") => (
            "directory_unavailable",
            "Folder unavailable or changed. Refresh and select it again.",
        ),
        Some("directory.create") => (
            "folder_creation_failed",
            "Could not create a folder. Refresh and check the name and permissions.",
        ),
        Some("session.rename") => (
            "rename_failed",
            "Check the title and wait until the workspace is idle.",
        ),
        Some("session.attach") => (
            "session_unavailable",
            "Session unavailable in this workspace.",
        ),
        Some("turn.send") => (
            "turn_rejected",
            "Check the message, workspace and existing job before retrying.",
        ),
        _ => ("invalid_request", "Unsupported or invalid phone request."),
    };
    envelope(request, "error", json!({"code":code,"message":message}))
}

impl Host {
    // Never include paths, titles, messages, wire data or diagnostics.
    fn connection(&self, online: bool) {
        if let Some(console) = &self.activity {
            let _ = console.log.try_send(lan::Activity::Connection(online));
        }
    }

    fn log(&self, message: &'static str) {
        if let Some(console) = &self.activity {
            let _ = console.log.try_send(lan::Activity::Message(message));
        }
    }

    fn send(&mut self, value: Value) -> Result<()> {
        match value["type"].as_str() {
            Some("hello") => self.connection(true),
            Some("session.created") => self.log("Session ready."),
            Some("session.attached") => self.log("Session history requested."),
            Some("session.renamed") => self.log("Session renamed."),
            Some("cancel.requested") => self.log("Stop requested."),
            Some("turn.resolved") => self.log("Interruption acknowledged."),
            Some("accepted") => self.log("Turn accepted."),
            Some("done") => self.log("Turn completed."),
            Some("stopped") => self.log("Turn stopped."),
            Some("failed") => self.log("Turn failed."),
            Some("interrupted") => self.log("Turn interrupted."),
            Some("error") => self.log("Request rejected."),
            _ => (),
        }
        let bytes = serde_json::to_vec(&value)?;
        ensure!(bytes.len() <= FRAME, "Oversized phone response");
        if self.generation == 0 {
            let mut out = io::stdout().lock();
            out.write_all(&bytes)?;
            out.write_all(b"\n")?;
            out.flush()?;
        } else if self.ready
            && let Some(tx) = &self.outgoing
            && tx.try_send(bytes).is_err()
        {
            // Never let a suspended phone block unrelated worker completions.
            self.connection(false);
            self.outgoing = None;
            self.ready = false;
        }
        Ok(())
    }

    fn request(&mut self, r: &Value) -> Result<Value> {
        let id = field(r, "id")?;
        ensure!(
            id.len() == 36 && Uuid::parse_str(id).is_ok() && r["v"] == 2 && r["body"].is_object(),
            "Invalid envelope"
        );
        let kind = field(r, "type")?;
        let body = &r["body"];
        let offset = match body.get("offset") {
            None => 0,
            Some(n) => n.as_i64().filter(|n| *n >= 0).context("Invalid offset")?,
        };
        ensure!(self.ready || kind == "hello", "Expected hello");
        match kind {
            "hello" => {
                self.ready = true;
                self.started = true;
                Ok(envelope(
                    r,
                    "hello",
                    json!({"home":env::home_dir(),"launch":self.launch,"launches":self.shortcuts,
                    "capabilities":["directories","directory.create","sessions","text","cancel","rename","resolve"],"bash":self.cli.allow_bash}),
                ))
            }
            "directory.resolve" | "directory.list" => Ok(envelope(
                r,
                "directory",
                self.browser.browse(body, kind == "directory.list")?,
            )),
            "directory.create" => {
                ensure!(
                    r.get("workspace").is_none() && r.get("session").is_none(),
                    "Unexpected route"
                );
                let child = self.browser.create(body)?;
                self.log("Folder created.");
                Ok(envelope(r, "directory", child))
            }
            "session.create" => {
                let session = self
                    .ledger
                    .create(&self.browser, id, field(body, "handle")?)?;
                let mut reply = envelope(r, "session.created", session.summary());
                reply["workspace"] = json!(session.workspace);
                reply["session"] = json!(session.id);
                Ok(reply)
            }
            "session.list" => Ok(envelope(r, "sessions", self.ledger.page(None, offset)?)),
            _ => {
                let session = self
                    .ledger
                    .session(field(r, "workspace")?, field(r, "session")?)?;
                match kind {
                    "session.rename" => {
                        let title = field(body, "title")?;
                        ensure!(
                            title.trim() == title && !title.chars().any(char::is_control),
                            "Invalid title"
                        );
                        session.folder.verify()?;
                        ensure!(
                            !self
                                .active
                                .values()
                                .any(|worker| worker.folder == session.folder),
                            "Workspace busy"
                        );
                        let updated = self.ledger.rename(&self.home, session, title)?;
                        Ok(envelope(r, "session.renamed", updated.summary()))
                    }
                    "session.attach" => {
                        session.folder.verify()?;
                        Ok(envelope(
                            r,
                            "session.attached",
                            self.ledger.page(Some(&session), offset)?,
                        ))
                    }
                    "turn.send" => {
                        session.folder.verify()?;
                        ensure!(
                            body.as_object().is_some_and(|body| body.len() == 1),
                            "Only text is allowed"
                        );
                        let text = body["text"].as_str().context("Expected text")?;
                        Ok(self
                            .ledger
                            .submit(&session, id, text, self.cli.allow_bash)?
                            .snapshot())
                    }
                    "turn.resolve" => {
                        let target = field(body, "job")?;
                        session.folder.verify()?;
                        let reply = self.ledger.resolve(&session, target)?;
                        self.send(envelope(r, "turn.resolved", json!({"job":target})))?;
                        Ok(reply)
                    }
                    "turn.cancel" => {
                        let target = field(body, "job")?;
                        let job = self.ledger.job(target)?;
                        ensure!(job.session.id == session.id, "Wrong route");
                        let mut reply = job.snapshot();
                        if let Some(worker) = self.active.get_mut(target) {
                            if let Some(mut input) = worker.input.take() {
                                let _ = input.write_all(b"cancel\n");
                            }
                        } else if job.state == "accepted" {
                            reply = self.ledger.update(
                                target,
                                "stopped",
                                "",
                                "Stopped before dispatch",
                            )?;
                        }
                        self.send(envelope(r, "cancel.requested", json!({"job":target})))?;
                        Ok(reply)
                    }
                    "seen" => {
                        let target = field(body, "job")?;
                        self.ledger.seen(&session, target)?;
                        Ok(envelope(r, "seen", json!({"job":target})))
                    }
                    _ => anyhow::bail!("Unsupported command"),
                }
            }
        }
    }

    fn schedule(&mut self) -> Result<()> {
        if self.active.len() >= WORKERS {
            return Ok(());
        }
        for job in self.ledger.pending()? {
            if self.active.len() >= WORKERS {
                break;
            }
            let folder = &job.session.folder;
            if self
                .active
                .values()
                .any(|worker| worker.folder.conflicts(folder))
            {
                continue;
            }
            if job.bash != self.cli.allow_bash || folder.verify().is_err() {
                self.send(self.ledger.update(
                    &job.id,
                    "failed",
                    "",
                    "Directory or permissions changed",
                )?)?;
                continue;
            }
            // From this commit on, a crash is uncertain. Never reissue automatically.
            let running = self
                .ledger
                .update(&job.id, "progress", "", "Starting Coder")?;
            match process::spawn(&job, &self.cli, &self.home, self.sender.clone()) {
                Ok(input) => {
                    self.active.insert(
                        job.id,
                        Active {
                            folder: folder.clone(),
                            input: Some(input),
                        },
                    );
                    self.log("Turn started.");
                    self.send(running)?;
                }
                Err(_) => self.send(self.ledger.update(
                    &job.id,
                    "interrupted",
                    "",
                    "Could not start turn",
                )?)?,
            }
        }
        Ok(())
    }
}
