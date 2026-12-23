//! ACP v1 over newline-delimited JSON-RPC with an independent task per editor session.

// Rust guideline compliant 2026-08-12

mod content;
use crate::{
    Cli, agent,
    auth::{Store, field},
    config::Route,
    control::Control,
    history::{self, Record},
    oauth::OpenAi,
    session::{OpenMode, Session},
    transport,
};
use anyhow::Result;
pub(crate) use content::Sink;
use reqwest::blocking::Client;
use serde_json::{Value, json};
use std::{
    collections::HashMap,
    io::{self, BufRead, Read, Write},
    os::{fd::AsFd, unix::fs::DirBuilderExt},
    path::{Path, PathBuf},
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
        mpsc,
    },
    thread,
    time::{Duration, Instant},
};

const MAX_FRAME: u64 = 16 * 1024 * 1024;
const STALL: Duration = Duration::from_secs(5);

#[derive(Clone)]
struct Wire {
    out: mpsc::SyncSender<Value>,
    stopped: Arc<AtomicBool>,
}
impl Wire {
    fn send(&self, mut message: Value) {
        let start = Instant::now();
        while !self.stopped.load(Ordering::Relaxed) {
            match self.out.try_send(message) {
                Ok(()) => return,
                Err(mpsc::TrySendError::Full(v)) if start.elapsed() < STALL => {
                    message = v;
                    thread::sleep(Duration::from_millis(10));
                }
                _ => {
                    self.stopped.store(true, Ordering::Relaxed);
                    return;
                }
            }
        }
    }
    fn reply(&self, id: Value, result: Reply) {
        self.send(match result {
            Ok(value) => json!({"jsonrpc":"2.0","id":id,"result":value}),
            Err((code, message)) => {
                json!({"jsonrpc":"2.0","id":id,"error":{"code":code,"message":message}})
            }
        });
    }
}
type Reply = std::result::Result<Value, (i32, &'static str)>;
const INVALID: (i32, &str) = (-32602, "Invalid parameters or session.");
const BUSY: (i32, &str) = (
    -32000,
    "Session unavailable or busy. The prompt was not sent.",
);
const FAILED: (i32, &str) = (-32603, "Coder could not complete this turn.");
struct Job {
    id: Value,
    cancel: Arc<AtomicBool>,
    thread: thread::JoinHandle<()>,
}
struct Chat {
    program: Option<crate::program::SessionProgram>,
    clients: crate::sdk::Clients,
    broker: Option<crate::mcp::editor::Broker>,
    lease: std::fs::File,
    settings: Value,
    route: Route,
    project_instructions: bool,
    cwd: PathBuf,
    servers: Value,
    refresh: bool,
    job: Option<Job>,
}
enum Event {
    Line(Vec<u8>),
    Done(String, Reply),
    Eof,
    TooLarge,
}
struct Server {
    cli: Cli,
    store: Store,
    client: Client,
    wire: Wire,
    tx: mpsc::SyncSender<Event>,
    ready: bool,
    chats: HashMap<String, Chat>,
}

// Editors retain an opaque, complete ID. Unlike the terminal picker this
// lookup must never choose a prefix or reject an exact match as ambiguous.
fn saved_session(store: &Store, sid: &str, cwd: &Path) -> Result<Record, (i32, &'static str)> {
    if !sid
        .as_bytes()
        .first()
        .is_some_and(u8::is_ascii_alphanumeric)
        || !sid
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || b"_.-".contains(&c))
    {
        return Err(INVALID);
    }
    let dir = Store(store.sessions().map_err(|_| INVALID)?.join(sid));
    let record = Record::load(&dir).map_err(|_| INVALID)?;
    // Both launchers must agree on the worktree before we touch the
    // editor lease, replay any history, or accept another prompt.
    let matches = |path: &Path| {
        path.is_absolute() && path.canonicalize().is_ok_and(|resolved| resolved == cwd)
    };
    if record.id != sid
        || !matches(&record.cwd)
        || record
            .config
            .get("workdir")
            .is_some_and(|dir| !dir.as_str().is_some_and(|path| matches(Path::new(path))))
    {
        return Err(INVALID);
    }
    Ok(record)
}

impl Server {
    fn open(&mut self, p: &Value, load: bool) -> Reply {
        let cwd = PathBuf::from(field(p, "cwd").ok_or(INVALID)?);
        if !cwd.is_absolute() || !cwd.is_dir() {
            return Err(INVALID);
        }
        let cwd = cwd.canonicalize().map_err(|_| INVALID)?;
        let mut settings = crate::config::settings(&self.store).map_err(|_| FAILED)?;
        let servers =
            crate::mcp::editor::validate(&p["mcpServers"], &settings).map_err(|_| INVALID)?;
        if self
            .cli
            .session_program
            .as_ref()
            .is_some_and(|p| !p.accepts_editor_mcp())
            && servers.as_object().is_some_and(|m| !m.is_empty())
        {
            return Err(INVALID);
        }
        let mut record = if load {
            let sid = field(p, "sessionId").ok_or(INVALID)?;
            if self.chats.get(sid).is_some_and(|s| s.job.is_some()) {
                return Err(BUSY);
            }
            saved_session(&self.store, sid, &cwd)?
        } else {
            let mut route = Route::new(&self.cli, &settings).map_err(|_| INVALID)?;
            if self.cli.effort.is_some() {
                if !crate::catalog::efforts(&self.store, &route).contains(&route.effort.as_str()) {
                    return Err(INVALID);
                }
            } else {
                crate::catalog::fit(&self.store, &mut route);
            }
            let mut record =
                Record::new(&route, self.cli.allow_bash, cwd.clone(), "").map_err(|_| FAILED)?;
            record.cwd = cwd.clone();
            record.info["interactive"] = json!(true);
            record.config["max_turns"] = json!(self.cli.max_turns.map(|n| n.get()));
            record
        };
        crate::program::check_profile(
            &self.cli,
            &record.route,
            if load { &record.config } else { &settings },
        )
        .map_err(|_| INVALID)?;
        let sid = record.id.clone();
        if self.chats.len() >= 64 && !self.chats.contains_key(&sid) {
            return Err((-32001, "Too many open sessions."));
        }
        let directory = Store(self.store.sessions().map_err(|_| FAILED)?.join(&sid));
        // Share Freehand's ACP lease even when no MCP servers were supplied.
        // Another client must not replace the binding between prompts.
        let lease = if let Some(chat) = self.chats.get(&sid) {
            if let Some(program) = &chat.program {
                program
                    .check_editor(&sid, &cwd, &directory.0)
                    .map_err(|_| INVALID)?;
            }
            chat.lease.try_clone().map_err(|_| BUSY)?
        } else {
            if !load {
                std::fs::DirBuilder::new()
                    .recursive(true)
                    .mode(0o700)
                    .create(&directory.0)
                    .map_err(|_| FAILED)?;
            }
            let file = history::open_lock(&directory, "acp.lock").map_err(|_| FAILED)?;
            file.try_lock()
                .map_err(|_| (-32602, "Session is connected to another ACP client."))?;
            file
        };
        let mut program = self
            .cli
            .session_program
            .as_ref()
            .map(|p| p.bind_editor(&sid, &cwd, &directory.0))
            .transpose()
            .map_err(|_| INVALID)?;
        crate::mcp::editor::reserve(&directory, &mut record.info, &servers)
            .map_err(|_| (-32000, crate::mcp::editor::UNREADABLE))?;
        let mut session = Session::open(
            &self.store,
            &settings,
            record,
            if load {
                OpenMode::Resume
            } else {
                OpenMode::New
            },
            false,
        )
        .map_err(|_| BUSY)?;
        // Save the reserved MCP names with the mode that produced the
        // existing history. The next prompt reopens this session and needs
        // to see a chat-to-Bash transition to add the project context.
        session.record.save_info(&session.dir).map_err(|_| FAILED)?;
        session.set_bash(self.cli.allow_bash).map_err(|_| FAILED)?;
        if load {
            self.sink(&sid, cwd.clone())
                .replay(&session.dir, crate::images::limit(&session.record.config))
                .map_err(|_| FAILED)?;
        }
        let (broker, marker) = crate::mcp::editor::Broker::start(&session, &servers, &mut settings)
            .map_err(|_| FAILED)?;
        if let Some(program) = &mut program {
            program.pin_editor(marker).map_err(|_| FAILED)?;
            program
                .check_editor(&sid, &cwd, &directory.0)
                .map_err(|_| INVALID)?;
        }
        crate::hooks::start(&session, None);
        self.chats.insert(
            sid.clone(),
            Chat {
                program,
                clients: session.clients,
                broker,
                lease,
                settings,
                route: session.record.route,
                project_instructions: session.record.config["project_instructions"] == true,
                cwd,
                servers,
                refresh: load,
                job: None,
            },
        );
        Ok(if load {
            json!({})
        } else {
            json!({"sessionId":sid})
        })
    }
    fn sink(&self, sid: &str, cwd: PathBuf) -> Sink {
        Sink {
            wire: self.wire.clone(),
            sid: sid.into(),
            cwd,
            current: Default::default(),
        }
    }
    fn prompt(&mut self, p: &Value, id: Value) -> Reply {
        let sid = field(p, "sessionId").ok_or(INVALID)?.to_owned();
        let chat = self.chats.get(&sid).ok_or(INVALID)?;
        if chat.job.is_some() {
            return Err(BUSY);
        }
        // Reject a replaced workspace or session before recovery, hooks or sending.
        if let Some(program) = &chat.program {
            let dir = self.store.sessions().map_err(|_| INVALID)?.join(&sid);
            program
                .check_editor(&sid, &chat.cwd, &dir)
                .map_err(|_| INVALID)?;
        }
        let mut record = saved_session(&self.store, &sid, &chat.cwd)?;
        crate::program::check_profile(&self.cli, &record.route, &record.config)
            .map_err(|_| INVALID)?;
        if !chat.route.permits_refresh(&record.route) {
            return Err((
                -32000,
                "The session connection changed. Reopen the session. The prompt was not sent.",
            ));
        }
        if !chat.project_instructions {
            record.config["project_instructions"] = Value::Bool(false);
        }
        let prompt = content::parse(&p["prompt"], crate::images::limit(&record.config))
            .map_err(|_| INVALID)?;
        transport::check_credentials(&self.store, &record.route).map_err(|_| {
            let hint = match (record.route.mode.as_str(), record.route.provider.as_str()) {
                ("google", _) if cfg!(feature = "vertex") => {
                    "Authentication required. Run gcloud auth application-default login."
                }
                ("google", _) => "Enable Vertex AI with cargo build --features vertex.",
                (_, "copilot") => "Authentication required. Run coder login copilot in a terminal.",
                (_, crate::config::ANTHROPIC) => {
                    "Authentication required. Run coder login anthropic in a terminal."
                }
                _ => "Authentication required. Run coder login in a terminal.",
            };
            (-32000, hint)
        })?;
        let mut session =
            Session::open(&self.store, &chat.settings, record, OpenMode::Resume, false)
                .map_err(|_| BUSY)?;
        session.clients = chat.clients.clone();
        session.set_bash(self.cli.allow_bash).map_err(|_| FAILED)?;
        let cancel = Arc::new(AtomicBool::new(false));
        let mut control =
            Control::detached(&self.cli, self.sink(&sid, chat.cwd.clone()), cancel.clone())
                .map_err(|_| FAILED)?;
        control.session_program = chat.program.clone();
        control
            .configure(&self.cli, &session.record.config)
            .map_err(|_| FAILED)?;
        crate::program::check_session(&control, &session.record.route, &session)
            .map_err(|_| INVALID)?;
        // The session lock covers both this check and the worker's first write.
        agent::check_cost(&session, &control).map_err(|error| {
            let reason = if error.is::<agent::Limit>() {
                "Session cost limit reached."
            } else {
                "Cannot enforce a cost limit without pricing and usage."
            };
            (-32603, reason)
        })?;
        control.begin();
        let client = self.client.clone();
        let store = Store(self.store.0.clone());
        let tx = self.tx.clone();
        let limit = self
            .cli
            .max_turns
            .map(|n| n.get())
            .or_else(|| session.record.turn_limit())
            .unwrap_or(u32::MAX);
        let chat = self.chats.get_mut(&sid).ok_or(INVALID)?;
        if chat.broker.is_none()
            && session.record.agent
            && chat.servers.as_object().is_some_and(|s| !s.is_empty())
        {
            // Cancellation drops the live broker. The old marker was checked
            // before admission. Rotate only from our own fresh publication.
            let (broker, marker) =
                crate::mcp::editor::Broker::start(&session, &chat.servers, &mut chat.settings)
                    .map_err(|_| FAILED)?;
            if let Some(program) = &mut chat.program {
                program.pin_editor(marker).map_err(|_| FAILED)?;
                program
                    .check_editor(&sid, &chat.cwd, &session.dir.0)
                    .map_err(|_| INVALID)?;
                control.session_program = Some(program.clone());
            }
            chat.broker = broker;
        }
        let settings = chat.settings.clone();
        let refresh = std::mem::take(&mut chat.refresh);
        let thread = thread::spawn(move || {
            let result = Turn {
                store,
                client,
                settings,
                refresh,
                limit,
            }
            .run(&control, &mut session, prompt);
            if let Some(sink) = &control.acp {
                sink.interrupt_tool();
            }
            let reason = if control.cancelled.load(Ordering::Relaxed) {
                Ok("cancelled")
            } else {
                result.map_err(|_| FAILED)
            };
            drop(session);
            let _ = tx.send(Event::Done(sid, reason.map(|r| json!({"stopReason":r}))));
        });
        chat.job = Some(Job { id, cancel, thread });
        Ok(Value::Null)
    }
    fn dispatch(&mut self, method: &str, p: &Value, id: Value) -> Reply {
        if !p.is_object() {
            return Err(INVALID);
        }
        match method {
            "initialize" if !self.ready => {
                if p["protocolVersion"].as_u64().unwrap_or(0) == 0
                    || p.get("clientCapabilities").is_some_and(|v| !v.is_object())
                {
                    return Err(INVALID);
                }
                self.ready = true;
                Ok(
                    json!({"protocolVersion":1,"agentInfo":{"name":"coder","version":env!("CARGO_PKG_VERSION")},"agentCapabilities":{"loadSession":true,"promptCapabilities":{"image":true,"embeddedContext":true},"mcpCapabilities":{"http":true,"sse":false}},"authMethods":[]}),
                )
            }
            _ if !self.ready || method == "initialize" => {
                Err((-32600, "Initialize the connection exactly once."))
            }
            "session/new" | "session/load" => self.open(p, method == "session/load"),
            "session/prompt" => self.prompt(p, id),
            "session/cancel" => {
                let chat = self
                    .chats
                    .get(field(p, "sessionId").ok_or(INVALID)?)
                    .ok_or(INVALID)?;
                if let Some(job) = &chat.job {
                    job.cancel.store(true, Ordering::Relaxed)
                }
                Ok(json!({}))
            }
            _ => Err((-32601, "Method not found")),
        }
    }
    fn receive(&mut self, raw: &[u8]) {
        let Ok(msg) = serde_json::from_slice::<Value>(raw) else {
            return self.wire.reply(Value::Null, Err((-32700, "Parse error")));
        };
        let id = msg["id"].clone();
        let notification = msg.get("id").is_none();
        let method = field(&msg, "method").unwrap_or_default();
        if msg["jsonrpc"] != "2.0"
            || method.is_empty()
            || !(id.is_string() || id.is_i64() || id.is_u64() || id.is_null())
            || (!notification
                && self
                    .chats
                    .values()
                    .any(|c| c.job.as_ref().is_some_and(|j| j.id == id)))
        {
            return self.wire.reply(
                Value::Null,
                Err((-32600, "Invalid request or duplicate ID")),
            );
        }
        if notification && method != "session/cancel" {
            return;
        }
        let reply = self.dispatch(method, msg.get("params").unwrap_or(&json!({})), id.clone());
        if !notification && (method != "session/prompt" || reply.is_err()) {
            self.wire.reply(id, reply)
        }
    }
}

struct Turn {
    store: Store,
    client: Client,
    settings: Value,
    refresh: bool,
    limit: u32,
}
impl Turn {
    fn run(
        self,
        control: &Control,
        session: &mut Session,
        prompt: content::Prompt,
    ) -> Result<&'static str> {
        let Self {
            store,
            client,
            settings,
            refresh,
            limit,
        } = self;
        let route = session.record.route.clone();
        let started = Instant::now();
        if refresh && session.record.agent && !session.items.is_empty() {
            let note = crate::mcp::context(&settings)?;
            session.mcp_refresh = Some(if note.is_empty() {
                "No MCP servers.".into()
            } else {
                note
            });
        }
        control.check()?;
        session.submit(&store, &settings, &route, &prompt.text, &prompt.images)?;
        let answer = crate::program::run_turn(
            &store,
            &settings,
            &route,
            &OpenAi::new(&client),
            session,
            limit,
            control,
        );
        let (status, summary) = match &answer {
            _ if control.cancelled.load(Ordering::Relaxed) => ("interrupted", String::new()),
            Ok(text) => ("done", text.clone()),
            Err(error) => {
                let status = agent::stop_status(error);
                // Only local explanations are safe to send to the editor.
                let summary = match error.downcast_ref::<agent::Limit>() {
                    Some(agent::Limit::Turns(n)) => format!("max_turns={n} reached"),
                    Some(agent::Limit::Cost(cap)) => format!("max_cost_usd={cap} reached"),
                    None if status != "error" => error.to_string(),
                    None => String::new(),
                };
                if let Some(sink) = &control.acp {
                    sink.text("agent_message_chunk", &summary);
                }
                (status, summary)
            }
        };
        if answer.is_err() || status == "interrupted" {
            session.stopped(&route, control, status)?;
        }
        crate::hooks::finish(session, status, started, None);
        session.result(status, &summary, true)?;
        session.log(json!({"type":"result","status":status,"summary":summary}))?;
        match status {
            "stopped_max_turns" => Ok("max_turn_requests"),
            "context_full" => Ok("max_tokens"),
            "stopped_refusal" => Ok("refusal"),
            "interrupted" => Ok("cancelled"),
            _ => answer.map(|_| "end_turn"),
        }
    }
}

fn reader(tx: mpsc::SyncSender<Event>) {
    let mut input = io::stdin().lock();
    loop {
        let mut buf = vec![];
        match input
            .by_ref()
            .take(MAX_FRAME + 1)
            .read_until(b'\n', &mut buf)
        {
            Ok(0) | Err(_) => break,
            Ok(_) if buf.strip_suffix(b"\n").unwrap_or(&buf).len() > MAX_FRAME as usize => {
                let _ = tx.send(Event::TooLarge);
                return;
            }
            Ok(_) => {
                if tx.send(Event::Line(buf)).is_err() {
                    return;
                }
            }
        }
    }
    let _ = tx.send(Event::Eof);
}

pub fn serve(mut cli: Cli, store: Store, client: Client) -> Result<()> {
    // stdout belongs exclusively to JSON-RPC, even with a leading --json.
    cli.json = false;
    let (tx, rx) = mpsc::sync_channel(16);
    let (out, writer) = mpsc::sync_channel::<Value>(32);
    let stopped = Arc::new(AtomicBool::new(false));
    for sig in [signal_hook::consts::SIGTERM, signal_hook::consts::SIGINT] {
        signal_hook::flag::register(sig, stopped.clone())?;
    }
    let mut stdout = std::fs::File::from(io::stdout().as_fd().try_clone_to_owned()?);
    let (done, flushed) = mpsc::channel();
    let failed = stopped.clone();
    let writing = Arc::new(std::sync::Mutex::new(None));
    let stamp = writing.clone();
    thread::spawn(move || {
        for value in writer {
            *stamp.lock().expect("writer clock poisoned") = Some(Instant::now());
            if writeln!(stdout, "{value}").is_err() {
                failed.store(true, Ordering::Relaxed);
                break;
            }
            *stamp.lock().expect("writer clock poisoned") = None;
        }
        let _ = done.send(());
    });
    let mut server = Server {
        cli,
        store,
        client,
        tx: tx.clone(),
        wire: Wire {
            out,
            stopped: stopped.clone(),
        },
        chats: HashMap::new(),
        ready: false,
    };
    thread::spawn(move || reader(tx));
    while !stopped.load(Ordering::Relaxed) {
        if writing
            .lock()
            .expect("writer clock poisoned")
            .is_some_and(|t| t.elapsed() > STALL)
        {
            stopped.store(true, Ordering::Relaxed);
            break;
        }
        match rx.recv_timeout(Duration::from_millis(50)) {
            Ok(Event::Line(line)) => server.receive(&line),
            Ok(Event::TooLarge) => {
                server
                    .wire
                    .reply(Value::Null, Err((-32600, "Frame exceeds 16 MiB")));
                break;
            }
            Ok(Event::Eof) => break,
            Ok(Event::Done(sid, reply)) => {
                if let Some(chat) = server.chats.get_mut(&sid)
                    && let Some(job) = chat.job.take()
                {
                    let _ = job.thread.join();
                    if job.cancel.load(Ordering::Relaxed) {
                        chat.broker = None;
                    }
                    server.wire.reply(job.id, reply)
                }
            }
            Err(mpsc::RecvTimeoutError::Timeout) => (),
            Err(_) => break,
        }
    }
    drop(rx);
    for chat in server.chats.values() {
        if let Some(job) = &chat.job {
            job.cancel.store(true, Ordering::Relaxed)
        }
    }
    for chat in server.chats.values_mut() {
        if let Some(job) = chat.job.take() {
            let _ = job.thread.join();
        }
    }
    drop(server);
    if !stopped.load(Ordering::Relaxed) {
        let _ = flushed.recv_timeout(STALL);
    }
    Ok(())
}
