//! Render the interactive conversation while the agent continues working.

// Rust guideline compliant 2026-08-12

mod draft;
mod input;
mod markdown;
mod picker;
mod ruler;
#[cfg(test)]
mod tests;
mod theme;
mod transcript;
mod view;

use crate::{config::Route, session::Session};
use crossterm::{
    cursor::{Hide, Show},
    event::{
        self, DisableBracketedPaste, DisableMouseCapture, EnableBracketedPaste, EnableMouseCapture,
        Event, KeyEventKind, MouseButton, MouseEventKind,
    },
    execute,
    style::ResetColor,
    terminal::{self, EnterAlternateScreen, LeaveAlternateScreen},
};
use ratatui::{Terminal, backend::CrosstermBackend};
use serde_json::Value;
use std::{
    cell::RefCell,
    env, fs,
    io::{self, BufRead, BufReader, Write},
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
        mpsc,
    },
    thread,
    time::{Duration, Instant},
};
use theme::Theme;
use transcript::{Entry, Log};

macro_rules! ui_println {($($a:tt)*)=>{{ $crate::terminal::output(format_args!($($a)*),false,true) }}}
macro_rules! ui_eprintln {($($a:tt)*)=>{{ $crate::terminal::output(format_args!($($a)*),true,true) }}}
macro_rules! ui_print {($($a:tt)*)=>{{ $crate::terminal::output(format_args!($($a)*),false,false) }}}
macro_rules! ui_eprint {($($a:tt)*)=>{{ $crate::terminal::output(format_args!($($a)*),true,false) }}}

#[derive(Default)]
struct Status {
    efforts: Option<Vec<&'static str>>,
    source: Option<Box<(std::path::PathBuf, Route)>>,
    model: String,
    provider: String,
    auth: String,
    cwd: String,
    budget: Option<crate::compaction::Budget>,
    cost: Option<String>,
}
enum Update {
    Output(String, bool),
    Status(Status),
    Session(Vec<Entry>, Vec<String>, Vec<String>),
    Editor(std::path::PathBuf),
    Picker(picker::Sessions),
    Active(bool),
    Question(String, mpsc::Sender<char>),
    Input(String),
    Correct(String),
    Suggestion(Option<String>),
    Delta(String),
    End,
    Tool(String),
    ToolEnd(String),
    Receipt(String),
    Preferences {
        theme: String,
        thinking: String,
        vim: bool,
        mouse: bool,
    },
    Login(String, std::path::PathBuf, mpsc::Sender<io::Result<()>>),
    Thought(String),
    Delivered(String),
    Compacting(bool),
    Edit(u64, u64),
    Quit,
}
thread_local! {
    static UPDATES:RefCell<Option<mpsc::Sender<Update>>>=const { RefCell::new(None) };
}
fn send(update: Update) {
    UPDATES.with_borrow(|tx| {
        if let Some(tx) = tx {
            let _ = tx.send(update);
        }
    });
}
pub fn enabled() -> bool {
    UPDATES.with_borrow(Option::is_some)
}
pub fn output(args: std::fmt::Arguments<'_>, err: bool, newline: bool) {
    if enabled() {
        let mut s = args.to_string();
        if newline {
            s.push('\n');
        }
        send(Update::Output(s, err));
    } else {
        let tail = if newline { "\n" } else { "" };
        if err {
            eprint!("{args}{tail}")
        } else {
            print!("{args}{tail}")
        }
    }
}
pub fn confirm(question: &str) -> char {
    let (tx, rx) = mpsc::channel();
    send(Update::Question(question.to_owned(), tx));
    rx.recv().unwrap_or('n')
}
pub fn active(busy: bool) {
    send(Update::Active(busy));
}
pub fn editor(path: std::path::PathBuf) {
    send(Update::Editor(path));
}
pub fn picker(store: &crate::auth::Store, current: &str) -> anyhow::Result<()> {
    send(Update::Picker(picker::Sessions::new(store, current)?));
    Ok(())
}
pub(crate) fn suggestion(text: Option<String>) {
    send(Update::Suggestion(text));
}
pub(crate) fn correct(text: &str) {
    send(Update::Correct(clean(text)));
}
pub fn input(text: String) {
    send(Update::Input(text));
}

pub fn delta(text: &str) {
    send(Update::Delta(clean(text)));
}
pub fn end() {
    send(Update::End);
}
pub fn tool(cmd: &str) {
    if enabled() {
        send(Update::Tool(clean(cmd)));
    }
}
pub fn tool_end(out: &str) {
    if enabled() {
        send(Update::ToolEnd(clean(out)));
    }
}
pub fn receipt(status: &str) {
    if enabled() {
        send(Update::Receipt(status.into()));
    }
}
pub fn help() {
    for &(name, desc) in input::COMMANDS {
        ui_println!("  /{name:<10} {desc}");
    }
    ui_println!("  ?           keyboard shortcuts");
}
pub fn preferences(settings: &Value) {
    if enabled() {
        send(Update::Preferences {
            theme: settings["theme"].as_str().unwrap_or("auto").into(),
            thinking: settings["show_thinking"]
                .as_str()
                .unwrap_or("titles")
                .into(),
            vim: settings["editor_mode"] == "vim",
            mouse: settings["mouse"] != false,
        });
    }
}
pub fn login(service: &str, store: &crate::auth::Store) -> anyhow::Result<()> {
    let (tx, rx) = mpsc::channel();
    send(Update::Login(service.into(), store.0.clone(), tx));
    Ok(rx.recv()??)
}
pub fn thought(s: &str) {
    if enabled() {
        send(Update::Thought(clean(s)));
    }
}
pub fn delivered(s: &str) {
    if enabled() {
        send(Update::Delivered(clean(s)));
    }
}
pub fn compacting(active: bool) {
    send(Update::Compacting(active));
}
pub fn context_edit(before: u64, after: u64) {
    if enabled() {
        send(Update::Edit(before, after));
    }
}
pub fn status(s: &Session, r: &Route, store: &crate::auth::Store) {
    if !enabled() {
        return;
    }
    let meta = s.meter.meta();
    let cwd = env::home_dir()
        .and_then(|h| s.record.cwd.strip_prefix(h).ok())
        .map_or_else(
            || s.record.cwd.clone(),
            |tail| {
                if tail.as_os_str().is_empty() {
                    "~".into()
                } else {
                    std::path::Path::new("~").join(tail)
                }
            },
        );
    let auth = crate::transport::credential_label(store, r);
    let prefix = if auth.starts_with("ChatGPT") {
        "≈"
    } else {
        ""
    };
    send(Update::Status(Status {
        efforts: Some(crate::catalog::efforts(store, r)),
        source: Some(Box::new((store.0.clone(), r.clone()))),
        model: clean(&format!("{} · {}", r.model, r.effort)),
        provider: if r.provider == crate::config::RESPONSES {
            String::new()
        } else {
            clean(&r.provider)
        },
        auth: clean(&auth),
        cwd: clean(&cwd.to_string_lossy()),
        budget: crate::compaction::budget(s, r),
        cost: meta["cost_usd"]
            .as_f64()
            .filter(|&v| v >= 0.01)
            .map(|n| format!("{prefix}${n:.2}")),
    }));
}

pub fn replay(s: &Session, commands: Vec<String>) {
    if !enabled() {
        return;
    }
    let mut log = vec![];
    let mut history = vec![];
    let mut began = 0.;
    if let Ok(file) = fs::File::open(s.dir.0.join("log/journal.jsonl")) {
        for line in BufReader::new(file).lines().map_while(Result::ok) {
            let Ok(v) = serde_json::from_str::<Value>(&line) else {
                continue;
            };
            let text = clean(v["text"].as_str().unwrap_or_default());
            let ts = v["ts"].as_f64().unwrap_or_default();
            match v["kind"].as_str().or_else(|| v["type"].as_str()) {
                Some("user") if v["context_only"] != true => {
                    began = ts;
                    history.push(text.clone());
                    log.push(Entry::User(text));
                }
                Some("assistant") => log.push(Entry::Reply(text)),
                Some("tool_call" | "tool_start") => {
                    let args =
                        serde_json::from_str::<Value>(v["args"].as_str().unwrap_or_default())
                            .unwrap_or_else(|_| v["args"].clone());
                    if let Some(cmd) = args["command"].as_str() {
                        log.push(Entry::Tool(clean(cmd), String::new()));
                    }
                }
                Some("tool_result" | "tool_end") => {
                    if let Some(Entry::Tool(_, out)) = log.last_mut() {
                        if let Some(result) = v["result"].as_str() {
                            *out = clean(result);
                        } else if let Some(file) = v["output"].as_str()
                            && let Ok(path) = std::path::Path::new(file).canonicalize()
                            && path.starts_with(s.dir.0.join("log/outputs"))
                            && path.metadata().is_ok_and(|m| m.len() < 1_000_000)
                        {
                            *out = clean(&fs::read_to_string(path).unwrap_or_default());
                        }
                    }
                }
                Some("finish" | "turn_end") => {
                    let state = v["status"].as_str().unwrap_or("done");
                    log.push(Entry::receipt(state, (ts - began).max(0.) as u64));
                }
                Some("rewind") => {
                    let n = v["users"].as_u64().unwrap_or_default() as usize;
                    if let Some((pos, _)) = log
                        .iter()
                        .enumerate()
                        .filter(|(_, e)| matches!(e, Entry::User(_)))
                        .nth(n)
                    {
                        log.truncate(pos);
                    }
                    history.truncate(n);
                }
                _ => {}
            }
        }
    }
    if let Some(home) = s.dir.0.parent().and_then(std::path::Path::parent) {
        let store = crate::auth::Store(home.into());
        let mut saved = crate::history::inputs(&store, &s.record);
        saved.append(&mut history);
        history = saved;
    }
    send(Update::Session(log, history, commands));
}

#[derive(Default, Clone)]
pub(crate) struct Queue(Arc<std::sync::Mutex<std::collections::VecDeque<String>>>);
impl Queue {
    pub fn lines(&self) -> std::sync::MutexGuard<'_, std::collections::VecDeque<String>> {
        self.0.lock().expect("terminal queue poisoned")
    }
}
pub struct Guard(Option<thread::JoinHandle<()>>, pub(crate) Queue);
impl Guard {
    pub fn start(tx: mpsc::Sender<String>, cancel: Arc<AtomicBool>) -> io::Result<Self> {
        terminal::enable_raw_mode()?;
        let scope = Restore;
        execute!(
            io::stdout(),
            EnterAlternateScreen,
            EnableBracketedPaste,
            Hide
        )?;
        let (updates, rx) = mpsc::channel();
        UPDATES.with_borrow_mut(|out| *out = Some(updates));
        let queue = Queue::default();
        let mut screen = Screen {
            queued: queue.clone(),
            ..Default::default()
        };
        let worker = thread::spawn(move || {
            let result = screen.run(rx, tx, cancel.clone());
            drop(scope);
            if let Err(e) = result {
                cancel.store(true, Ordering::Relaxed);
                eprintln!("Terminal error: {e}. Try --plain.");
            } else {
                let width = terminal::size().map_or(80, |(w, _)| usize::from(w).max(8));
                screen.log.close();
                let rows = screen.log.rows(width, screen.expanded, screen.theme);
                let mut stdout = io::stdout().lock();
                for row in &rows[rows.len().saturating_sub(5000)..] {
                    if writeln!(stdout, "{}", clean(&row.to_string()).trim_end()).is_err() {
                        break;
                    }
                }
            }
        });
        Ok(Self(Some(worker), queue))
    }
}
impl Drop for Guard {
    fn drop(&mut self) {
        send(Update::Quit);
        UPDATES.with_borrow_mut(|out| *out = None);
        if let Some(worker) = self.0.take() {
            let _ = worker.join();
        }
    }
}
struct Restore;
impl Drop for Restore {
    fn drop(&mut self) {
        let _ = execute!(
            io::stdout(),
            ResetColor,
            Show,
            DisableMouseCapture,
            DisableBracketedPaste,
            LeaveAlternateScreen
        );
        let _ = terminal::disable_raw_mode();
    }
}
#[derive(Default)]
struct Screen {
    log: Log,
    history: Vec<String>,
    images: Vec<tempfile::NamedTempFile>,
    draft: String,
    suggestion: Option<String>,
    index: Option<usize>,
    input: String,
    cursor: usize,
    scroll: usize,
    selected: usize,
    files: Option<Vec<String>>,
    commands: Vec<String>,
    sessions: Vec<(String, String)>,
    session_picker: picker::Sessions,
    killed: String,
    deleting: bool,
    status: Status,
    theme: Theme,
    busy: Option<Instant>,
    queued: Queue,
    question: Option<mpsc::Sender<char>>,
    pastes: Vec<String>,
    files_loaded: Option<Instant>,
    models: picker::Models,
    expanded: bool,
    history_search: bool,
    search: bool,
    match_at: usize,
    help: bool,
    help_page: usize,
    menu_closed: bool,
    last_escape: Option<Instant>,
    clear: bool,
    mouse: bool,
    drag: Option<((u16, u16), (u16, u16))>,
    selection: String,
    thinking: String,
    vim: bool,
    normal: bool,
    thought: String,
    streamed: usize,
    compacting: bool,
    edit: Option<(Instant, u64, u64)>,
    height: usize,
}

pub(crate) fn clean(s: &str) -> String {
    s.chars()
        .map(|c| if c.is_control() && c != '\n' { ' ' } else { c })
        .collect()
}
impl Screen {
    fn update(&mut self, u: Update) -> bool {
        match u {
            Update::Output(s, dim) => {
                if dim && s.starts_with("[harness] turn ") {
                    return true;
                }
                let text = clean(&s);
                if let Some((_, out, _)) = &mut self.log.running {
                    out.push_str(&text);
                } else if !text.trim().is_empty() {
                    self.log.push(Entry::Note(text.trim_end().to_owned(), dim));
                }
            }
            Update::Tool(cmd) => {
                self.log.running = Some((cmd, String::new(), Instant::now()));
            }
            Update::ToolEnd(out) => {
                if let Some((cmd, _, _)) = self.log.running.take() {
                    self.log.push(Entry::Tool(cmd, out));
                }
            }
            Update::Delta(s) => {
                self.streamed += s.chars().count();
                self.log.partial.push_str(&s);
            }
            Update::Thought(s) => self.thought.push_str(&s),
            Update::End => {
                if self.thinking == "full" && !self.thought.is_empty() {
                    self.log.push(Entry::Note(self.thought.clone(), true));
                }
                self.thought.clear();
                self.log.close();
            }
            Update::Receipt(status) => {
                if matches!(status.as_str(), "error" | "interrupted") {
                    self.restore_queue();
                }
                self.log.close();
                self.log.push(Entry::receipt(
                    &status,
                    self.busy.map_or(0, |start| start.elapsed().as_secs()),
                ));
            }
            Update::Compacting(active) => self.compacting = active,
            Update::Edit(before, after) => {
                self.edit = Some((Instant::now(), before, after));
                if let Some(budget) = &mut self.status.budget {
                    budget.used = after;
                }
            }
            Update::Login(service, home, tx) => {
                let result = env::current_exe().and_then(|exe| {
                    self.run_external(
                        std::process::Command::new(exe)
                            .args(["login", &service])
                            .env("CODER_HOME", home),
                    )
                });
                let _ = tx.send(result);
            }
            Update::Preferences {
                theme,
                thinking,
                vim,
                mouse,
            } => {
                self.thinking = thinking;
                self.vim = vim;
                self.normal &= vim;
                self.mouse = mouse;
                self.theme = Theme::new(&theme);
                self.log.invalidate();
            }
            Update::Session(log, h, c) => {
                self.log = Log::from(log);
                self.history = h;
                self.commands = c
                    .into_iter()
                    .filter(|s| !s.chars().any(char::is_control))
                    .collect();
                self.scroll = 0;
                self.files = None;
                self.files_loaded = None;
                self.index = None;
                self.edit = None;
            }
            Update::Status(s) => self.status = s,
            Update::Picker(entries) => {
                self.session_picker = entries;
                self.refresh_sessions();
                self.menu_closed = false;
                self.set_input("/resume ".into());
            }
            Update::Editor(path) => {
                if let Err(e) = self.external_editor(&path) {
                    self.log.push(Entry::Note(e.to_string(), true));
                }
            }
            Update::Suggestion(text) => self.suggestion = text,
            Update::Correct(text) => {
                if self.input.is_empty() {
                    self.set_input(text);
                    self.menu_closed = true;
                }
            }
            Update::Input(text) => self.set_input(clean(&text)),
            Update::Question(text, answer) => {
                self.question = Some(answer);
                self.log.push(Entry::Note(text, false));
                self.scroll = 0;
            }
            Update::Active(busy) => {
                self.busy = busy.then(Instant::now);
                self.streamed = 0;
                self.thought.clear();
            }
            Update::Delivered(text) => self.log.push(Entry::User(text)),
            Update::Quit => return false,
        }
        true
    }
    fn run(
        &mut self,
        rx: mpsc::Receiver<Update>,
        tx: mpsc::Sender<String>,
        cancel: Arc<AtomicBool>,
    ) -> io::Result<()> {
        let mut term = Terminal::new(CrosstermBackend::new(io::stdout()))?;
        execute!(io::stdout(), terminal::Clear(terminal::ClearType::All))?;
        let mut dirty = true;
        let mut captured = false;
        let mut pending = std::collections::VecDeque::new();
        let mut drawn = Instant::now();
        loop {
            for update in rx.try_iter() {
                if matches!(update, Update::Active(false)) {
                    for line in self.queued.lines().drain(..) {
                        self.log.push(Entry::User(line.clone()));
                        let _ = tx.send(line);
                    }
                }
                if !self.update(update) {
                    return Ok(());
                }
                dirty = true;
            }
            if self.clear {
                // A fresh framebuffer avoids a cursor-position query on PTYs that never answer one.
                execute!(io::stdout(), terminal::Clear(terminal::ClearType::All))?;
                term = Terminal::new(CrosstermBackend::new(io::stdout()))?;
                self.clear = false;
                captured = false;
            }
            if captured != self.mouse {
                if self.mouse {
                    execute!(io::stdout(), EnableMouseCapture)?;
                } else {
                    execute!(io::stdout(), DisableMouseCapture)?;
                }
                captured = self.mouse;
            }
            if self
                .edit
                .is_some_and(|(t, _, _)| t.elapsed() > Duration::from_secs(3))
            {
                self.edit = None;
                dirty = true;
            }
            if self.models.poll() {
                dirty = true;
            }
            if dirty
                || (self.busy.is_some() || self.edit.is_some())
                    && drawn.elapsed() >= Duration::from_millis(50)
            {
                term.draw(|f| self.render(f))?;
                dirty = false;
                drawn = Instant::now();
            }
            if pending.is_empty() && !event::poll(Duration::from_millis(20))? {
                continue;
            }
            dirty = true;
            let Some(event) = self.read_event(&mut pending)? else {
                continue;
            };
            match event {
                Event::Key(k) if k.kind != KeyEventKind::Release => {
                    if !self.key(k, &tx, &cancel) {
                        return Ok(());
                    }
                }
                Event::Paste(s) => self.paste(&s),
                Event::Resize(..) => {
                    self.clear = true;
                    self.drag = None;
                }
                Event::Mouse(m) => match m.kind {
                    MouseEventKind::Down(MouseButton::Left) => {
                        let at = (m.row, m.column);
                        self.drag = Some((at, at));
                        self.selection.clear();
                    }
                    MouseEventKind::Drag(MouseButton::Left) => {
                        if let Some((_, end)) = &mut self.drag {
                            *end = (m.row, m.column);
                        }
                    }
                    MouseEventKind::Up(MouseButton::Left) => {
                        if self.drag.take().is_some() && !self.selection.is_empty() {
                            let text = std::mem::take(&mut self.selection);
                            if let Err(err) = Self::clipboard(&text) {
                                self.log.push(Entry::Note(err.to_string(), true));
                            }
                        }
                    }
                    MouseEventKind::Moved => dirty = false,
                    MouseEventKind::ScrollUp => self.scroll = self.scroll.saturating_add(3),
                    MouseEventKind::ScrollDown => self.scroll = self.scroll.saturating_sub(3),
                    _ => {}
                },
                _ => {}
            }
        }
    }
}
