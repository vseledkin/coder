//! Render the interactive conversation while the agent continues working.

// Rust guideline compliant 2026-08-12

mod activity;
mod copy;
pub(crate) mod dialog;
mod draft;
mod editing;
mod editor;
use editing::Prompt;
mod input;
mod manual;
pub(crate) use input::reserved;
mod markdown;
mod notify;
mod origin;
mod output;
mod paste;
mod paste_labels;
mod picker;
#[cfg(test)]
mod prebusy;
mod ruler;
mod selection;
#[cfg(test)]
mod tests;
mod theme;
mod transcript;
mod vi;
mod view;
mod voice;
mod vt;

use crate::{config::Route, session::Session};
use activity::{ACTIVITY_DELAY, Activity};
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
use serde_json::Value;
use std::{
    cell::RefCell,
    env, fs,
    io::{self, IsTerminal, Write},
    os::fd::AsFd,
    sync::{
        Arc, OnceLock,
        atomic::{AtomicBool, AtomicUsize, Ordering},
        mpsc,
    },
    thread,
    time::{Duration, Instant},
};
use theme::Theme;
use transcript::{Entry, Log, Step};

const PREVIEW_LINES: usize = 4;

macro_rules! ui_println {($($a:tt)*)=>{{ $crate::terminal::output(format_args!($($a)*),false,true) }}}
macro_rules! ui_eprintln {($($a:tt)*)=>{{ $crate::terminal::output(format_args!($($a)*),true,true) }}}
macro_rules! ui_print {($($a:tt)*)=>{{ $crate::terminal::output(format_args!($($a)*),false,false) }}}
macro_rules! ui_eprint {($($a:tt)*)=>{{ $crate::terminal::output(format_args!($($a)*),true,false) }}}

#[derive(Default)]
struct Status {
    antigravity: Option<String>,
    shell_dir: Option<std::path::PathBuf>,
    live: Option<Box<crate::console::Live>>,
    image_limit: Option<u64>,
    efforts: crate::catalog::effort::Options,
    source: Option<Box<picker::Source>>,
    model: String,
    provider: String,
    auth: String,
    cwd: String,
    budget: Option<crate::compaction::Budget>,
    price_break: Option<crate::usage::PriceBreak>,
    cost: Option<String>,
    ratio: Option<String>,
}
enum Update {
    Scope(Option<crate::coderscope::terminal::Request>),
    ManualSettings(Option<crate::control::Manual>),
    ModelNames(mpsc::Sender<Option<Vec<String>>>),
    Dialog(dialog::Dialog),
    QuestionsDone,
    Output(String, bool),
    Status(Status),
    Session(String, Vec<Entry>, Vec<String>, crate::skills::Menu),
    Editor(std::path::PathBuf, mpsc::Sender<()>),
    Picker(picker::Sessions),
    Active(bool),
    Input(String),
    Restore(Input),
    Correct(String),
    Suggestion(Option<String>),
    Delta(String),
    End,
    Continuation(Vec<String>),
    Retry,
    RetryWait(Option<(Instant, Duration, String)>),
    Tool(Step),
    ToolProgress(String),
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
    ThoughtReady,
    ThoughtEnd(bool),
    Delivered(String),
    Attachments(Vec<String>),
    Compacting(bool),
    Edit {
        live: Option<Box<crate::console::Live>>,
        note: String,
        counts: Option<(u64, u64)>,
        animate: bool,
    },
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
pub(crate) fn scope(request: Option<crate::coderscope::terminal::Request>) {
    send(Update::Scope(request));
}
pub fn enabled() -> bool {
    UPDATES.with_borrow(Option::is_some)
}

/// A closed terminal reports hangup even when the last read returned EOF.
pub(crate) fn hung_up(fd: impl AsFd) -> bool {
    use nix::poll::{PollFd, PollFlags, poll};
    let mut fds = [PollFd::new(fd.as_fd(), PollFlags::POLLIN)];
    poll(&mut fds, 0u16).is_ok()
        && fds[0]
            .revents()
            .is_some_and(|e| e.intersects(PollFlags::POLLHUP | PollFlags::POLLERR))
}

// Keep a write failure until dispatch has reaped tools and saved the turn.
// A consumer that stopped reading (for example, head) needs no diagnostic.
static OUTPUT_ERROR: OnceLock<io::Error> = OnceLock::new();

fn record_write(fd: impl AsFd, result: io::Result<()>) {
    if let Err(error) = result
        && error.kind() != io::ErrorKind::BrokenPipe
        && !(error.raw_os_error() == Some(nix::libc::EIO) && hung_up(fd))
    {
        let _ = OUTPUT_ERROR.set(error);
    }
}

pub(crate) fn check_output() -> io::Result<()> {
    let stdout = io::stdout();
    record_write(&stdout, stdout.lock().flush());
    match OUTPUT_ERROR.get() {
        Some(error) => Err(io::Error::new(
            error.kind(),
            format!("Could not write output: {error}"),
        )),
        None => Ok(()),
    }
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
        // A one-shot answer may go straight to a terminal. Preserve the
        // original bytes for pipes and files used by scripts.
        let tty = if err {
            io::stderr().is_terminal()
        } else {
            io::stdout().is_terminal()
        };
        let safe;
        let output: &dyn std::fmt::Display = if tty {
            safe = tty_text(&args.to_string());
            &safe
        } else {
            &args
        };
        // Direct descriptor writes bypass libtest's per-test capture and can
        // split a concurrent test's result line. CLI subprocesses still use
        // the real descriptors and exercise the production error handling.
        if cfg!(test) {
            if err {
                eprint!("{output}{tail}");
            } else {
                print!("{output}{tail}");
            }
            return;
        }
        // A terminal can disappear between a cancellation check and a
        // final status message. Reporting it must not panic during cleanup.
        if err {
            let stderr = io::stderr();
            record_write(&stderr, write!(stderr.lock(), "{output}{tail}"));
        } else {
            let stdout = io::stdout();
            record_write(&stdout, write!(stdout.lock(), "{output}{tail}"));
        }
    }
}
pub fn active(busy: bool) {
    send(Update::Active(busy));
}
pub(crate) fn manual_settings(settings: Option<crate::control::Manual>) {
    send(Update::ManualSettings(settings));
}
pub fn editor(path: std::path::PathBuf) {
    // Keep the turn lock until the editor has closed the shared transcript.
    let (done, wait) = mpsc::channel();
    send(Update::Editor(path, done));
    let _ = wait.recv();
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
pub(crate) fn restore(input: Input) {
    send(Update::Restore(input));
}
pub fn input(text: String) {
    send(Update::Input(text));
}

pub fn delta(text: &str) {
    send(Update::Delta(clean(text)));
}
pub(crate) fn retry_wait(wait: Option<(Duration, String)>) {
    send(Update::RetryWait(wait.map(|(duration, reason)| {
        (Instant::now(), duration, clean(&reason))
    })));
}
pub fn retry() {
    send(Update::Retry);
}
pub fn end() {
    send(Update::End);
}
pub(crate) fn continuation<'a>(messages: impl Iterator<Item = &'a str>) {
    send(Update::Continuation(messages.map(clean).collect()));
}
pub fn tool(cmd: &str, description: &str, manual: bool, timeout: Option<u64>) {
    if enabled() {
        let label = clean(description)
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" ");
        send(Update::Tool(
            Step::new(clean(cmd), label.chars().take(120).collect(), manual).with_timeout(timeout),
        ));
    }
}

pub fn tool_progress(text: &str) {
    send(Update::ToolProgress(clean(text)));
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
        let heading = match name {
            "diff" => Some("Conversation"),
            "new" => Some("Session"),
            "model" => Some("Model"),
            "login" => Some("Setup"),
            _ => None,
        };
        if let Some(heading) = heading {
            ui_println!("{heading}");
        }
        ui_println!("  /{name:<10} {desc}");
    }
    ui_println!("Keyboard shortcuts");
    let keys: Vec<_> = view::SHORTCUTS
        .into_iter()
        .chain([
            ("\\ enter", "new line"),
            ("ctrl+j", "new line"),
            ("ctrl+home/end", "draft start/end"),
            ("ctrl+←/→", "move by word"),
            ("alt+b/f", "move by word"),
            ("ctrl+w", "cut last word"),
            ("alt+backspace", "cut back one word"),
            ("alt+d", "cut next word"),
            ("ctrl+y", "restore cut text"),
            ("ctrl+t", "swap characters"),
            ("n / N", "older/newer match"),
            ("ctrl+x ctrl+e", "edit in $EDITOR"),
            ("ctrl+z", "suspend to the shell"),
            ("ctrl+_", "undo draft edit"),
            ("?", "show shortcuts"),
        ])
        .collect();
    let width = output::size().map_or(80, |(w, _)| usize::from(w));
    let columns = (width / 38).clamp(1, 3);
    let rows = keys.len().div_ceil(columns);
    for i in 0..rows {
        let mut line = String::new();
        for (key, action) in keys.iter().skip(i).step_by(rows) {
            line.push_str(&format!("  {key:<14} {action:<21}"));
        }
        ui_println!("{}", line.trim_end());
    }
}
pub fn preferences(settings: &Value) {
    if enabled() {
        send(Update::Preferences {
            theme: settings["theme"].as_str().unwrap_or("dark").into(),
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
pub(crate) fn thought_ready() {
    send(Update::ThoughtReady);
}
pub(crate) fn finish_thought(finished: bool) {
    send(Update::ThoughtEnd(finished));
}
pub fn delivered(s: &str) {
    if enabled() {
        send(Update::Delivered(clean(s)));
    }
}
pub(crate) fn attachments(labels: Vec<String>) {
    if !labels.is_empty() && enabled() {
        send(Update::Attachments(labels));
    }
}
pub fn compacting(active: bool) {
    send(Update::Compacting(active));
}
pub(crate) fn transcript_edit(session: &Session, event: &serde_json::Value) {
    if enabled() {
        send(Update::Edit {
            live: Some(Box::new(crate::console::Live::new(session))),
            note: crate::history::edit_note(event),
            counts: event["tokens_before"]
                .as_u64()
                .zip(event["tokens_after_est"].as_u64()),
            animate: event["viewed"].is_null(),
        });
    }
}

pub(crate) fn context_edit(session: &Session, event: &serde_json::Value) {
    let note = clean(&crate::history::compaction_note(event));
    if enabled() {
        send(Update::Edit {
            live: Some(Box::new(crate::console::Live::new(session))),
            note,
            counts: event["tokens_before"]
                .as_u64()
                .zip(event["estimated_tokens_after"].as_u64()),
            animate: event["type"] == "compaction",
        });
    } else {
        ui_eprintln!("{note}");
    }
}
pub(crate) fn antigravity_status(s: &Session, r: &Route, store: &crate::auth::Store, model: &str) {
    // The underlying route stays available to the normal picker, never to
    // the agent. Do not show its cost, context meter or Bash grant here.
    send(Update::Status(Status {
        antigravity: Some(model.to_owned()),
        model: clean(&format!("{model} · Antigravity")),
        source: Some(Box::new(picker::Source::new(
            store,
            r,
            &s.record.config["connection_id"],
        ))),
        ..Status::default()
    }));
}

pub(crate) fn agent_session() {
    send(Update::Session(
        "antigravity".into(),
        vec![],
        vec![],
        Default::default(),
    ));
}

pub fn status(s: &Session, r: &Route, store: &crate::auth::Store) {
    if !enabled() {
        return;
    }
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
    let prefix = if s.meter.plan_pricing() { "≈" } else { "" };
    send(Update::Status(Status {
        antigravity: None,
        shell_dir: s.path().map(std::path::Path::to_owned),
        live: Some(Box::new(crate::console::Live::new(s))),
        image_limit: Some(crate::images::limit(&s.record.config)),
        efforts: crate::catalog::effort::options(store, r),
        source: Some(Box::new(picker::Source::new(
            store,
            r,
            &s.record.config["connection_id"],
        ))),
        model: clean(&format!("{} · {}", r.model, r.effort)),
        provider: if r.provider == crate::config::RESPONSES {
            String::new()
        } else {
            clean(&r.provider)
        },
        auth: clean(&auth),
        cwd: clean(&cwd.to_string_lossy()),
        budget: crate::compaction::budget(s, r),
        price_break: s.meter.price_break(),
        ratio: s.meter.cache_ratio(),
        cost: s.meter.known_cost().filter(|&v| v > 0.).map(|n| {
            if n < 0.01 {
                format!("{prefix}<$0.01")
            } else {
                format!("{prefix}${n:.2}")
            }
        }),
    }));
}

pub fn replay(s: &Session, commands: crate::skills::Menu, full_summaries: bool) {
    if !enabled() {
        return;
    }
    let mut log = vec![];
    let mut history = vec![];
    let mut began = 0.;
    let mut pending = None;
    if let Ok(entries) = crate::history::timeline(&s.dir) {
        for v in entries {
            let text = clean(v["text"].as_str().unwrap_or_default());
            let ts = v["ts"].as_f64().unwrap_or_default();
            match v["kind"].as_str().or_else(|| v["type"].as_str()) {
                Some("user") if v["context_only"] != true => {
                    let text = clean(crate::history::user_text(&v));
                    began = ts;
                    let recalled = crate::history::recall(&v, &text);
                    if !recalled.trim().is_empty() {
                        history.push(recalled);
                    }
                    log.push(Entry::User(text));
                }
                Some("assistant") => log.push(Entry::Reply(text)),
                Some("transcript_edit") => {
                    log.push(Entry::Branch(crate::history::edit_note(&v), true))
                }
                Some("compaction" | "compaction_failed") => log.push(Entry::Branch(
                    clean(&crate::history::compaction_note(&v)),
                    true,
                )),
                Some("reasoning") if full_summaries => {
                    if let Some(note) = crate::reasoning::summary(&text, true) {
                        log.push(Entry::Summary(note));
                    }
                }
                Some("tool_call" | "tool_start") => {
                    let args =
                        serde_json::from_str::<Value>(v["args"].as_str().unwrap_or_default())
                            .unwrap_or_else(|_| v["args"].clone());
                    pending = args["command"].as_str().map(|cmd| {
                        let index = log.len();
                        // Zero is outside the valid range, so an absent timeout
                        // does not acquire the current session's default on replay.
                        let timeout = crate::shell::timeout(&args["timeout_s"], 0).ok();
                        log.push(Entry::Commands(vec![
                            Step::recorded(clean(cmd)).with_timeout(timeout),
                        ]));
                        index
                    });
                }
                Some("tool_result" | "tool_end") => {
                    // Only the paired result survives history::timeline.
                    if let Some(index) = pending.take()
                        && let Some(Entry::Commands(steps)) = log.get_mut(index)
                    {
                        let step = &mut steps[0];
                        step.output = clean(&crate::history::tool_result(
                            &s.dir,
                            &v,
                            Some(&step.command),
                        ));
                        if step.output == "bash: Interrupted" {
                            step.output = "[stopped]".into();
                        }
                    }
                }
                Some("finish" | "turn_end") => {
                    pending = None;
                    let state = v["status"].as_str().unwrap_or("done");
                    log.push(Entry::receipt(state, (ts - began).max(0.) as u64));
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
    send(Update::Session(s.record.id.clone(), log, history, commands));
}

#[derive(Default, Clone)]
pub(crate) enum Origin {
    #[default]
    Draft,
    /// Driver only. Never restore as an unbound command or forward as a prompt.
    GoalStop(crate::goal::StopRequest),
    /// A submitted full-screen follow-up, already checked for attachments.
    Queued,
    Shell,
    /// Remaining submissions after an answer, kept intact until the next
    /// session lock and provider preflight succeed.
    Followup(Vec<Input>),
    /// A shell that finished after its turn. Attach without opening a new turn.
    Context(String),
}

/// Keep dropped files with their draft through queuing, withdrawal and submission.
#[derive(Default, Clone)]
pub(crate) struct Input {
    pub text: String,
    pub model_choice: Option<crate::setup::models::Choice>,
    pub origin: Origin,
    // A direct composer draft carries the completion badge at Enter, not
    // the status obtained by reloading the session after taking the lock.
    pub goal_complete: Option<crate::goal::Completion>,
    /// A resolved message bypasses local commands, including on a later turn.
    /// Keep the original draft for withdrawal and recovery.
    pub expanded: Option<String>,
    pub drops: crate::images::Drops,
    marks: Vec<paste_labels::Mark>,
}
impl Input {
    pub(crate) fn local_text(&self) -> Option<&str> {
        self.expanded.is_none().then(|| self.text.trim_end())
    }

    pub(crate) fn prompt(&self) -> &str {
        self.expanded.as_deref().unwrap_or(&self.text)
    }
}
impl From<String> for Input {
    fn from(text: String) -> Self {
        Self {
            text,
            ..Self::default()
        }
    }
}

#[derive(Default, Clone)]
pub(crate) struct Queue(Arc<std::sync::Mutex<std::collections::VecDeque<Input>>>);
impl Queue {
    fn followup(&self) -> Option<Input> {
        let lines = std::mem::take(&mut *self.lines());
        Input::followup(lines.into())
    }

    fn withdraw(&self) -> Option<Input> {
        let mut lines = self.lines();
        let index = lines.iter().rposition(Input::withdrawable)?;
        lines.remove(index)
    }

    pub fn lines(&self) -> std::sync::MutexGuard<'_, std::collections::VecDeque<Input>> {
        self.0.lock().expect("terminal queue poisoned")
    }
}
#[derive(Default)]
struct Termination {
    signal: Arc<AtomicUsize>,
    handlers: Vec<signal_hook::SigId>,
}
impl Drop for Termination {
    fn drop(&mut self) {
        for handler in self.handlers.drain(..) {
            signal_hook::low_level::unregister(handler);
        }
    }
}

pub struct Guard(
    Option<thread::JoinHandle<()>>,
    pub(crate) Queue,
    Termination,
);
impl Guard {
    pub(crate) fn stopping(&self) -> bool {
        self.2.signal.load(Ordering::Relaxed) != 0
    }

    pub fn start(
        tx: mpsc::Sender<Input>,
        cancel: Arc<AtomicBool>,
        disconnected: Arc<AtomicBool>,
    ) -> io::Result<Self> {
        // Signal handlers only set a flag. The renderer restores terminal
        // modes and the main thread can cancel and reap outstanding tools.
        let mut termination = Termination::default();
        for signal in [signal_hook::consts::SIGTERM, signal_hook::consts::SIGHUP] {
            termination.handlers.push(signal_hook::flag::register_usize(
                signal,
                termination.signal.clone(),
                signal as usize,
            )?);
        }
        terminal::enable_raw_mode()?;
        let scope = Restore;
        execute!(
            io::stdout(),
            EnterAlternateScreen,
            EnableBracketedPaste,
            Hide
        )?;
        let (updates, rx) = mpsc::channel();
        let queue = Queue::default();
        let mut screen = Screen {
            queued: queue.clone(),
            exit_signal: termination.signal.clone(),
            ..Default::default()
        };
        let worker = thread::Builder::new().spawn(move || {
            let started = Instant::now();
            let mut metrics = (env::var_os("CODER_TUI_METRICS").as_deref() == Some("1".as_ref()))
                .then(output::Metrics::default);
            let result = screen.run(rx, tx, cancel.clone(), metrics.as_mut());
            if result.is_err() {
                // A turn can still be starting on the main thread. Unlike
                // Ctrl+C, a disconnect must survive the next Control::begin.
                disconnected.store(true, Ordering::Relaxed);
                cancel.store(true, Ordering::Relaxed);
            }
            screen.appearance.close();
            let elapsed = started.elapsed();
            drop(scope);
            if let Some(metrics) = metrics {
                let _ = writeln!(io::stderr().lock(), "{}", metrics.report(elapsed));
            }
            if screen.exit_signal.load(Ordering::Relaxed) != 0 {
                cancel.store(true, Ordering::Relaxed);
            } else if let Err(e) = result {
                if e.kind() != io::ErrorKind::UnexpectedEof && !hung_up(io::stdin()) {
                    let _ = writeln!(io::stderr().lock(), "Terminal error: {e}. Try --plain.");
                }
            } else {
                let (w, size_height) = output::size().unwrap_or((80, 24));
                let width = usize::from(w).max(8);
                screen.log.close();
                screen.log.layout(
                    width,
                    usize::from(size_height),
                    screen.expanded,
                    screen.theme,
                );
                let rows = &screen.log.rows.lines;
                let mut stdout = io::stdout().lock();
                for row in &rows[rows.len().saturating_sub(5000)..] {
                    if writeln!(stdout, "{}", clean(&row.to_string()).trim_end()).is_err() {
                        break;
                    }
                }
            }
        })?;
        UPDATES.with_borrow_mut(|out| *out = Some(updates));
        Ok(Self(Some(worker), queue, termination))
    }
}
impl Drop for Guard {
    fn drop(&mut self) {
        send(Update::Quit);
        UPDATES.with_borrow_mut(|out| *out = None);
        if let Some(worker) = self.0.take() {
            let _ = worker.join();
        }
        let signal = self.2.signal.load(Ordering::Relaxed);
        if signal != 0 {
            let _ = signal_hook::low_level::emulate_default_handler(signal as i32);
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
            LeaveAlternateScreen,
            terminal::EnableLineWrap
        );
        let _ = terminal::disable_raw_mode();
        #[cfg(target_os = "macos")]
        {
            // Restoring canonical mode sets PENDIN on Darwin. Let the line
            // discipline reprocess pending bytes without consuming them.
            use nix::poll::{PollFd, PollFlags, poll};
            let stdin = io::stdin();
            let _ = poll(&mut [PollFd::new(stdin.as_fd(), PollFlags::POLLIN)], 0u16);
        }
    }
}
#[derive(Default)]
struct Screen {
    scope: Option<crate::coderscope::terminal::Request>,
    exit_signal: Arc<AtomicUsize>,
    shell: Option<crate::control::Manual>,
    foreground: Option<manual::Job>,
    appearance: theme::Appearance,
    dialog: Option<dialog::Dialog>,
    copy_picker: Option<copy::Pending>,
    waiting_for_question: bool,
    log: Log,
    history: Vec<String>,
    /// Journal rows are user messages. Live history also includes local commands.
    stored_inputs: usize,
    session_id: Option<String>,
    next_clipboard: usize,
    drops: crate::images::Drops,
    draft: Input,
    suggestion: Option<String>,
    index: Option<usize>,
    input: String,
    cursor: usize,
    scroll: usize,
    scroll_anchor: Option<view::ScrollAnchor>,
    jump: Option<bool>,
    copy_rows: Vec<transcript::CopyText>,
    pressed_link: Option<Arc<str>>,
    last_click: Option<(Instant, u16, u16)>,
    select_word: bool,
    matches: usize,
    selected: usize,
    files: Option<Vec<String>>,
    commands: crate::skills::Menu,
    sessions: Vec<(String, String)>,
    session_picker: picker::Sessions,
    killed: String,
    edits: editing::Edits,
    saved: Option<editing::Saved>,
    ctrl_x: bool,
    column: Option<usize>,
    ctrl_c: Option<Instant>,
    flash: Option<(Instant, String)>,
    moving: bool,
    vi: vi::Vi,
    status: Status,
    composer_visible: bool,
    painted_run: Option<crate::goal::Run>,
    painted_complete: Option<crate::goal::Completion>,
    theme: Theme,
    busy: Option<Instant>,
    activity: Activity,
    queued: Queue,
    pastes: Vec<String>,
    labels: paste_labels::Labels,
    files_loaded: Option<Instant>,
    models: picker::Models,
    model_menu: picker::Menu,
    expanded: bool,
    match_at: usize,
    help: bool,
    help_page: usize,
    menu_closed: bool,
    last_escape: Option<Instant>,
    cleared_drops: Option<(usize, crate::images::Drops)>,
    retry_wait: Option<(Instant, Duration, String)>,
    quit_warning: Option<Instant>,
    clear: bool,
    mouse: bool,
    drag: Option<((u16, u16), (u16, u16))>,
    selection: String,
    thinking: String,
    vim: bool,
    normal: bool,
    thought: String,
    thought_ready: bool,
    last_title: Option<String>,
    streamed: usize,
    compacting: bool,
    edit: Option<(Instant, f64, f64)>,
    height: usize,
    voice: voice::Voice,
}

fn terminal_controls() -> &'static regex::Regex {
    static ESCAPES: std::sync::LazyLock<regex::Regex> = std::sync::LazyLock::new(|| {
        regex::Regex::new(concat!(
            r"\x1b\[[0-?]*[ -/]*[@-~]|\x1b\][^\x07\x1b]*(?:\x07|\x1b\\)|",
            r"\x1b[()][A-Z0-9]|[\x00-\x08\x0b-\x1f\x7f-\x9f]"
        ))
        .expect("terminal control sequence pattern")
    });
    &ESCAPES
}

pub(crate) fn clean(s: &str) -> String {
    terminal_controls().replace_all(s, "").into_owned()
}

fn tty_text(s: &str) -> String {
    // JSON encodes C0 controls but allows literal DEL and C1. Escape those
    // on the terminal so parsing an event still recovers the exact reply.
    terminal_controls()
        .replace_all(s, |m: &regex::Captures<'_>| match m[0].chars().next() {
            Some(ch @ '\x7f'..='\u{9f}') => format!("\\u{:04x}", ch as u32),
            _ => String::new(),
        })
        .into_owned()
}
impl Screen {
    fn run_live(&mut self, command: &str, args: &str) {
        let (Some(summary), Some(source)) = (&self.status.live, &self.status.source) else {
            return;
        };
        // This thread owns the screen. Capture the shared console formatter's
        // output locally so that it cannot mix with a running tool's stdout.
        let (tx, rx) = mpsc::channel();
        let prior = UPDATES.replace(Some(tx));
        let store = crate::auth::Store(source.home.clone());
        let result = if command == "/coderscope"
            && matches!(args, "" | "live")
            && let Some(request) = &self.scope
        {
            request.open(&store)
        } else {
            summary.run(&store, &source.route, command, args)
        };
        UPDATES.replace(prior);
        for update in rx.try_iter() {
            if let Update::Output(text, dim) = update {
                self.notice(clean(text.trim_end()), dim);
            } else {
                self.update(update);
            }
        }
        if let Err(error) = result {
            self.notice(clean(&format!("{command} failed, {error:#}")), true);
        }
    }

    // Capture the turn boundary on arrival, not when resizing or replaying
    // cached rows. Standalone commands and help keep the full screen width.
    fn notice(&mut self, text: String, dim: bool) {
        self.log.push(if self.busy.is_some() {
            Entry::Branch(text, dim)
        } else {
            Entry::Note(text, dim)
        });
    }

    fn thought_title(&self) -> Option<&str> {
        if self.thinking == "off" {
            return None;
        }
        crate::reasoning::split(&self.thought, self.thought_ready)
            .map(|(title, _)| title)
            .or(self.last_title.as_deref())
    }

    fn finish_thought(&mut self, finished: bool) {
        // In titles mode, keep the last step visible until its replacement
        // has a complete heading. Full mode moves the step into the log.
        if !finished {
            self.last_title = None;
        } else if self.thinking == "titles"
            && let Some((title, _)) = crate::reasoning::split(&self.thought, true)
        {
            self.last_title = Some(title.to_owned());
        }
        if self.thinking == "full"
            && let Some(note) = crate::reasoning::summary(&self.thought, finished)
        {
            self.log.close();
            self.log.stream_entry(Entry::Summary(note));
        }
        self.thought.clear();
        self.thought_ready = false;
    }

    fn update(&mut self, u: Update) -> bool {
        match u {
            Update::ManualSettings(settings) => self.shell = settings,
            Update::ModelNames(reply) => self
                .models
                .request(self.status.source.as_deref_mut(), reply),
            Update::Dialog(dialog) => {
                self.waiting_for_question = false;
                self.copy_picker = None;
                self.dialog = Some(dialog);
            }
            Update::QuestionsDone => {
                self.dialog = None;
                self.waiting_for_question = false;
            }
            Update::Output(s, dim) => {
                if dim && s.starts_with("[harness] turn ") {
                    return true;
                }
                let text = clean(&s);
                if !text.trim().is_empty() {
                    self.notice(text.trim_end().to_owned(), dim);
                }
            }
            Update::Tool(step) => {
                self.last_title = None;
                self.log.close();
                self.log.add_step(step);
            }
            Update::ToolProgress(out) => self.log.update_step(out, false),
            Update::ToolEnd(out) => self.log.update_step(out, true),
            Update::Delta(s) => {
                if !self.thought.is_empty() {
                    self.finish_thought(true);
                }
                self.last_title = None;
                self.streamed += s.chars().count();
                self.log.partial.push_str(&s);
            }
            Update::Thought(s) => {
                if self.thought_ready {
                    self.finish_thought(true);
                }
                self.thought.push_str(&s);
            }
            Update::ThoughtReady => self.thought_ready = true,
            Update::ThoughtEnd(finished) => self.finish_thought(finished),
            Update::RetryWait(wait) => self.retry_wait = wait,
            Update::Retry => {
                self.streamed = self.streamed.saturating_sub(self.log.rollback());
                self.activity = Activity::default();
                self.last_title = None;
                self.thought.clear();
                self.thought_ready = false;
            }
            Update::End | Update::Continuation(_) => {
                if !self.log.partial.is_empty() {
                    self.edit = None;
                }
                self.finish_thought(true);
                self.last_title = None;
                self.log.close();
                if let Update::Continuation(messages) = u {
                    for line in messages {
                        self.log.stream_entry(Entry::User(line));
                    }
                } else {
                    self.log.commit();
                }
            }
            Update::Receipt(status) => {
                self.edit = None;
                self.activity = Activity::default();
                self.quit_warning = None;
                self.log.close();
                if !matches!(status.as_str(), "done" | "idle" | "replied") {
                    let count = self.restore_queue();
                    if count > 0 {
                        self.notice(format!("Not sent · {count} back in the input"), true);
                    }
                }
                let elapsed = self
                    .busy
                    .take()
                    .map_or(0, |start| start.elapsed().as_secs());
                self.log.push(Entry::receipt(&status, elapsed));
                self.notify(elapsed, &status);
            }
            Update::Compacting(active) => self.compacting = active,
            Update::Edit {
                live,
                note,
                counts,
                animate,
            } => {
                self.log.close();
                self.log.push(Entry::Branch(note, true));
                self.status.live = live;
                self.edit = None;
                if let Some((before, after)) = counts
                    && let Some(budget) = &mut self.status.budget
                {
                    budget.used = after;
                    let share = |n: u64| (n as f64 / budget.window.max(1) as f64).min(1.);
                    let (from, to) = (share(before), share(after));
                    if animate && (to - from).abs() > 0.005 {
                        self.edit = Some((Instant::now(), from, to));
                    }
                }
            }
            Update::Login(service, home, tx) => {
                let result = env::current_exe().and_then(|exe| {
                    let mut command = std::process::Command::new(exe);
                    command.args(["login", &service]).env("CODER_HOME", home);
                    if service == "copilot" {
                        command.args(["--allow-plaintext", "--default"]);
                    }
                    self.run_external(&mut command)
                });
                let _ = tx.send(result);
            }
            Update::Preferences {
                theme,
                thinking,
                vim,
                mouse,
            } => {
                if thinking != self.thinking {
                    self.activity = Activity::default();
                    self.last_title = None;
                }
                self.thinking = thinking;
                self.vim = vim;
                self.normal &= vim;
                self.mouse = mouse;
                // An unanswered background query leaves the last palette
                // intact. Initial auto mode already uses the environment.
                if theme != "auto" {
                    self.theme = Theme::new(&theme);
                }
                self.appearance.configure(theme == "auto");
                self.log.invalidate();
            }
            Update::Session(id, log, h, c) => {
                if self
                    .session_id
                    .as_ref()
                    .is_some_and(|previous| previous != &id)
                {
                    // A login or deleted-session recovery can already have
                    // restored the pending input. Keep only what it references.
                    self.foreground = None;
                    self.reset_pastes();
                    crate::images::retain_referenced(&mut self.drops, &self.input);
                    self.next_clipboard = 0;
                    self.suggestion = None;
                }
                self.draft = Input::default();
                self.session_id = Some(id);
                self.log = Log::from(log);
                self.stored_inputs = h.len();
                self.history = h;
                self.labels.clear_history();
                self.cleared_drops = None;
                self.last_escape = None;
                self.commands = c;
                self.scroll = 0;
                self.scroll_anchor = None;
                self.files = None;
                self.files_loaded = None;
                self.index = None;
                self.edit = None;
            }
            Update::Status(s) => {
                self.status = s;
                self.voice_restore();
            }
            Update::Scope(request) => self.scope = request,
            Update::Picker(entries) => {
                self.session_picker = entries;
                self.refresh_sessions();
                self.menu_closed = false;
                self.set_input("/resume ".into());
            }
            Update::Editor(path, done) => {
                let result = fs::read(&path).and_then(|before| {
                    self.external_editor(&path, false)?;
                    Ok(if fs::read(&path)? == before {
                        "The context is unchanged."
                    } else {
                        "Your edits are sent with the next message. Coder reports and ignores invalid edits."
                    })
                });
                let notice = match result {
                    Ok(message) => message.to_string(),
                    Err(error) => format!("/context failed, {error}"),
                };
                self.notice(clean(&notice), true);
                let _ = done.send(());
            }
            Update::Suggestion(text) => self.suggestion = text,
            Update::Correct(text) => {
                self.notice(self.command_hint(&text), true);
                if self.input.is_empty() && self.prompt().is_none() {
                    self.set_input(text);
                    self.menu_closed = true;
                }
            }
            Update::Input(text) => self.set_input(clean(&text)),
            Update::Restore(mut input) => {
                self.waiting_for_question = false;
                let text = clean(&input.text);
                if text != input.text {
                    input.marks.clear();
                    input.text = text;
                }
                if matches!(self.log.entries.back(), Some((_, Entry::User(s))) if s == &input.text)
                {
                    self.log.entries.pop_back();
                    self.log.invalidate();
                }
                if let Origin::Followup(lines) = input.origin {
                    let mut queue = self.queued.lines();
                    for line in lines.into_iter().rev() {
                        queue.push_front(line);
                    }
                } else {
                    self.queued.lines().push_front(input);
                }
                self.restore_queue();
            }
            Update::Active(busy) => {
                self.busy = busy.then(Instant::now);
                self.activity = Activity::default();
                self.quit_warning = None;
                self.streamed = 0;
                self.last_title = None;
                self.thought.clear();
                self.thought_ready = false;
            }
            Update::Delivered(text) => self.log.push(Entry::User(text)),
            Update::Attachments(labels) => self.log.push(Entry::Attachments(labels)),
            Update::Quit => return false,
        }
        true
    }
    fn apply_updates(
        &mut self,
        rx: &mpsc::Receiver<Update>,
        tx: &mpsc::Sender<Input>,
        dirty: &mut bool,
    ) -> bool {
        for update in rx.try_iter() {
            if matches!(update, Update::Active(false))
                && let Some(line) = self.queued.followup()
            {
                self.log.push(Entry::User(line.text.clone()));
                let _ = tx.send(line);
            }
            // Retain the complete preview for expansion even when the visible
            // tail is unchanged or the command has not yet been revealed.
            if let Update::ToolProgress(output) = update {
                *dirty |= self.log.progress_changes(&output);
                self.log.update_step(output, false);
                continue;
            }
            // Hidden summary text must not cause cursor writes on every token.
            // A completed step in full mode can also add transcript rows.
            let title_only = match &update {
                Update::ThoughtReady => true,
                Update::Thought(_) => !self.thought_ready || self.thinking != "full",
                Update::ThoughtEnd(_) => self.thought.is_empty() || self.thinking != "full",
                _ => false,
            };
            let before = (title_only && !*dirty).then(|| self.thought_title().map(str::to_owned));
            if !self.update(update) {
                return false;
            }
            *dirty |= before.is_none_or(|title| title.as_deref() != self.thought_title());
        }
        *dirty |= self.poll_manual(tx);
        true
    }

    fn run(
        &mut self,
        rx: mpsc::Receiver<Update>,
        tx: mpsc::Sender<Input>,
        cancel: Arc<AtomicBool>,
        mut metrics: Option<&mut output::Metrics>,
    ) -> io::Result<()> {
        let mut term = output::Output::fullscreen(io::stdout(), metrics.is_some())?;
        let mut dirty = true;
        let mut captured = false;
        let mut pending = std::collections::VecDeque::new();
        let mut drawn = Instant::now();
        let mut reader = vt::Reader::default();
        let mut size = output::size()?;
        self.appearance.attached = true;
        loop {
            if self.exit_signal.load(Ordering::Relaxed) != 0 {
                cancel.store(true, Ordering::Relaxed);
                return Ok(());
            }
            if !self.apply_updates(&rx, &tx, &mut dirty) {
                return Ok(());
            }
            dirty |= self.poll_voice(&tx, &cancel);
            if self.waiting_for_question
                || (self.dialog.is_none()
                    && self.status.model.is_empty()
                    && !self.session_picker.active)
            {
                // The composer must not receive input before replay or between sign-in fields.
                if hung_up(io::stdin()) {
                    return Err(io::ErrorKind::UnexpectedEof.into());
                }
                match rx.recv_timeout(Duration::from_millis(50)) {
                    Ok(update) => {
                        if !self.update(update) {
                            return Ok(());
                        }
                        dirty = true;
                        continue;
                    }
                    Err(mpsc::RecvTimeoutError::Timeout) => continue,
                    Err(mpsc::RecvTimeoutError::Disconnected) => return Ok(()),
                }
            }
            if self.clear {
                term = output::Output::fullscreen(io::stdout(), metrics.is_some())?;
                dirty = true;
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
            if self.ctrl_c.is_some() && !self.confirming_ctrl_c() {
                self.ctrl_c = None;
                dirty = true;
            }
            if self
                .flash
                .as_ref()
                .is_some_and(|(t, _)| t.elapsed() >= Duration::from_secs(2))
            {
                self.flash = None;
                dirty = true;
            }
            if self.last_escape.is_some() && !self.confirming_escape() {
                self.last_escape = None;
                dirty = true;
            }
            if self
                .edit
                .is_some_and(|(t, _, _)| t.elapsed() > Duration::from_secs(3))
            {
                self.edit = None;
                dirty = true;
            }
            dirty |= self.model_menu.poll();
            if self.models.poll(self.status.source.as_deref()) {
                if let Some(source) = self.status.source.as_deref() {
                    let store = crate::auth::Store(source.home.clone());
                    self.status.efforts = crate::catalog::effort::options(&store, &source.route);
                }
                if let Some(error) = self.models.error.take()
                    && self.input.starts_with("/model")
                {
                    self.notice(clean(&error), true);
                }
                dirty = true;
            }
            // Paint a burst of ordinary keys together, including a dropped
            // path. Still process each key through the active input mode.
            let typing = matches!(pending.front(), Some(Event::Key(k))
                if k.code.as_char().is_some() && !k.modifiers.intersects(event::KeyModifiers::CONTROL | event::KeyModifiers::ALT));
            let now = Instant::now();
            dirty |= self.refresh_activity(now, dirty);
            if dirty && (!typing || pending.len().is_multiple_of(512))
                || self.activity_tick(drawn, now, size.0.into())
            {
                let started = metrics.as_ref().map(|_| Instant::now());
                term.draw(|f| self.render(f, now))?;
                if let (Some(metrics), Some(started)) = (&mut metrics, started) {
                    metrics.record(term.backend_mut(), started.elapsed());
                }
                dirty = false;
                drawn = now;
            }
            let first_in_batch = pending.is_empty();
            if first_in_batch {
                reader.poll(&mut pending)?;
                for report in reader.reports.drain(..) {
                    if let Some(theme) = self.appearance.report(report)
                        && theme != self.theme
                    {
                        self.theme = theme;
                        self.log.invalidate();
                        dirty = true;
                    }
                }
                if let Ok(new_size) = output::size()
                    && new_size != size
                {
                    size = new_size;
                    self.clear = true;
                    self.drag = None;
                    dirty = true;
                }
                if pending.is_empty() {
                    continue;
                }
            }
            let Some(event) = pending.pop_front() else {
                continue;
            };
            if matches!(&event, Event::Mouse(m) if m.kind == MouseEventKind::Moved) {
                continue;
            }
            dirty = true;
            // The agent can begin a request while poll is waiting for a key.
            // Apply the new busy state before deciding what Ctrl-C should do.
            if !self.apply_updates(&rx, &tx, &mut dirty) {
                return Ok(());
            }
            if let Some(job) = &self.foreground {
                if let Event::Key(k) = event
                    && (k.code == event::KeyCode::Esc
                        || k.code == event::KeyCode::Char('c')
                            && k.modifiers.contains(event::KeyModifiers::CONTROL))
                {
                    job.cancel();
                }
                continue;
            }
            if self.models.waiting.is_some() {
                if let Event::Key(k) = event
                    && (k.code == event::KeyCode::Esc
                        || k.code == event::KeyCode::Char('c')
                            && k.modifiers.contains(event::KeyModifiers::CONTROL))
                    && let Some(reply) = self.models.waiting.take()
                {
                    let _ = reply.send(None);
                }
                continue;
            }
            if let Some(dialog) = &mut self.dialog {
                if dialog.event(event) {
                    self.dialog = None;
                    if self.copy_picker.is_some() {
                        self.finish_copy();
                    } else {
                        self.waiting_for_question = true;
                    }
                }
                continue;
            }
            if self.voice_setup_event(&event, size) {
                continue;
            }
            match event {
                Event::Key(k) if k.kind != KeyEventKind::Release => {
                    if self.voice_key(k) || self.capture_drop(k, first_in_batch) {
                        continue;
                    }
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
                        self.select_word = self.last_click.is_some_and(|(when, y, x)| {
                            (y, x) == at && when.elapsed() < Duration::from_millis(450)
                        });
                        self.last_click = Some((Instant::now(), m.row, m.column));
                        self.press_link(at);
                        self.drag = Some((at, at));
                        self.selection.clear();
                    }
                    MouseEventKind::Drag(MouseButton::Left) => {
                        self.pressed_link = None;
                        self.select_word = false;
                        if let Some((_, end)) = &mut self.drag {
                            *end = (m.row, m.column);
                        }
                    }
                    MouseEventKind::Up(MouseButton::Left) => {
                        // The release can move past the last motion event or
                        // be the only event after the initial press.
                        if let Some((_, end)) = &mut self.drag
                            && *end != (m.row, m.column)
                        {
                            *end = (m.row, m.column);
                            self.select_word = false;
                            // Recompute the copied text without briefly displaying
                            // a highlight that the next frame would remove.
                            self.layout_frame(&mut term.get_frame(), Instant::now(), false);
                            term.current_buffer_mut().reset();
                        }
                        if let Some(url) = self.release_link((m.row, m.column))
                            && webbrowser::open(&url).is_err()
                        {
                            self.notice(
                                "Could not open link in browser. Use /copy to copy the reply."
                                    .into(),
                                true,
                            );
                        }
                        if self.drag.take().is_some() && !self.selection.is_empty() {
                            let text = std::mem::take(&mut self.selection);
                            if let Err(err) = Self::clipboard(&text) {
                                self.notice(err.to_string(), true);
                            }
                        }
                    }
                    MouseEventKind::ScrollUp => self.scroll = self.scroll.saturating_add(3),
                    MouseEventKind::ScrollDown => self.scroll = self.scroll.saturating_sub(3),
                    _ => {}
                },
                _ => {}
            }
        }
    }
}
