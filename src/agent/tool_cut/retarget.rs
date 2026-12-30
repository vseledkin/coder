//! A submitted goal command must not transfer to another writer's objective.

// Rust guideline compliant 2026-08-12

use super::{Host, META, PENDING, Process, events, journal, read};
use crate::{
    control::Control,
    session::{Refresh, Session},
    terminal::Input,
    transport::Transport,
};
use clap::Parser;
use nix::{
    fcntl::{FcntlArg, FdFlag, fcntl},
    poll::{PollFd, PollFlags, poll},
    pty::{Winsize, openpty},
    sys::{
        stat::Mode,
        termios::{LocalFlags, tcgetattr},
    },
    unistd::mkfifo,
};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    cell::RefCell,
    env,
    fs::{self, File},
    io::{Read, Write},
    os::{
        fd::AsFd,
        unix::{
            fs::{MetadataExt, OpenOptionsExt},
            process::CommandExt,
        },
    },
    path::Path,
    process::{Command, ExitCode},
    sync::{atomic::Ordering, mpsc},
    time::{Duration, Instant},
};
use wait_timeout::ChildExt;

const ARGS: [&str; 3] = [
    "--exact",
    "agent::tool_cut::retarget::delayed_goal",
    "--nocapture",
];
const CHILD: &str = "CODER_TEST_DELAYED_GOAL";
const BASE: &str = "http://127.0.0.1:1";
const START: &str = "/goal --budget 100 inspect alpha";
const EDIT: &str = "/goal edit verify beta";
const CLEAR: &str = "/goal clear";
const PAUSE: &str = "/goal pause";
const TEXT: &str = "checked alpha";
const WAIT: Duration = Duration::from_secs(12);
const GATES: [&str; 4] = ["settled", "received", "refreshed", "before-debit"];
const RULERS: [&str; 7] = [
    "Goal · active · inspect alpha",
    "Goal · paused · inspect alpha",
    "Goal · usage limited · inspect alpha",
    "Goal · paused · verify beta",
    "Goal · usage limited · verify beta",
    "Goal · complete · inspect alpha",
    "Goal · budget limited · inspect alpha",
];

fn goal(g: &Value) -> u8 {
    if g.is_null() {
        return 0;
    }
    assert!(g["token_budget"] == 100);
    match (
        g["objective"].as_str().unwrap(),
        g["status"].as_str().unwrap(),
    ) {
        ("inspect alpha", "active") => 1,
        ("inspect alpha", "paused") => 2,
        ("inspect alpha", "usage_limited") => 3,
        ("verify beta", "paused") => 4,
        ("verify beta", "usage_limited") => 5,
        ("inspect alpha", "complete") => 6,
        ("inspect alpha", "budget_limited") => 7,
        _ => panic!("unexpected objective or status"),
    }
}

// Dispatch thread only. An editable character after Enter fences the real
// screen's send; the driver receives the original Input unmodified.
struct Arm {
    pipe: File,
    peer: bool,
    pause: bool,
    sent: bool,
    phase: u8,
    joined: Option<u8>,
    probe: Option<crate::goal::StopRequest>,
}

thread_local! {
    static ARM: RefCell<Option<Arm>> = const { RefCell::new(None) };
}

impl Arm {
    // Probe a detached clone, never the dispatcher's actual run slot.
    fn eligible(&self, s: &Session) -> u8 {
        let Some(request) = &self.probe else { return 0 };
        let verb = if self.phase == 1 { PAUSE } else { CLEAR };
        s.goal
            .clone()
            .is_some_and(|mut g| g.accept_stop(request, Some(verb)))
            .into()
    }

    fn report(&mut self, event: u8, a: u8, b: u8) {
        self.pipe.write_all(&[event, a, b]).unwrap();
    }

    fn hold(&mut self, slot: usize, event: u8, a: u8, b: u8) {
        let gate = File::options()
            .read(true)
            .write(true)
            .open(GATES[slot])
            .unwrap();
        self.report(event, a, b);
        gate.lock().unwrap();
        gate.unlock().unwrap();
    }
}

// Native prepared send, before request(). No transport timing or credential
// observation is synthesized, and B cannot send at all.
pub(in crate::agent) fn answer(
    http: &Transport<'_>,
    items: &[Value],
    tools: &[Value],
) -> Option<Value> {
    ARM.with_borrow_mut(|arm| {
        let arm = arm.as_mut()?;
        assert!(!arm.peer && !arm.sent, "unexpected provider work");
        arm.sent = true;
        let c = http.control.unwrap();
        assert!(c.interactive && !c.allow_bash && c.session_program.is_none() && !http.stream);
        let route = http.route;
        assert!(route.provider == crate::config::RESPONSES && route.base == BASE);
        assert!(route.model == "local" && route.mode == "none" && route.key.is_none());
        let dir = Host::NativePrint.directory(Path::new("."));
        let m = read(&dir.join(META));
        assert!(m["session_id"] == http.session_id.simple().to_string());
        assert_eq!(goal(&m["thread_goal"]), 1);
        assert!(items.len() == 1 && items[0]["role"] == "user" && tools == crate::goal::tools());
        let text = items[0]["content"][0]["text"].as_str().unwrap();
        assert!(text.starts_with("Pursue this session goal: inspect alpha\n"));
        assert!(text.ends_with("Token budget: 100; remaining: 100."));
        let mut usage = json!({
            "input_tokens":100,
            "input_tokens_details":{"cached_tokens":80,"cache_write_tokens":5}
        });
        if arm.joined.is_none() && !arm.pause {
            usage["output_tokens"] = json!(7);
        }
        let message = json!({
            "type":"message", "role":"assistant",
            "content":[{"type":"output_text","text":TEXT}]
        });
        if let Some(case) = arm.joined {
            usage["cost_usd"] = json!(0.01);
            if case != MISSING_OUTPUT {
                usage["output_tokens"] = json!(if case == EXHAUST { 80 } else { 79 });
            }
            let call = json!({"type":"function_call", "call_id":"finish", "name":"update_goal",
                "arguments":json!({"status":"complete"}).to_string()});
            return Some(json!({"status":"completed", "output":[message,call], "usage":usage}));
        }
        Some(json!({"status":"completed", "output":[message], "usage":usage}))
    })
}

pub(in crate::agent) fn settled(c: &Control) {
    ARM.with_borrow_mut(|arm| {
        let Some(a) = arm else { return };
        if a.joined.is_some() {
            let cancel = c.cancelled.load(Ordering::Relaxed);
            let empty = c.queue().unwrap().lines().is_empty();
            a.hold(0, b'S', cancel.into(), empty.into());
            return;
        }
        assert!(a.sent && !c.cancelled.load(Ordering::Relaxed));
        a.hold(0, b'S', 0, 0);
        let cancel = c.cancelled.load(Ordering::Relaxed);
        let empty = c.queue().unwrap().lines().is_empty();
        a.report(b'C', cancel.into(), empty.into());
    })
}

// Downstream of unlock, not inside the goal handler: stale refusal and
// successful consumption must both reach this fence.
pub(crate) fn idle(s: &Session) {
    ARM.with_borrow_mut(|arm| {
        if let Some(a) = arm {
            a.report(b'I', goal(&json!(s.goal)), a.eligible(s));
        }
    })
}

pub(crate) fn received(input: &Input) {
    ARM.with_borrow_mut(|arm| {
        let Some(a) = arm else { return };
        if a.joined.is_some() && a.sent {
            a.phase += 1;
            match (&input.origin, input.local_text(), a.phase) {
                (crate::terminal::Origin::GoalStop(request), Some(PAUSE), 1)
                | (crate::terminal::Origin::GoalStop(request), Some(CLEAR), 2) => {
                    a.probe = Some(request.clone());
                    a.hold(usize::from(a.phase), b'D', a.phase, 0);
                }
                (crate::terminal::Origin::Draft, Some(CLEAR), 3) => a.probe = None,
                _ => panic!("wrong successive stop or origin"),
            }
            return;
        }
        if a.sent && a.phase == 0 {
            let verb = match input.local_text() {
                Some(CLEAR) => 1,
                Some(PAUSE) => 2,
                _ => panic!("missing delayed local command"),
            };
            a.phase = 1;
            a.hold(1, b'D', verb, 0);
        }
    })
}

pub(crate) fn refreshed(s: &Session, refresh: &Refresh) {
    ARM.with_borrow_mut(|arm| {
        let Some(a) = arm else { return };
        if a.joined.is_some() && a.sent {
            assert!(matches!(refresh, Refresh::Current));
            if a.probe.is_some() {
                a.report(b'R', a.phase, a.eligible(s));
            }
            return;
        }
        if a.phase == 1 {
            let code = match refresh {
                Refresh::Current => 1,
                Refresh::Reloaded => 2,
                Refresh::InvalidConfig(_) => panic!("invalid synthetic config"),
            };
            a.phase = 2;
            a.hold(2, b'R', code, goal(&json!(s.goal)));
        }
    })
}

fn worker(role: u8) {
    assert!(role < 8 && env::var_os("CODER_TEST_RECEIPTS").is_none());
    assert!(
        env::args_os()
            .skip(1)
            .eq(ARGS.map(std::ffi::OsString::from))
    );
    dispatch_worker(role, None);
}

fn dispatch_worker(role: u8, joined: Option<u8>) {
    let peer = joined.is_none() && role >= 4;
    let mut args = vec![
        "coder",
        "--no-bash",
        "--context-policy",
        "full",
        "--max-turns",
        "1",
    ];
    let dir;
    if peer {
        dir = Host::NativePrint.directory(Path::new("."));
        args.extend(["--resume", dir.file_name().unwrap().to_str().unwrap()]);
    }
    let pipe = File::options()
        .write(true)
        .open(format!("events-{role}"))
        .unwrap();
    ARM.set(Some(Arm {
        pipe,
        peer,
        pause: role & 2 != 0,
        sent: false,
        phase: 0,
        joined,
        probe: None,
    }));
    assert_eq!(
        crate::dispatch(crate::Cli::try_parse_from(args).unwrap()).unwrap(),
        ExitCode::SUCCESS
    );
    let a = ARM.take().unwrap();
    if let Some(case) = joined {
        assert!(a.sent && a.phase == if case == CONTENDED { 2 } else { 3 });
        return;
    }
    assert_eq!((a.sent, a.phase), if peer { (false, 0) } else { (true, 2) });
}

struct Tty {
    child: Process,
    keys: File,
    slave: File,
    flags: LocalFlags,
    chunks: mpsc::Receiver<Vec<u8>>,
    screen: vt100::Parser,
    events: File,
    _keeper: File,
}

impl Tty {
    fn open(root: &Path, role: u8) -> Self {
        Self::launch(root, role, ARGS)
    }

    fn launch(root: &Path, role: u8, args: [&str; 3]) -> Self {
        let path = root.join(format!("events-{role}"));
        mkfifo(&path, Mode::S_IRUSR | Mode::S_IWUSR).unwrap();
        let events = File::options()
            .read(true)
            .custom_flags(nix::libc::O_NONBLOCK)
            .open(&path)
            .unwrap();
        let keeper = File::options()
            .write(true)
            .custom_flags(nix::libc::O_NONBLOCK)
            .open(&path)
            .unwrap();
        let size = Winsize {
            ws_row: 36,
            ws_col: 128,
            ws_xpixel: 0,
            ws_ypixel: 0,
        };
        let pty = openpty(Some(&size), None).unwrap();
        let slave = File::from(pty.slave);
        let keys = File::from(pty.master);
        for fd in [&keys, &slave] {
            fcntl(fd, FcntlArg::F_SETFD(FdFlag::FD_CLOEXEC)).unwrap();
        }
        let flags = tcgetattr(&slave).unwrap().local_flags;
        let child = Process(
            Command::new(env::current_exe().unwrap())
                .args(args)
                .process_group(0)
                .current_dir(root)
                .env_clear()
                .env("HOME", root)
                .env("TMPDIR", root)
                .env("CODER_HOME", root)
                .env("PATH", root.join("empty-bin"))
                .env("TERM", "xterm-256color")
                .env(CHILD, role.to_string())
                .stdin(slave.try_clone().unwrap())
                .stdout(slave.try_clone().unwrap())
                .stderr(slave.try_clone().unwrap())
                .spawn()
                .unwrap(),
        );
        let mut reader = keys.try_clone().unwrap();
        let (tx, chunks) = mpsc::channel();
        std::thread::spawn(move || {
            let mut bytes = [0; 4096];
            while let Ok(n) = reader.read(&mut bytes) {
                if n == 0 || tx.send(bytes[..n].to_vec()).is_err() {
                    break;
                }
            }
        });
        Self {
            child,
            keys,
            slave,
            flags,
            chunks,
            screen: vt100::Parser::new(size.ws_row, size.ws_col, 0),
            events,
            _keeper: keeper,
        }
    }

    fn event(&mut self, tag: u8) -> [u8; 2] {
        let mut fds = [PollFd::new(self.events.as_fd(), PollFlags::POLLIN)];
        assert_eq!(
            poll(&mut fds, u16::try_from(WAIT.as_millis()).unwrap()).unwrap(),
            1,
            "missing driver fence {tag}"
        );
        let mut data = [0; 3];
        self.events.read_exact(&mut data).unwrap();
        assert_eq!(data[0], tag);
        [data[1], data[2]]
    }

    fn send(&mut self, text: &str) {
        self.keys.write_all(text.as_bytes()).unwrap();
    }

    fn frame(&mut self, ready: impl Fn(&str) -> bool) -> String {
        let end = Instant::now() + WAIT;
        loop {
            let left = end.saturating_duration_since(Instant::now());
            assert!(!left.is_zero(), "terminal fence timed out");
            let bytes = self
                .chunks
                .recv_timeout(left)
                .expect("missing terminal frame");
            self.screen.process(&bytes);
            let v = self.screen.screen().contents();
            if ready(&v) {
                return v;
            }
        }
    }

    fn ready(&mut self, state: u8) {
        assert_eq!(self.event(b'I')[0], state);
        self.frame(|v| quiet(v) && v.contains("Ask anything") && ruler(v) == state);
    }

    fn draft(&mut self, text: &str) {
        self.send(text);
        self.frame(|v| composer(v) == Some(text));
        self.send("\r");
    }

    // Neither a success message nor a particular refusal is a prerequisite
    // for collecting the diagnostic. Probe only after the next idle event.
    fn outcome(&mut self, probe: &str) -> [u8; 3] {
        let live = self.event(b'I')[0];
        self.send(probe);
        let v = self.frame(|v| quiet(v) && composer(v).is_some_and(|line| line.ends_with(probe)));
        self.send("\x15");
        self.frame(|v| quiet(v) && v.contains("Ask anything"));
        [live, ruler(&v), notice(&v)]
    }

    fn join(mut self) -> u64 {
        self.send("/quit\r");
        let status = self
            .child
            .0
            .wait_timeout(WAIT)
            .unwrap()
            .expect("console failed to quit");
        assert!(status.success());
        assert_eq!(tcgetattr(&self.slave).unwrap().local_flags, self.flags);
        1
    }
}

// The short, single-line drafts are below the input rule. A replayed
// slash command in the transcript cannot acknowledge another submission.
fn composer(v: &str) -> Option<&str> {
    let mut lines = v.lines().rev().map(str::trim);
    let text = lines.find_map(|line| line.strip_prefix("› "))?;
    lines.next()?.starts_with("──").then_some(text)
}

fn quiet(v: &str) -> bool {
    v.contains("? for shortcuts") && !v.contains("esc to interrupt")
}

fn busy(v: &str) -> bool {
    v.contains("esc to interrupt")
        && v.contains("enter queues a message")
        && v.contains(TEXT)
        && ruler(v) == 1
}

fn ruler(v: &str) -> u8 {
    RULERS
        .iter()
        .position(|label| v.contains(&format!("── {label} ─")))
        .map_or(0, |i| i as u8 + 1)
}

fn notice(v: &str) -> u8 {
    if v.contains("Goal cleared.") {
        return 1;
    }
    if v.contains("Goal paused. Use /goal resume") {
        return 2;
    }
    let lower = v.to_ascii_lowercase();
    if lower
        .lines()
        .any(|l| l.contains("goal") && (l.contains("changed") || l.contains("stale")))
    {
        3
    } else if lower.contains("/goal failed,") {
        4
    } else {
        0
    }
}

type Pin = (u64, u64);
fn pin(m: fs::Metadata) -> Pin {
    (m.dev(), m.ino())
}

fn folder(path: &Path) -> Pin {
    let m = fs::symlink_metadata(path).unwrap();
    assert!(m.is_dir());
    pin(m)
}

struct Lock {
    dir: Pin,
    file: File,
    digits: u64,
}

impl Lock {
    fn new(dir: &Path) -> Self {
        let file = File::options()
            .read(true)
            .custom_flags(nix::libc::O_NOFOLLOW | nix::libc::O_NONBLOCK)
            .open(dir.join(".state/session.lock"))
            .unwrap();
        Self {
            dir: folder(dir),
            file,
            digits: 0,
        }
    }

    fn sample(&mut self, dir: &Path) {
        let check = || {
            let m = fs::symlink_metadata(dir.join(".state/session.lock")).unwrap();
            assert!(
                folder(dir) == self.dir
                    && m.is_file()
                    && pin(m) == pin(self.file.metadata().unwrap())
            );
        };
        check();
        let code = match self.file.try_lock() {
            Ok(()) => {
                self.file.unlock().unwrap();
                1
            }
            Err(fs::TryLockError::WouldBlock) => 2,
            Err(_) => panic!("lock probe failed"),
        };
        check();
        self.digits = self.digits * 10 + code;
    }
}

// Retain each metadata descriptor across the next writer. Comparing only
// content could miss an equal-content atomic replacement.
struct Image {
    file: File,
    bytes: Vec<u8>,
    m: Value,
    log: Vec<Value>,
    history: Vec<u8>,
    messages: Vec<u8>,
}

impl Image {
    fn read(dir: &Path) -> Self {
        Self::with_tools(dir, 0)
    }

    fn with_tools(dir: &Path, tools: u64) -> Self {
        let path = dir.join(META);
        let mut file = File::options()
            .read(true)
            .custom_flags(nix::libc::O_NOFOLLOW | nix::libc::O_NONBLOCK)
            .open(&path)
            .unwrap();
        assert!(file.metadata().unwrap().is_file());
        let mut bytes = Vec::new();
        file.read_to_end(&mut bytes).unwrap();
        assert!(pin(file.metadata().unwrap()) == pin(fs::symlink_metadata(path).unwrap()));
        let m: Value = serde_json::from_slice(&bytes).unwrap();
        let info = read(&dir.join("session.json"));
        assert!(
            info["agent"] == false
                && info["id"].as_str().unwrap() == dir.file_name().unwrap().to_str().unwrap()
        );
        let log = journal(dir);
        let history = fs::read(dir.join("transcript.json")).unwrap();
        let messages = fs::read(dir.join("messages.json")).unwrap();
        assert!(
            m["transcript_sha"] == crate::session::hex(&Sha256::digest(&history))
                && m["transcript_bytes"] == history.len()
        );
        assert!(m["billing_receipt"].is_null() && m["tool_calls"] == tools && m["bash_calls"] == 0);
        assert!(m["last_billing_id"].as_str().is_some_and(|s| !s.is_empty()));
        assert!(
            !dir.join(PENDING).try_exists().unwrap()
                && !dir.join(".state/checkpoint.json").try_exists().unwrap()
        );
        Self {
            file,
            bytes,
            m,
            log,
            history,
            messages,
        }
    }

    fn goal(&self) -> u8 {
        goal(&self.m["thread_goal"])
    }

    fn replaced(&self, old: &Self) -> bool {
        pin(self.file.metadata().unwrap()) != pin(old.file.metadata().unwrap())
    }

    fn fixed(&self, old: &Self) -> bool {
        !self.replaced(old) && self.bytes == old.bytes && self.retained(old)
    }

    fn retained(&self, old: &Self) -> bool {
        self.history == old.history
            && self.messages == old.messages
            && self.log == old.log
            && [
                "generation",
                "session_id",
                "last_billing_id",
                "turn",
                "model_calls",
                "input_tokens",
                "cached_tokens",
                "cache_write_tokens",
                "output_tokens",
                "cost_known",
                "cost_usd",
                "usage_complete",
                "tool_calls",
                "bash_calls",
            ]
            .iter()
            .all(|&k| self.m[k] == old.m[k])
    }

    fn ledger(&self, pause: bool, parked: bool) {
        let expected = if parked {
            "session user model_call assistant usage interrupt result"
        } else {
            "session user model_call assistant usage"
        };
        assert!(
            self.log
                .iter()
                .map(|e| e["type"].as_str().unwrap())
                .eq(expected.split_whitespace())
        );
        let m = &self.m;
        let g = &m["thread_goal"];
        assert_eq!(
            self.goal(),
            if pause {
                3
            } else if parked {
                2
            } else {
                1
            }
        );
        let used = if pause { 0 } else { 27 };
        let output = if pause { 0 } else { 7 };
        assert!(g["tokens_used"] == used && g["estimated"] == pause);
        assert!(
            self.log[1]["recall_text"] == START
                && self.log[3]["text"] == TEXT
                && self.log[3]["partial"].is_null()
        );
        assert!(m["model_calls"] == 1 && m["turn"] == 1);
        let u = &self.log[4];
        assert!(
            u["billing_id"] == m["last_billing_id"]
                && u["cache_measured"] == true
                && u["cost_usd"].is_null()
        );
        for v in [u, m] {
            assert!(
                v["input_tokens"] == 100
                    && v["cached_tokens"] == 80
                    && v["cache_write_tokens"] == 5
                    && v["output_tokens"] == output
            );
            assert!(v["usage_complete"] == !pause && v["cost_known"] == false);
        }
        let t: Value = serde_json::from_slice(&self.history).unwrap();
        let items = t["items"].as_array().unwrap();
        assert_eq!(items.len(), 2 + usize::from(parked));
        assert!(
            items[0] == super::user(self.log[1]["text"].as_str().unwrap())
                && items[1]["role"] == "assistant"
                && items[1]["content"][0]["text"] == TEXT
        );
        if parked {
            assert!(
                self.log[6]["status"] == "interrupted" && self.log[6]["usage"]["model_calls"] == 1
            );
            assert!(
                items[2]
                    == crate::session::message(
                        crate::config::RESPONSES,
                        "developer",
                        "[harness] the user interrupted your previous turn."
                    )
            );
        }
    }
}

fn fixture(root: &Path) -> [File; 4] {
    fs::create_dir(root.join("empty-bin")).unwrap();
    let config = json!({
        "provider":"openai-responses", "api_base":BASE, "auth":"none", "model":"local",
        "stream":false, "session_titles":"off", "project_instructions":false
    });
    fs::write(root.join("config.json"), config.to_string()).unwrap();
    GATES.map(|name| {
        let gate = File::create_new(root.join(name)).unwrap();
        gate.lock().unwrap();
        gate
    })
}

fn exercise(case: u8) -> [u64; 32] {
    let peer = case & 1 != 0;
    let pause = case & 2 != 0;
    let command = if pause { PAUSE } else { CLEAR };
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let gates = fixture(root);
    let mut a = Tty::open(root, case);
    a.ready(0);
    a.draft(START);
    a.event(b'S');
    let dir = Host::NativePrint.directory(root);
    let d = &dir;
    let mut lock = Lock::new(d);
    lock.sample(d);
    let paid = Image::read(d);
    paid.ledger(pause, false);
    let shown = a.frame(busy);
    a.draft(command);
    a.send("z");
    a.frame(|v| busy(v) && composer(v) == Some("z") && !v.contains("take back"));
    a.send("\x15");
    a.frame(|v| busy(v) && v.contains("Write to the model") && !v.contains("› z"));
    assert!(Image::read(d).fixed(&paid));
    gates[0].unlock().unwrap();
    let [cancel, empty] = a.event(b'C');
    let stopped = a.event(b'I')[0];
    let received = a.event(b'D')[0];
    lock.sample(d);
    let parked = Image::read(d);
    parked.ledger(pause, true);
    assert_eq!(parked.goal(), stopped);
    assert!(parked.log.starts_with(&paid.log) && parked.messages == paid.messages);
    a.frame(|v| quiet(v) && ruler(v) == stopped);

    // A has actually dequeued the destructive command but cannot yet
    // reclaim. B can open, edit through the console and exit in this gap.
    let mut joins = 0;
    if peer {
        let mut b = Tty::open(root, case + 4);
        b.ready(stopped);
        b.draft(EDIT);
        b.ready(if pause { 5 } else { 4 });
        joins += b.join();
    }
    lock.sample(d);
    let gap = Image::read(d);
    assert_eq!(gap.goal(), if peer { stopped + 2 } else { stopped });
    let changed = gap.replaced(&parked);
    let same_generation = gap.m["generation"] == parked.m["generation"];
    assert_eq!(changed, peer);
    assert!(
        same_generation
            && gap.log.starts_with(&parked.log)
            && gap.log.len() == parked.log.len() + usize::from(peer)
    );
    if peer {
        let e = gap.log.last().unwrap();
        assert!(e["type"] == "session" && e["resumed"] == true && e["id"] == gap.log[0]["id"]);
    } else {
        assert!(gap.fixed(&parked));
    }
    assert!(gap.history == parked.history && gap.messages == parked.messages);
    for k in [
        "status",
        "token_budget",
        "tokens_used",
        "estimated",
        "elapsed_ms",
    ] {
        assert!(gap.m["thread_goal"][k] == parked.m["thread_goal"][k]);
    }
    for k in [
        "last_billing_id",
        "session_id",
        "model_calls",
        "input_tokens",
        "cached_tokens",
        "cache_write_tokens",
        "output_tokens",
        "usage_complete",
    ] {
        assert!(gap.m[k] == parked.m[k]);
    }
    gates[1].unlock().unwrap();
    let [refresh, loaded] = a.event(b'R');
    lock.sample(d);
    assert!(Image::read(d).fixed(&gap));
    gates[2].unlock().unwrap();
    let [live, frame, notice] = a.outcome("q");
    lock.sample(d);
    let delayed = Image::read(d);
    let replaced = delayed.replaced(&gap);
    let equal = delayed.bytes == gap.bytes;

    // Don't send a second command against an already damaged target just to
    // obtain a matching last row. Preserve the first verdict independently.
    let fresh = peer && live == gap.goal() && frame == live && delayed.fixed(&gap);
    let mut next = 0;
    if fresh {
        a.draft(command);
        let [owner, screen, outcome] = a.outcome("k");
        next = outcome;
        assert_eq!(owner, screen);
    }
    joins += a.join();
    assert!(Host::NativePrint.directory(root) == dir);
    let end = Image::read(d);
    let fresh_write = end.replaced(&delayed);
    let retained = delayed.retained(&gap) && end.retained(&gap) && (fresh || end.fixed(&delayed));
    [
        case.into(),
        1 + u64::from(pause),
        peer.into(),
        busy(&shown).into(),
        paid.goal().into(),
        paid.m["thread_goal"]["tokens_used"].as_u64().unwrap(),
        paid.log[4]["usage_complete"].as_bool().unwrap().into(),
        cancel.into(),
        empty.into(),
        received.into(),
        parked.goal().into(),
        gap.goal().into(),
        changed.into(),
        same_generation.into(),
        refresh.into(),
        loaded.into(),
        lock.digits,
        live.into(),
        delayed.goal().into(),
        replaced.into(),
        equal.into(),
        frame.into(),
        notice.into(),
        fresh.into(),
        end.goal().into(),
        fresh_write.into(),
        next.into(),
        end.m["model_calls"].as_u64().unwrap(),
        events(&end.log, "usage").len() as u64,
        events(&end.log, "session").len() as u64,
        retained.into(),
        joins,
    ]
}

#[test]
fn delayed_goal() {
    if let Ok(role) = env::var(CHILD) {
        worker(role.parse().unwrap());
        return;
    }
    let rows = [0, 1, 2, 3].map(exercise);
    // A failing legacy implementation must still give the coordinator all
    // four numerical comparisons. Do not publish a failed receipt as passing.
    eprintln!("delayedGoal diagnostic {rows:?}");
    for (i, r) in rows.iter().enumerate() {
        let case = i as u64;
        let peer = case & 1;
        let verb = 1 + (case >> 1);
        let parked = if verb == 1 { 2 } else { 3 };
        let target = parked + 2 * peer;
        let applied = if verb == 1 { 0 } else { 2 + 2 * peer };
        let delayed = if peer == 1 { target } else { applied };
        assert_eq!(&r[..4], &[case, verb, peer, 1]);
        let debit = if verb == 1 { [1, 27, 1] } else { [3, 0, 0] };
        assert_eq!(&r[4..7], &debit);
        assert_eq!(
            &r[7..17],
            &[1, 1, verb, parked, target, peer, 1, 1 + peer, target, 21121]
        );
        assert_eq!(
            &r[17..23],
            &[
                delayed,
                delayed,
                1 - peer,
                peer,
                delayed,
                if peer == 1 { 3 } else { verb }
            ],
            "delayed action crossed objective in case {case}"
        );
        assert_eq!(&r[23..27], &[peer, applied, peer, peer * verb]);
        assert_eq!(&r[27..], &[1, 1, 1 + peer, 1, 1 + peer]);
    }
    crate::receipts::observe("delayedGoal.json", &rows);
}

// Same one-cent reply, goal room +1 / 0 / unknown, and two controls.
const EXHAUST: u8 = 1;
const MISSING_OUTPUT: u8 = 2;
const EARLY: u8 = 3;
const CONTENDED: u8 = 4;
const STOP_ARGS: [&str; 3] = [
    "--exact",
    "agent::tool_cut::retarget::successive_stops",
    "--nocapture",
];

pub(super) fn before_debit(point: u8) {
    ARM.with_borrow_mut(|arm| {
        let Some(a) = arm else { return };
        let Some(case) = a.joined else { return };
        let cut = if case == EARLY {
            super::Reserved
        } else {
            super::Recorded
        };
        if point == cut as u8 {
            assert!(a.sent && a.phase == 0);
            a.hold(3, b'B', point, 0);
        }
    });
}

fn stop_case(case: u8) -> [u64; 21] {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let gates = fixture(root);
    let mut t = Tty::launch(root, case, STOP_ARGS);
    t.ready(0);
    t.draft(START);
    let [cut, _] = t.event(b'B');
    let early = case == EARLY;
    assert_eq!(
        cut,
        if early {
            super::Reserved as u8
        } else {
            super::Recorded as u8
        }
    );
    let blocked = case == CONTENDED;
    let missing = case == MISSING_OUTPUT;
    let tools = u64::from(!early);
    let dir = Host::NativePrint.directory(root);
    let mut lock = Lock::new(&dir);
    let image = || Image::with_tools(&dir, tools);
    lock.sample(&dir);
    let p = read(&dir.join(PENDING));
    let m = read(&dir.join(META));
    assert!(goal(&m["thread_goal"]) == 1 && m["model_calls"] == 0);
    assert!(p["generation"] == m["generation"] && p["tool_calls"] == tools);
    let tail = p["tail"].as_array().unwrap();
    assert!(tail.len() == 3 && tail[0]["content"][0]["text"] == TEXT);
    assert!(tail[1]["name"] == "update_goal" && tail[1]["call_id"] == "finish");
    assert!(tail[2]["type"] == "function_call_output" && tail[2]["call_id"] == "finish");
    let args: Value = serde_json::from_str(tail[1]["arguments"].as_str().unwrap()).unwrap();
    assert!(args == json!({"status":"complete"}));
    let preview = if early {
        assert!(tail[2]["output"] == super::MISSING);
        0
    } else {
        let g: Value = serde_json::from_str(tail[2]["output"].as_str().unwrap()).unwrap();
        goal(&g)
    };
    assert_eq!(p["usage"].get("output_tokens").is_none(), missing);
    t.frame(busy);
    for cmd in [PAUSE, CLEAR] {
        t.send(cmd);
        t.frame(|v| busy(v) && composer(v) == Some(cmd));
        t.send("\r");
    }
    t.send("z");
    t.frame(|v| busy(v) && composer(v) == Some("z") && !v.contains("take back"));
    t.send("\x15");
    t.frame(|v| busy(v) && v.contains("Write to the model"));
    assert!(read(&dir.join(PENDING)) == p && read(&dir.join(META)) == m);
    gates[3].unlock().unwrap();
    let [cancel, empty] = t.event(b'S');
    assert_eq!([cancel, empty], [1, 1]);
    lock.sample(&dir);
    let paid = image();
    let order = if early {
        "session user model_call assistant usage"
    } else {
        "session user model_call assistant tool_start tool_end usage"
    };
    assert!(
        paid.log
            .iter()
            .map(|e| e["type"].as_str().unwrap())
            .eq(order.split_whitespace())
    );
    let u = paid.log.last().unwrap();
    assert!(u["billing_id"] == p["stamp"]["id"] && u["billing_id"] == paid.m["last_billing_id"]);
    assert!(u["provider_cost_usd"] == 0.01 && u["cache_measured"] == true);
    let output: u64 = match case {
        EXHAUST => 80,
        MISSING_OUTPUT => 0,
        _ => 79,
    };
    for v in [u, &paid.m] {
        assert!(v["turn"] == 1 && v["cost_known"] == true && v["cost_usd"] == 0.01);
        assert!(
            v["input_tokens"] == 100 && v["cached_tokens"] == 80 && v["cache_write_tokens"] == 5
        );
        assert!(v["usage_complete"] == !missing && v["output_tokens"] == output);
    }
    let g = &paid.m["thread_goal"];
    let used = g["tokens_used"].as_u64().unwrap();
    assert_eq!(used, if missing { 0 } else { 20 + output });
    assert!(g["estimated"] == missing && paid.m["model_calls"] == 1);
    let history: Value = serde_json::from_slice(&paid.history).unwrap();
    assert!(history["items"].as_array().unwrap()[1..] == tail[..]);
    let committed = paid.goal();
    assert_eq!(
        committed,
        match case {
            EXHAUST => 7,
            MISSING_OUTPUT => 3,
            EARLY => 1,
            _ => 6,
        }
    );
    assert_eq!(preview, if early { 0 } else { committed });
    gates[0].unlock().unwrap();

    // Pause is held after dequeue, before reclaim. Interrupt is a separate
    // receipt; it parks Active only, never overwrites a committed ending.
    let parked = t.event(b'I')[0];
    assert_eq!(t.event(b'D'), [1, 0]);
    lock.sample(&dir);
    let before = image();
    assert_eq!(parked, if early { 2 } else { committed });
    assert_eq!(before.goal(), parked);
    let [interrupt, result] = before.log.strip_prefix(paid.log.as_slice()).unwrap() else {
        panic!("missing interrupted result")
    };
    let interrupted = interrupt["type"] == "interrupt"
        && result["type"] == "result"
        && result["status"] == "interrupted";
    assert!(interrupted && result["usage"]["model_calls"] == 1 && before.m["status"] == "idle");
    assert!(
        before.m["last_billing_id"] == u["billing_id"]
            && before.m["thread_goal"]["tokens_used"] == used
    );
    t.frame(|v| quiet(v) && ruler(v) == parked && v.contains("Interrupted"));
    if blocked {
        lock.file.try_lock().unwrap();
    }
    gates[1].unlock().unwrap();
    // A failed reclaim loops directly to the second receive, with neither
    // refresh nor another idle event. Keep the competing lease until then.
    let pause_gate = if blocked {
        0
    } else {
        let [phase, accepts] = t.event(b'R');
        assert_eq!([phase, accepts], [1, 1]);
        // Even a declined pause must no longer be eligible on the same goal.
        let [live, again] = t.event(b'I');
        assert_eq!(live, if missing { 2 } else { parked });
        assert_eq!(again, 0);
        accepts
    };
    assert_eq!(t.event(b'D'), [2, 0]);
    let first = image();
    let wrote = first.replaced(&before);
    assert!(first.retained(&before));
    assert_eq!(wrote, missing || early);
    if wrote {
        let mut expected = before.m["thread_goal"].clone();
        expected["status"] = json!("paused");
        assert!(first.m["thread_goal"] == expected);
    } else {
        assert!(first.fixed(&before));
    }
    let diagnostic = if blocked {
        "Session in use. Goal command dropped"
    } else if wrote {
        "Goal paused. Use /goal resume"
    } else {
        "This goal has ended"
    };
    t.send("q");
    t.frame(|v| {
        quiet(v) && ruler(v) == first.goal() && v.contains(diagnostic) && composer(v) == Some("q")
    });
    t.send("\x15");
    t.frame(|v| quiet(v) && v.contains("Ask anything"));
    if blocked {
        lock.file.unlock().unwrap();
    }
    lock.sample(&dir);
    gates[2].unlock().unwrap();
    let [phase, clear_gate] = t.event(b'R');
    assert_eq!([phase, clear_gate], [2, u8::from(blocked)]);
    let [second_live, again] = t.event(b'I');
    assert_eq!(again, 0);
    lock.sample(&dir);
    let second = image();
    assert_eq!(second_live, second.goal());
    assert_eq!(second_live, if blocked { 0 } else { first.goal() });
    assert!(if blocked {
        second.replaced(&first) && second.retained(&first)
    } else {
        second.fixed(&first)
    });
    let message = if blocked {
        "Goal cleared."
    } else {
        "Goal changed or no longer current"
    };
    t.frame(|v| quiet(v) && ruler(v) == second_live && v.contains(message));
    // Only an explicit, fresh, unbound idle command can now clear a survivor.
    let fresh = if second_live != 0 {
        t.draft(CLEAR);
        let [state, frame, notice] = t.outcome("k");
        assert_eq!([state, frame, notice], [0, 0, 1]);
        notice
    } else {
        0
    };
    t.join();
    lock.sample(&dir);
    assert_eq!(lock.digits, 221111);
    let end = image();
    assert!(end.goal() == 0 && end.retained(&before));
    for k in [
        "model_calls",
        "cost_usd",
        "cost_known",
        "usage_complete",
        "input_tokens",
        "cached_tokens",
        "cache_write_tokens",
        "output_tokens",
    ] {
        assert!(end.m[k] == paid.m[k] && end.m[k] == result["usage"][k]);
    }
    assert!(if blocked {
        end.fixed(&second)
    } else {
        end.replaced(&second)
    });
    [
        case.into(),
        cut.into(),
        preview.into(),
        cancel.into(),
        empty.into(),
        committed.into(),
        used,
        u["usage_complete"].as_bool().unwrap().into(),
        interrupted.into(),
        parked.into(),
        pause_gate.into(),
        first.goal().into(),
        wrote.into(),
        clear_gate.into(),
        second_live.into(),
        second.replaced(&first).into(),
        fresh.into(),
        end.goal().into(),
        events(&end.log, "usage").len() as u64,
        (end.m["cost_usd"].as_f64().unwrap() * 100.0).round() as u64,
        lock.digits,
    ]
}

#[test]
fn successive_stops() {
    if let Ok(role) = env::var(CHILD) {
        let case = role.parse::<u8>().unwrap();
        assert!(case <= CONTENDED && env::var_os("CODER_TEST_RECEIPTS").is_none());
        assert!(
            env::args_os()
                .skip(1)
                .eq(STOP_ARGS.map(std::ffi::OsString::from))
        );
        dispatch_worker(case, Some(case));
        return;
    }
    let rows = [0, EXHAUST, MISSING_OUTPUT, EARLY, CONTENDED].map(stop_case);
    crate::receipts::observe("successiveStops.json", &rows);
}
