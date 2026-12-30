//! Follow a real native Perform I/O error through the interactive console.

// Rust guideline compliant 2026-08-12

use super::{Cut, Host, META, MISSING, PENDING, Process, events, journal, read};
use crate::{control::Control, transport::Transport};
use clap::Parser;
use nix::poll::{PollFd, PollFlags, poll};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    cell::RefCell,
    env,
    fs::{self, File},
    io::{self, Read, Write},
    os::{
        fd::AsFd,
        unix::fs::{MetadataExt, OpenOptionsExt},
    },
    path::{Path, PathBuf},
    process::{Command, ExitCode, Stdio},
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    },
    time::{Duration, Instant},
};

const ARGS: [&str; 3] = [
    "--exact",
    "agent::tool_cut::returned::console_returned",
    "--nocapture",
];
const CHILD: &str = "CODER_TEST_CONSOLE_RETURNED";
const BASE: &str = "http://127.0.0.1:1";
const INPUT: &str = "/goal --budget 27 inspect the ledger";
const TEXT: &str = "ledger check begun";
const LOCK: &str = ".state/session.lock";
const OUTPUT: &str = "log/outputs";
const INTERRUPT: &str = "[harness] the user interrupted your previous turn.";

fn usage() -> Value {
    json!({
        "input_tokens":100, "output_tokens":7,
        "input_tokens_details":{"cached_tokens":80,"cache_write_tokens":5}
    })
}

fn call() -> Value {
    json!({"type":"function_call","name":"get_goal","call_id":"inspect","arguments":"{}"})
}

fn message() -> Value {
    json!({"type":"message","role":"assistant","id":null,"content":[{"type":"output_text","text":TEXT}]})
}

fn missing() -> Value {
    json!({"type":"function_call_output","call_id":"inspect","output":MISSING})
}

fn code(status: &str) -> u64 {
    match status {
        "error" => 1,
        "interrupted" => 2,
        _ => panic!("unexpected stop"),
    }
}

// Never arm via the environment alone: the exact-test child installs the
// thread-local observer on the dispatch thread. No model I/O, even on resume.
struct Arm {
    case: u64,
    next: usize,
    flag: Option<Arc<AtomicBool>>,
}

thread_local! {
    static ARM: RefCell<Option<Arm>> = const { RefCell::new(None) };
}

impl Arm {
    fn hold(&mut self, cut: usize) {
        assert_eq!(self.next, cut);
        self.next += 1;
        let gate = File::options()
            .read(true)
            .write(true)
            .open(format!("gate-{cut}"))
            .unwrap();
        eprintln!("@held-{cut}@");
        gate.lock().unwrap();
        gate.unlock().unwrap();
    }
}

pub(in crate::agent) fn reply(http: &Transport<'_>, body: &Value) -> Option<Value> {
    ARM.with_borrow_mut(|arm| {
        let arm = arm.as_mut()?;
        assert!(arm.case < 4 && arm.next == 0, "unexpected native request");
        let c = http.control.unwrap();
        assert!(c.interactive && !c.allow_bash && c.session_program.is_none());
        assert!(http.route.base == BASE && http.route.mode == "none" && http.route.key.is_none());
        assert!(
            body["model"] == "local"
                && body["stream"] == false
                && body["tools"] == json!(crate::goal::tools())
        );
        let dir = Host::NativePrint.directory(Path::new("."));
        assert!(body["input"].as_array().unwrap().len() == 1);
        assert!(body["input"] == read(&dir.join("transcript.json"))["items"]);
        assert!(body["prompt_cache_key"] == read(&dir.join(META))["session_id"]);
        assert!(!c.cancelled.load(Ordering::Relaxed));
        arm.flag = Some(c.cancelled.clone());
        arm.hold(0);
        let mut output = vec![call()];
        if arm.case >= 2 {
            output.insert(0, message());
        }
        Some(json!({"status":"completed","output":output,"usage":usage()}))
    })
}

pub(super) fn boundary(point: u8) {
    ARM.with_borrow_mut(|arm| {
        let Some(arm) = arm else { return };
        if point == Cut::Reserved as u8 {
            arm.hold(1);
        }
        if point == Cut::Started as u8 {
            // Deliberately after control.check() and the logged tool_start, never
            // before loop admission (which could break out successfully instead).
            if arm.case & 1 != 0 {
                assert!(!arm.flag.as_ref().unwrap().swap(true, Ordering::Relaxed));
            }
            arm.hold(2);
        }
        assert!(
            ![Cut::Returned as u8, Cut::Recorded as u8, Cut::Ended as u8].contains(&point),
            "a slot returned"
        );
    })
}

pub(crate) fn before_stop(error: &anyhow::Error, c: &Control, status: &str) {
    ARM.with_borrow_mut(|arm| {
        let Some(arm) = arm else { return };
        assert!(Arc::ptr_eq(arm.flag.as_ref().unwrap(), &c.cancelled));
        let fault = error.downcast_ref::<io::Error>().unwrap();
        let typed = u64::from(
            fault.kind() == io::ErrorKind::NotADirectory
                && fault.raw_os_error() == Some(nix::libc::ENOTDIR),
        );
        let cancelled = u64::from(c.cancelled.load(Ordering::Relaxed));
        let partial = u64::from(!c.partial().trim().is_empty());
        eprintln!("@stop {typed} {cancelled} {partial} {}", code(status));
        arm.hold(3);
    })
}

fn worker(case: u64) {
    assert!(
        env::args_os()
            .skip(1)
            .eq(ARGS.map(std::ffi::OsString::from))
    );
    assert!(case <= 4 && env::var_os("CODER_TEST_RECEIPTS").is_none());
    let mut args = vec![
        "coder",
        "--plain",
        "--no-bash",
        "--context-policy",
        "full",
        "--max-turns",
        "1",
    ];
    if case == 4 {
        args.push("--continue");
    }
    ARM.set(Some(Arm {
        case,
        next: 0,
        flag: None,
    }));
    assert_eq!(
        crate::dispatch(crate::Cli::try_parse_from(args).unwrap()).unwrap(),
        ExitCode::SUCCESS
    );
    assert_eq!(ARM.take().unwrap().next, if case == 4 { 0 } else { 4 });
}

struct Console {
    child: Process,
    deadline: Instant,
}

impl Console {
    fn open(root: &Path, case: u64) -> Self {
        let child = Process(
            Command::new(env::current_exe().unwrap())
                .args(ARGS)
                .current_dir(root)
                .env_clear()
                .env("HOME", root)
                .env("TMPDIR", root)
                .env("CODER_HOME", root)
                .env("PATH", root.join("empty-bin"))
                .env(CHILD, case.to_string())
                .stdin(Stdio::piped())
                .stdout(Stdio::null())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap(),
        );
        let mut c = Self {
            child,
            deadline: Instant::now() + Duration::from_secs(20),
        };
        let banner = c.until("coder> ");
        assert!(
            banner
                .lines()
                .any(|s| s.starts_with("Coder · ") && s.ends_with(" · no tools · /help"))
        );
        c
    }

    // Read through the exact final byte, including prompts without a newline.
    // Never use a quiet interval, EOF or a lock retry as a progress signal.
    fn until(&mut self, marker: &str) -> String {
        let pipe = self.child.0.stderr.as_mut().unwrap();
        let mut bytes = Vec::new();
        while !bytes.ends_with(marker.as_bytes()) {
            let ms = self
                .deadline
                .saturating_duration_since(Instant::now())
                .as_millis();
            assert!(ms > 0 && bytes.len() < 65536, "missing console barrier");
            let mut fd = [PollFd::new(pipe.as_fd(), PollFlags::POLLIN)];
            assert_eq!(poll(&mut fd, u16::try_from(ms).unwrap()).unwrap(), 1);
            let mut byte = [0];
            pipe.read_exact(&mut byte).unwrap();
            bytes.push(byte[0]);
        }
        assert!(self.child.0.try_wait().unwrap().is_none());
        String::from_utf8(bytes).unwrap()
    }

    fn send(&mut self, input: &str) {
        writeln!(self.child.0.stdin.as_mut().unwrap(), "{input}").unwrap();
    }

    fn quit(mut self) {
        // Keep stdin open through successful exit: EOF is not the cause.
        self.send("/quit");
        loop {
            if let Some(exit) = self.child.0.try_wait().unwrap() {
                assert!(exit.success());
                break;
            }
            assert!(Instant::now() < self.deadline, "quit did not return");
            std::thread::yield_now();
        }
    }
}

type Pin = (u64, u64);
fn identity(m: &fs::Metadata) -> Pin {
    (m.dev(), m.ino())
}

fn folder(path: &Path) -> Pin {
    let m = fs::symlink_metadata(path).unwrap();
    assert!(m.is_dir());
    identity(&m)
}

fn empty(path: &Path) -> Pin {
    let pin = folder(path);
    assert!(fs::read_dir(path).unwrap().next().is_none());
    pin
}

fn error_text() -> String {
    io::Error::from_raw_os_error(nix::libc::ENOTDIR).to_string()
}

// Both names are private to the new TempDir. No change to P, M, history,
// journal permissions or the session lock. Restore before stopped can save.
struct Block {
    output: PathBuf,
    backup: PathBuf,
    original: Pin,
    replacement: Pin,
}

impl Block {
    fn install(dir: &Path, original: Pin) -> Self {
        let output = dir.join(OUTPUT);
        let backup = dir.join("held-outputs");
        assert!(empty(&output) == original);
        assert!(!backup.try_exists().unwrap());
        fs::rename(&output, &backup).unwrap();
        let file = File::create_new(&output).unwrap();
        let replacement = identity(&file.metadata().unwrap());
        Self {
            output,
            backup,
            original,
            replacement,
        }
    }

    fn check(&self) {
        assert!(empty(&self.backup) == self.original);
        let m = fs::symlink_metadata(&self.output).unwrap();
        assert!(m.is_file() && m.len() == 0 && m.nlink() == 1 && identity(&m) == self.replacement);
        let error = self.output.join("t001_c1.txt").try_exists().unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::NotADirectory);
        assert_eq!(error.raw_os_error(), Some(nix::libc::ENOTDIR));
    }

    fn restore(self) {
        self.check();
        fs::remove_file(&self.output).unwrap();
        fs::rename(&self.backup, &self.output).unwrap();
        assert!(empty(&self.output) == self.original);
    }
}

fn n(v: &Value) -> u64 {
    v.as_u64().expect("missing unsigned counter")
}

fn digit(value: u64, d: u64) -> u64 {
    value.checked_mul(10).unwrap().checked_add(d).unwrap()
}

fn split(v: &Value) -> [u64; 4] {
    [
        "input_tokens",
        "cached_tokens",
        "cache_write_tokens",
        "output_tokens",
    ]
    .map(|key| n(&v[key]))
}

struct Record {
    case: u64,
    dir: PathBuf,
    dirs: [Pin; 3],
    output: Pin,
    lock: File,
    base: Value,
    user: Value,
    frozen: Value,
    prior: Value,
    log: Vec<Value>,
}

impl Record {
    fn pin(root: &Path, case: u64) -> Self {
        let dir = Host::NativePrint.directory(root);
        let dirs = [
            folder(&dir),
            folder(&dir.join(".state")),
            folder(&dir.join("log")),
        ];
        let output = empty(&dir.join(OUTPUT));
        let lock = File::options()
            .read(true)
            .custom_flags(nix::libc::O_NOFOLLOW | nix::libc::O_NONBLOCK)
            .open(dir.join(LOCK))
            .unwrap();
        let base = read(&dir.join(META));
        assert!(base["session_id"].as_str().is_some_and(|s| !s.is_empty()));
        let user = read(&dir.join("transcript.json"))["items"][0].clone();
        let prompt = user["content"][0]["text"].as_str().unwrap();
        assert!(
            prompt.starts_with("Pursue this session goal: inspect the ledger\n")
                && prompt.ends_with("Token budget: 27; remaining: 27.")
        );
        assert!(user == super::user(prompt));
        Self {
            case,
            dir,
            dirs,
            output,
            lock,
            base,
            user,
            frozen: Value::Null,
            prior: Value::Null,
            log: Vec::new(),
        }
    }

    fn lock_code(&self) -> u64 {
        let check = || {
            let d = &self.dir;
            assert!(self.dirs == [folder(d), folder(&d.join(".state")), folder(&d.join("log"))]);
            let m = fs::symlink_metadata(d.join(LOCK)).unwrap();
            assert!(m.is_file() && identity(&m) == identity(&self.lock.metadata().unwrap()));
        };
        check();
        let result = match self.lock.try_lock() {
            Ok(()) => {
                self.lock.unlock().unwrap();
                1
            }
            Err(fs::TryLockError::WouldBlock) => 2,
            Err(_) => panic!("lock probe failed"),
        };
        check();
        result
    }

    fn freeze(&mut self, p: &Value) {
        let mut tail = vec![call(), missing()];
        if self.case >= 2 {
            tail.insert(0, message());
        }
        assert!(
            p["generation"] == self.base["generation"]
                && p["tail"] == json!(tail)
                && p["usage"] == usage()
        );
        assert!(p["tool_calls"] == 0 && p["bash_calls"] == 0);
        // The route selects auth=none, but no transport attempt populates
        // Timing.auth. The captured basis must not claim an observed method.
        let b = &p["billing"];
        assert!(
            b["provider"] == crate::config::RESPONSES
                && b["model"] == "local"
                && b.get("auth") == Some(&Value::Null)
                && b["pricing"].is_null()
                && b["window"] == self.base["context_window"]
        );
        assert!(
            p["stamp"]["id"].as_str().is_some_and(|s| !s.is_empty())
                && p["stamp"]["ts"].is_number()
        );
        self.frozen = p.clone();
    }

    fn sample(
        &mut self,
        cut: u64,
        block: Option<&Block>,
        stop: [u64; 4],
        prompt: bool,
        joined: u64,
    ) -> Vec<u64> {
        let case = self.case;
        let cancel = case & 1;
        let visible = case >> 1;
        let lock = self.lock_code();
        assert_eq!(lock, if cut < 4 { 2 } else { 1 });
        assert!(
            Host::NativePrint.directory(self.dir.parent().unwrap().parent().unwrap()) == self.dir
        );
        let layout = if let Some(b) = block {
            b.check();
            2
        } else {
            assert!(empty(&self.dir.join(OUTPUT)) == self.output);
            1
        };
        let path = self.dir.join(PENDING);
        let p = path.try_exists().unwrap().then(|| read(&path));
        assert!(p.as_ref().is_none_or(Value::is_object));
        if cut == 1 {
            self.freeze(p.as_ref().unwrap());
        }
        let d = &self.dir;
        let m = read(&d.join(META));
        assert!(read(&d.join("session.json"))["agent"] == false);
        let config = read(&d.join("config.json"));
        assert!(
            config["api_base"] == BASE
                && config["auth"] == "none"
                && config["model"] == "local"
                && config["stream"] == false
        );
        assert!(
            m["session_id"] == self.base["session_id"] && m["transcript_edit_pending"] == false
        );
        let generation = n(&m["generation"])
            .checked_sub(n(&self.base["generation"]))
            .unwrap();
        let status = match m["status"].as_str().unwrap() {
            "running" => 1,
            "error" => 2,
            "idle" => 3,
            "interrupted" => 4,
            _ => panic!("unknown session status"),
        };
        let goal = &m["thread_goal"];
        assert!(goal["objective"] == "inspect the ledger" && goal["token_budget"] == 27);
        let state = match goal["status"].as_str().unwrap() {
            "active" => 1,
            "paused" => 2,
            "budget_limited" => 3,
            "usage_limited" => 4,
            _ => panic!("unexpected goal state"),
        };
        let budget = n(&goal["token_budget"]);
        let used = n(&goal["tokens_used"]);
        let estimated = goal["estimated"].as_bool().unwrap();
        let [turn, calls, tools, bash] =
            ["turn", "model_calls", "tool_calls", "bash_calls"].map(|k| n(&m[k]));
        assert_eq!([tools, bash], [0, 0]);
        let totals = split(&m);
        let x = &self.frozen["stamp"];
        let id = |v: &Value| {
            if v.is_null() {
                0
            } else if *v == x["id"] {
                1
            } else {
                2
            }
        };
        let last = id(&m["last_billing_id"]);
        let receipt = id(&m["billing_receipt"]["billing_id"]);
        let pending = p
            .as_ref()
            .map_or(0, |v| if *v == self.frozen { 1 } else { 2 });
        let current = p
            .as_ref()
            .is_some_and(|v| v["generation"] == m["generation"]);
        let checkpoint = d.join(".state/checkpoint.json").try_exists().unwrap();
        let raw = fs::read(d.join("transcript.json")).unwrap();
        let digest = m["transcript_bytes"] == raw.len()
            && m["transcript_sha"] == crate::session::hex(&Sha256::digest(&raw));
        let items = serde_json::from_slice::<Value>(&raw).unwrap()["items"].clone();
        let same = items == self.prior;
        // Digits compare entire parsed items, not just role or call ID.
        let words = [
            self.user.clone(),
            message(),
            call(),
            missing(),
            crate::session::message(crate::config::RESPONSES, "developer", INTERRUPT),
        ];
        let sequence = items.as_array().unwrap().iter().fold(0, |a, item| {
            digit(
                a,
                words
                    .iter()
                    .position(|v| v == item)
                    .map_or(6, |i| i as u64 + 1),
            )
        });
        assert!(items[0] == self.user && digest && !checkpoint && pending != 2);
        self.prior = items;
        let log = journal(d);
        assert!(log.starts_with(&self.log));
        let order = log.iter().fold(0, |a, e| {
            digit(
                a,
                match e["type"].as_str().unwrap() {
                    "session" => 1,
                    "user" => 2,
                    "model_call" => 3,
                    "assistant" => 4,
                    "tool_start" => 5,
                    "interrupt" => 6,
                    "usage" => 7,
                    "result" => 8,
                    "recovery" => 9,
                    _ => panic!("unexpected journal event"),
                },
            )
        });
        let count = |kind| events(&log, kind).len() as u64;
        let sessions = events(&log, "session");
        assert_eq!(sessions.len() as u64, 1 + joined.saturating_sub(1));
        for (i, e) in sessions.iter().enumerate() {
            assert!(
                e["resumed"] == (i != 0)
                    && e["id"].as_str().unwrap() == d.file_name().unwrap().to_str().unwrap()
            );
        }
        assert!(
            count("user") == 1
                && count("model_call") == 1
                && log[1]["recall_text"] == INPUT
                && log[1]["text"] == self.user["content"][0]["text"]
        );
        let assistants = events(&log, "assistant");
        assert_eq!(assistants.len() as u64, visible * u64::from(cut > 0));
        assert!(assistants.iter().all(|e| e["text"] == TEXT));
        let partial = assistants.iter().filter(|e| e["partial"] == true).count() as u64;
        let starts = events(&log, "tool_start");
        assert_eq!(starts.len(), usize::from(cut >= 2));
        assert!(
            starts
                .iter()
                .all(|e| e["name"] == "get_goal" && e["call_id"] == "inspect" && e["args"] == "{}")
        );
        let usage = events(&log, "usage");
        let mut linked = 0;
        let mut measured = 0;
        for e in &usage {
            if !x.is_null() && e["billing_id"] == x["id"] && e["ts"] == x["ts"] {
                linked += 1;
                measured += u64::from(
                    split(e) == [100, 80, 5, 7]
                        && e["usage_complete"] == true
                        && e["cache_measured"] == true
                        && e["cost_known"] == false
                        && e["cost_usd"].is_null()
                        && e["turn"] == 1
                        && e["request_model"] == "local"
                        && e["purpose"].is_null(),
                );
            }
        }
        let results = events(&log, "result");
        assert_eq!(results.len(), usize::from(cut >= 4));
        let (result, posted) = results.first().map_or((0, 0), |e| {
            assert!(e["summary"] == error_text());
            (
                code(e["status"].as_str().unwrap()),
                n(&e["usage"]["model_calls"]),
            )
        });
        assert_eq!(result, (1 + cancel) * u64::from(cut >= 4));
        assert_eq!(count("interrupt"), cancel * u64::from(cut >= 4));
        assert!(partial == 0 && count("recovery") <= 1);
        if cut <= 2 {
            assert!(totals == [0; 4] && last == 0 && receipt == 0 && usage.is_empty());
            assert!(
                state == 1
                    && used == 0
                    && generation == 0
                    && calls == 0
                    && turn == 0
                    && sequence == 1
            );
            assert_eq!(pending, u64::from(cut > 0));
        }
        if pending == 1 && cut <= 3 {
            assert!(current && generation == 0 && sequence == 1);
        }
        if cut == 3 {
            // Permit a repair in the native path itself. Otherwise we must
            // see the original debt *before* any console suffix writes.
            assert!(pending == 1 || (last == 1 && measured == 1));
        }
        let complete = if visible == 0 { 134 } else { 1234 };
        let settled = measured == 1
            && usage.len() == 1
            && last == 1
            && m["billing_receipt"].is_null()
            && pending == 0
            && !checkpoint
            && digest
            && calls == 1
            && turn == 1
            && totals == [100, 80, 5, 7]
            && m["usage_complete"] == true
            && m["cost_known"] == false
            && state == 3
            && used == budget
            && !estimated
            && (sequence == complete || (cancel == 1 && sequence == digit(complete, 5)));
        // Inputs and fence 0–11, saved status and meters 12–28,
        // pending and transcript 29–34, journal and settlement 35–51.
        let row: [u64; 52] = [
            case,
            cut,
            cancel,
            visible,
            lock,
            layout,
            prompt.into(),
            joined,
            stop[0],
            stop[1],
            stop[2],
            stop[3],
            generation,
            status,
            state,
            budget,
            used,
            estimated.into(),
            budget.saturating_sub(used),
            turn,
            calls,
            tools,
            bash,
            totals[0],
            totals[1],
            totals[2],
            totals[3],
            last,
            receipt,
            pending,
            current.into(),
            checkpoint.into(),
            sequence,
            digest.into(),
            same.into(),
            count("session"),
            count("user"),
            count("model_call"),
            count("assistant"),
            partial,
            count("tool_start"),
            count("tool_end"),
            count("interrupt"),
            count("usage"),
            count("recovery"),
            count("result"),
            result,
            posted,
            linked,
            measured,
            order,
            settled.into(),
        ];
        self.log = log;
        row.to_vec()
    }
}

fn exercise(case: u64, rows: &mut Vec<Vec<u64>>) {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    fs::create_dir(root.join("empty-bin")).unwrap();
    let config = json!({
        "provider":"openai-responses", "api_base":BASE, "auth":"none", "model":"local",
        "stream":false, "session_titles":"off", "project_instructions":false
    });
    fs::write(root.join("config.json"), config.to_string()).unwrap();
    // A marker announces entry; the still-locked descriptor prevents
    // progress. Each gate is acquired once and released exactly once.
    let gates: [File; 4] = std::array::from_fn(|i| {
        let gate = File::create_new(root.join(format!("gate-{i}"))).unwrap();
        gate.lock().unwrap();
        gate
    });
    let mut c = Console::open(root, case);
    c.send(INPUT);
    c.until("@held-0@");
    let mut record = Record::pin(root, case);
    rows.push(record.sample(0, None, [0; 4], false, 0));
    gates[0].unlock().unwrap();
    c.until("@held-1@");
    rows.push(record.sample(1, None, [0; 4], false, 0));
    gates[1].unlock().unwrap();
    c.until("@held-2@");
    let block = Block::install(&record.dir, record.output);
    rows.push(record.sample(2, Some(&block), [0; 4], false, 0));
    gates[2].unlock().unwrap();
    let text = c.until("@held-3@");
    let stop: [u64; 4] = text
        .lines()
        .find_map(|s| s.strip_prefix("@stop "))
        .unwrap()
        .split_whitespace()
        .map(|s| s.parse().unwrap())
        .collect::<Vec<u64>>()
        .try_into()
        .unwrap();
    assert_eq!(stop, [1, case & 1, 0, 1 + (case & 1)]);
    rows.push(record.sample(3, Some(&block), stop, false, 0));
    block.restore();
    gates[3].unlock().unwrap();
    let live = c.until("coder> ");
    let diagnostic = format!("/goal failed, {}", error_text());
    let prompt = live.lines().any(|line| line == diagnostic);
    assert!(prompt, "missing slash failure before idle");
    rows.push(record.sample(4, None, [0; 4], prompt, 0));
    c.quit();
    rows.push(record.sample(5, None, [0; 4], false, 1));
    for joined in 2..=3 {
        Console::open(root, 4).quit();
        rows.push(record.sample(joined + 4, None, [0; 4], false, joined));
    }
}

#[test]
fn console_returned() {
    if let Ok(case) = env::var(CHILD) {
        worker(case.parse().unwrap());
        return;
    }
    let mut rows = Vec::new();
    for case in 0..4 {
        exercise(case, &mut rows);
    }
    assert_eq!(rows.len(), 32);
    for (case, r) in rows.as_chunks::<8>().0.iter().enumerate() {
        for (cut, row) in r.iter().enumerate() {
            assert_eq!(&row[..2], &[case as u64, cut as u64]);
        }
        assert_eq!(r[5][34], 1);
        assert_eq!(&r[4][12..34], &r[5][12..34]);
        assert_eq!(&r[4][35..], &r[5][35..]);
        assert_eq!(&r[6][12..34], &r[7][12..34]);
        assert_eq!(&r[6][36..50], &r[7][36..50]);
        assert_eq!(r[7][50], digit(r[6][50], 1));
        assert_eq!(r[7][34], 1);
        // Check both reopens before requiring foreground settlement as well.
        // A recovered lifetime debit alone misses the paused-goal loss; a
        // matching second reopen alone could just mean stale P was deleted.
        let tail = [134, 1345, 1234, 12345][case];
        for row in [&r[6], &r[7], &r[4], &r[5]] {
            assert_eq!(
                row[51], 1,
                "lost charge or tail in case {case}: goal {} used {}, calls {}, history {}, linked {}",
                row[14], row[16], row[20], row[32], row[48]
            );
            assert_eq!(row[32], tail, "wrong transcript in case {case}");
        }
        // No second charge or new recovery work after the failed prompt.
        assert_eq!(r[4][47], 1, "result must include the original model call");
        assert_eq!(&r[5][12..34], &r[6][12..34]);
        assert_eq!(&r[5][36..50], &r[6][36..50]);
        assert_eq!(r[6][34], 1);
        assert_eq!(r[6][50], digit(r[5][50], 1));
    }
    crate::receipts::observe("consoleReturned.json", &rows);
}
