//! Interrupt one fixed shell call and reopen its task in a fresh process.

// Rust guideline compliant 2026-08-12

mod goal;
pub(crate) mod retarget;
pub(crate) mod returned;

use clap::Parser;
use serde_json::{Value, json};
use std::{
    cell::Cell,
    env, fs,
    path::Path,
    process::{self, Child, Command, ExitCode, Stdio},
    time::{Duration, Instant},
};
use tiny_http::{Header, Response, Server};

const CHILD_ARGS: [&str; 3] = [
    "--exact",
    "agent::tool_cut::interrupted_tool",
    "--nocapture",
];
const CHILD: &str = "CODER_TEST_TOOL_CUT";
const PORT: &str = "CODER_TEST_TOOL_PORT";
const PRINT: &str = "CODER_TEST_TOOL_PRINT";
const PENDING: &str = ".state/pending.json";
const META: &str = ".state/meta.json";
const MISSING: &str =
    "[harness] Interrupted before a result was recorded. Check side effects before retrying.";

thread_local! {
    static CUT: Cell<u8> = const { Cell::new(0) };
}

#[repr(u8)]
pub(crate) enum Cut {
    Reserved = 1,
    Started,
    Returned,
    Recorded,
    Ended,
    Posted,
    Merged,
    Debited,
    ReceiptCleared,
}
pub(crate) use Cut::*;

/// Arm only the disposable passive-reopen test thread, never a normal dispatch.
pub(crate) fn arm_recovery_debit() {
    assert_eq!(CUT.replace(Debited as u8), 0);
}

/// Stop only the armed test dispatch at the selected tool boundary.
///
/// # Abort
/// The disposable process exits without unwinding at the selected boundary.
pub(crate) fn boundary(point: Cut) {
    let point = point as u8;
    if CUT.get() == point {
        process::exit(80 + i32::from(point));
    }
    goal::mixed::after_boundary(point);
    returned::boundary(point);
    retarget::before_debit(point);
    super::loopback::foreground::billing_cut(point);
}

fn dispatch(cut: u8) {
    assert!(
        env::args_os()
            .skip(1)
            .eq(CHILD_ARGS.map(std::ffi::OsString::from))
    );
    assert!(cut <= Merged as u8);
    let message = if cut == 0 { "follow-up" } else { "test" };
    let cli = if let Ok(mode) = env::var(PRINT) {
        let mut args = vec![
            "coder",
            "--timeout-s",
            "15",
            "--max-turns",
            "1",
            "-p",
            message,
        ];
        if cut != 0 {
            // Only the first prompt gets a grant. Neither restart inherits it.
            args.push("--allow-bash");
            args.extend(if mode == "agent" {
                ["--agent-program", "coder.sgl"]
            } else {
                ["--context-policy", "full"]
            });
        } else {
            args.push("-c");
            args.extend(if mode != "native" {
                ["--session-program", "coder.sgl"]
            } else {
                ["--context-policy", "full"]
            });
        }
        crate::Cli::try_parse_from(args)
    } else if let Ok(port) = env::var(PORT) {
        crate::Cli::try_parse_from([
            "coder",
            "--program",
            "coder.sgl",
            "--entry",
            "Coder",
            "-p",
            message,
            "--loopback-task",
            "task",
            "--loopback-port",
            &port,
            "--loopback-turns",
            "1",
            "--loopback-tools",
        ])
    } else {
        crate::Cli::try_parse_from([
            "coder",
            "--context-policy",
            "full",
            "--timeout-s",
            "15",
            "--allow-bash",
            "run-session",
            "task",
            "--message",
            message,
            "--json",
        ])
    }
    .unwrap();
    CUT.set(cut);
    assert_eq!(crate::dispatch(cli).unwrap(), ExitCode::SUCCESS);
    assert_eq!(cut, 0, "first dispatch missed the cut");
}

// Reap even if the observer fails with a request outstanding.
struct Process(Child);

impl Drop for Process {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

fn read(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

fn journal(task: &Path) -> Vec<Value> {
    fs::read_to_string(task.join(crate::history::files::JOURNAL))
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect()
}

fn events<'a>(log: &'a [Value], kind: &str) -> Vec<&'a Value> {
    log.iter().filter(|e| e["type"] == kind).collect()
}

// A returned shell can leave this evidence even with no durable exit code.
fn effects(task: &Path) -> usize {
    let outputs = task.join("log/outputs");
    let count = fs::read_dir(&outputs).unwrap().count();
    if count > 0 {
        let raw = fs::read_to_string(outputs.join("t001_c1.txt")).unwrap();
        assert_eq!(raw, "$ printf alpha\nalpha");
    }
    count
}

fn call() -> Value {
    let args =
        json!({"command":"printf alpha","description":"Run the fixed local fixture operation"});
    json!({"type":"function_call","call_id":"a","name":"bash","arguments":args.to_string()})
}

fn user(text: &str) -> Value {
    json!({"type":"message","role":"user","content":[{"type":"input_text","text":text}]})
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Host {
    NativeTask,
    Fixture,
    NativePrint,
    GraphPrint,
    AgentPrint,
}

impl Host {
    fn print(self) -> bool {
        matches!(
            self,
            Self::NativePrint | Self::GraphPrint | Self::AgentPrint
        )
    }

    fn directory(self, root: &Path) -> std::path::PathBuf {
        if !self.print() {
            return root.join("task");
        }
        let mut dirs = fs::read_dir(root.join("sessions")).unwrap();
        let dir = dirs.next().unwrap().unwrap().path();
        assert!(dirs.next().is_none());
        dir
    }
}

fn submit(root: &Path, server: &Server, host: Host, cut: u8, recovering: bool) -> (usize, Value) {
    let mut cmd = Command::new(env::current_exe().unwrap());
    cmd.args(CHILD_ARGS)
        .current_dir(root)
        .env_clear()
        .env("HOME", root)
        .env("TMPDIR", root)
        .env("PATH", "/bin:/usr/bin")
        .env(CHILD, cut.to_string())
        .stdin(Stdio::null())
        .stdout(Stdio::null());
    if host.print() {
        cmd.env("CODER_HOME", root).env(
            PRINT,
            if host == Host::AgentPrint {
                "agent"
            } else if host == Host::GraphPrint {
                "graph"
            } else {
                "native"
            },
        );
    } else if host == Host::Fixture {
        let port = server.server_addr().to_ip().unwrap().port();
        cmd.env(PORT, port.to_string());
    }
    let mut child = Process(cmd.spawn().unwrap());
    let start = Instant::now();
    let mut request = None;
    let status = loop {
        if let Some(status) = child.0.try_wait().unwrap() {
            break status;
        }
        assert!(
            start.elapsed() < Duration::from_secs(20),
            "dispatch timeout"
        );
        let Some(mut req) = server.recv_timeout(Duration::from_millis(10)).unwrap() else {
            continue;
        };
        assert!(request.is_none(), "extra HTTP request");
        assert_eq!(req.method(), &tiny_http::Method::Post);
        assert_eq!(req.url(), "/responses");
        assert!(!req.headers().iter().any(|h| h.field.equiv("Authorization")));
        let body: Value = serde_json::from_reader(req.as_reader()).unwrap();
        assert_eq!(body["model"], "local");
        if host.print() && cut == 0 {
            assert_eq!(body["tools"], json!([]));
        } else {
            assert_eq!(body["tools"].as_array().unwrap().len(), 1);
            assert_eq!(body["tools"][0]["name"], "bash");
        }
        let (output, cached) = if cut == 0 {
            // Observe recovery before the follow-up can post its own usage.
            let task = host.directory(root);
            assert!(!task.join(PENDING).try_exists().unwrap());
            let log = journal(&task);
            let usage = events(&log, "usage");
            assert_eq!(usage.len(), 1);
            let meta = read(&task.join(META));
            assert_eq!(meta["last_billing_id"], usage[0]["billing_id"]);
            assert_eq!(meta["model_calls"], 1);
            assert_eq!(events(&log, "recovery").len(), usize::from(recovering));
            assert!(events(&log, "result").is_empty());
            assert_eq!(read(&task.join("transcript.json"))["items"], body["input"]);
            let answer = json!({
                "type":"message", "role":"assistant",
                "content":[{"type":"output_text","text":"answer"}]
            });
            (answer, 0)
        } else {
            if host.print() {
                assert_eq!(body["input"].as_array().unwrap().len(), 1);
                assert_eq!(body["input"][0]["role"], "user");
                assert!(
                    body["input"][0]["content"][0]["text"]
                        .as_str()
                        .unwrap()
                        .ends_with("</environment>\n</context>\n\ntest\n")
                );
            } else {
                assert_eq!(body["input"], json!([user("test")]));
            }
            (call(), 8)
        };
        request = Some(body);
        let reply = json!({
            "status":"completed", "output":[output],
            "usage":{"input_tokens":40,"input_tokens_details":{"cached_tokens":cached},"output_tokens":2}
        });
        req.respond(
            Response::from_string(reply.to_string())
                .with_header(Header::from_bytes("Content-Type", "application/json").unwrap()),
        )
        .unwrap();
    };
    let exit = status.code().unwrap();
    assert_eq!(exit, if cut == 0 { 0 } else { 80 + i32::from(cut) });
    assert!(server.try_recv().unwrap().is_none());
    (exit as usize, request.expect("missing HTTP request"))
}

struct Observation {
    row: [usize; 14],
    requests: [Value; 2],
    markers: usize,
}

fn exercise(host: Host, cut: u8) -> Observation {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let server = Server::http("127.0.0.1:0").unwrap();
    if matches!(host, Host::Fixture | Host::GraphPrint | Host::AgentPrint) {
        fs::write(
            root.join("coder.sgl"),
            include_str!("../../benchmarks/sigil/coder.sgl"),
        )
        .unwrap();
    }
    if host != Host::Fixture {
        let task = if host.print() {
            root.to_owned()
        } else {
            root.join("task")
        };
        fs::create_dir_all(&task).unwrap();
        let config = json!({
            "provider":"openai-responses", "api_base":format!("http://{}",server.server_addr()),
            "auth":"none", "model":"local", "stream":false, "workdir":".", "status_line":false,
            "shell_environment_policy":{"inherit":"none"}, "mid_turn_steering":false,
            "session_titles":"off", "project_instructions":false, "max_turns":1, "request_max_retries":0, "stream_max_retries":0,
            "unbounded_connection_retries":false
        });
        fs::write(task.join("config.json"), config.to_string()).unwrap();
    }

    let recovering = cut != Merged as u8;
    let (exit, first) = submit(root, &server, host, cut, false);
    let task = host.directory(root);
    let pending = read(&task.join(PENDING));
    let id = pending["stamp"]["id"].as_str().unwrap();
    assert!(!id.is_empty());
    let tail = pending["tail"].as_array().unwrap();
    assert_eq!(tail.len(), 2);
    assert_eq!(tail[0], call());
    assert_eq!(tail[1]["type"], "function_call_output");
    assert_eq!(tail[1]["call_id"], "a");
    let prior = journal(&task);
    let posted = events(&prior, "usage");
    assert_eq!(posted.len(), usize::from(cut >= Posted as u8));
    let at_cut = read(&task.join(META));
    let stale = pending["generation"] != at_cut["generation"];
    assert_eq!(stale, !recovering);
    if !posted.is_empty() {
        assert_eq!(posted[0]["billing_id"], id);
        assert_eq!(at_cut["last_billing_id"], id);
    }
    assert!(events(&prior, "result").is_empty());
    let starts = events(&prior, "tool_start");
    for event in &starts {
        assert_eq!(event["call_id"], "a");
        assert_eq!(event["name"], "bash");
        assert_eq!(event["args"], tail[0]["arguments"]);
    }
    let launched = effects(&task);

    let (_, mut resumed) = submit(root, &server, host, 0, recovering);
    assert_eq!(
        resumed["input"],
        json!([first["input"][0], tail[0], tail[1], user("follow-up")])
    );
    let history = read(&task.join("transcript.json"));
    let items = history["items"].as_array().unwrap();
    assert_eq!(items.len(), 5);
    assert_eq!(&items[..4], resumed["input"].as_array().unwrap().as_slice());
    assert_eq!(items[4]["role"], "assistant");
    assert_eq!(items[4]["content"][0]["text"], "answer");

    // Only normalize elapsed time after checking the exact recovered slot.
    let output = &mut resumed["input"][2]["output"];
    let placeholder = *output == MISSING;
    let confirmed = if let Some(seconds) = output
        .as_str()
        .unwrap()
        .strip_prefix("alpha\n[exit 0, ")
        .and_then(|s| s.strip_suffix("s]"))
    {
        let seconds = seconds.parse::<f64>().unwrap();
        assert!(seconds.is_finite() && seconds >= 0.0);
        *output = json!("alpha\n[exit 0]");
        true
    } else {
        assert!(placeholder, "unexpected tool result");
        false
    };
    let meta = read(&task.join(META));
    for field in ["tool_calls", "bash_calls"] {
        assert_eq!(pending[field], usize::from(confirmed));
        assert_eq!(meta[field], pending[field]);
    }
    assert!(meta["session_id"].as_str().is_some_and(|s| !s.is_empty()));
    assert_eq!(meta["status"], "idle");
    assert_eq!(meta["model_calls"], 2);
    assert_eq!(meta["cached_tokens"], 8);
    assert_eq!(meta["cost_known"], false);
    assert!(meta["billing_receipt"].is_null());
    assert!(!task.join(PENDING).try_exists().unwrap());
    let log = journal(&task);
    assert!(log.starts_with(&prior));
    assert_eq!(events(&log, "recovery").len(), usize::from(recovering));
    let usage = events(&log, "usage");
    assert_eq!(usage.len(), 2);
    assert_eq!(usage[0]["billing_id"], id);
    assert_eq!(usage[1]["billing_id"], meta["last_billing_id"]);
    for (event, cached) in usage.iter().zip([8, 0]) {
        assert!(event["billing_id"].as_str().is_some_and(|s| !s.is_empty()));
        assert_eq!(event["usage_complete"], true);
        assert_eq!(event["input_tokens"], 40);
        assert_eq!(event["cache_measured"], true);
        assert_eq!(event["cached_tokens"], cached);
        assert_eq!(event["cache_write_tokens"], 0);
        assert_eq!(event["output_tokens"], 2);
        assert_eq!(event["cost_known"], false);
    }
    let results = events(&log, "result");
    assert_eq!(results.len(), 1);
    let markers = events(&log, "sigil_graph");
    assert_eq!(
        markers.len(),
        usize::from(matches!(host, Host::GraphPrint | Host::AgentPrint))
    );
    if let Some(marker) = markers.first() {
        assert_eq!(marker["exit"], "success");
        assert_eq!(marker["revision"], crate::program::FULL_REVISION);
    }
    assert_eq!(results[0]["status"], "replied");
    assert_eq!(results[0]["summary"], "answer");

    // Cut and exit, pre-restart journal and effect counts, recovered slot,
    // original postings, then cumulative journal and effect counts.
    let row = [
        usize::from(cut),
        exit,
        starts.len(),
        events(&prior, "tool_end").len(),
        launched,
        usize::from(confirmed),
        usize::from(placeholder),
        usage.iter().filter(|e| e["billing_id"] == id).count(),
        events(&log, "tool_start").len(),
        events(&log, "tool_end").len(),
        effects(&task),
        posted.len(),
        usize::from(stale),
        events(&log, "recovery").len(),
    ];
    let mut requests = [first, resumed];
    let path = task.canonicalize().unwrap().join("transcript.json");
    let path = path.to_str().unwrap();
    for (index, request) in requests.iter_mut().enumerate() {
        assert_eq!(request["prompt_cache_key"], meta["session_id"]);
        request["prompt_cache_key"] = json!("SESSION");
        if host.print() {
            let text = &mut request["input"][0]["content"][0]["text"];
            let prefix = format!(
                "<context>\n<environment>\ncwd: {}\n",
                root.canonicalize().unwrap().display()
            );
            let body = text.as_str().unwrap().strip_prefix(&prefix).unwrap();
            let (system, rest) = body.split_once("\ndate: ").unwrap();
            let (date, suffix) = rest.split_once('\n').unwrap();
            assert!(!date.is_empty());
            *text = json!(format!(
                "<context>\n<environment>\ncwd: ROOT\n{system}\ndate: DATE\n{suffix}"
            ));
        }
        let instructions = request["instructions"].as_str().unwrap();
        assert_eq!(instructions.contains(path), !host.print() || index == 0);
        request["instructions"] = json!(instructions.replace(path, "TRANSCRIPT"));
    }
    Observation {
        row,
        requests,
        markers: markers.len(),
    }
}

#[test]
fn interrupted_tool() {
    if let Ok(cut) = env::var(CHILD) {
        return dispatch(cut.parse().unwrap());
    }
    let rows = [1, 2, 3, 4, 5, 6, 7].map(|cut| {
        let native = exercise(Host::NativeTask, cut);
        let graph = exercise(Host::Fixture, cut);
        assert_eq!(native.requests, graph.requests);
        assert_eq!(native.row, graph.row);
        native.row
    });
    crate::receipts::observe("sigilToolCut.json", &rows);
}

#[test]
fn tool_free_handoff() {
    let rows = [1, 2, 3, 4, 5, 6, 7].map(|cut| {
        let native = exercise(Host::NativePrint, cut);
        let graph = exercise(Host::GraphPrint, cut);
        assert_eq!(native.row, graph.row);
        assert_eq!(native.requests, graph.requests);
        let mut row = graph.row.to_vec();
        row.push(graph.requests[1]["tools"].as_array().unwrap().len());
        row.push(graph.markers);
        row
    });
    crate::receipts::observe("sigilHandoff.json", &rows);
}

#[test]
fn workspace_interruptions() {
    let rows = [1, 2, 3, 4, 5, 6, 7].map(|cut| {
        let native = exercise(Host::NativePrint, cut);
        let graph = exercise(Host::AgentPrint, cut);
        assert_eq!(native.row, graph.row);
        assert_eq!(native.requests, graph.requests);
        let mut row = graph.row.to_vec();
        row.push(graph.requests[0]["tools"].as_array().unwrap().len());
        row.push(graph.requests[1]["tools"].as_array().unwrap().len());
        row.push(graph.markers);
        row
    });
    crate::receipts::observe("sigilAgentCut.json", &rows);
}
