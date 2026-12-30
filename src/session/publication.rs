//! Interrupt real task dispatch after turn commit but before result publication.

// Rust guideline compliant 2026-08-12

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

const TEST: &str = "session::publication::interrupted_before_result";
const CHILD_ARGS: [&str; 3] = ["--exact", TEST, "--nocapture"];
const CHILD: &str = "CODER_TEST_PUBLICATION_MESSAGE";
const PORT: &str = "CODER_TEST_PUBLICATION_PORT";
const FIRST: &str = "test";
const FOLLOW_UP: &str = "follow-up";
const ANSWER: &str = "answer";
const SECOND: &str = "second response";

thread_local! {
    static INTERRUPT: Cell<bool> = const { Cell::new(false) };
}

/// Stop only the armed test thread at entry to `Session::result`.
///
/// # Abort
/// The first dispatch exits its disposable process without unwinding.
pub(super) fn before_result() {
    if INTERRUPT.get() {
        process::exit(86);
    }
}

fn dispatch(message: &str) {
    assert!(
        env::args_os()
            .skip(1)
            .eq(CHILD_ARGS.map(std::ffi::OsString::from))
    );
    assert!(matches!(message, FIRST | FOLLOW_UP));
    let cli = if let Ok(port) = env::var(PORT) {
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
        ])
    } else {
        crate::Cli::try_parse_from([
            "coder",
            "--context-policy",
            "full",
            "--timeout-s",
            "15",
            "run-session",
            "task",
            "--message",
            message,
            "--json",
        ])
    }
    .unwrap();
    INTERRUPT.set(message == FIRST);
    assert_eq!(crate::dispatch(cli).unwrap(), ExitCode::SUCCESS);
    assert_eq!(message, FOLLOW_UP, "first dispatch missed the cut");
}

// Reap the child even if an assertion fails with a request outstanding.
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
    fs::read_to_string(task.join(super::files::JOURNAL))
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect()
}

fn events<'a>(log: &'a [Value], kind: &str) -> Vec<&'a Value> {
    log.iter().filter(|e| e["type"] == kind).collect()
}

fn receipt(event: &Value, turn: usize, cached: usize) {
    assert!(event["billing_id"].as_str().is_some_and(|s| !s.is_empty()));
    assert_eq!(event["turn"], turn);
    assert_eq!(event["auth"], "none");
    assert!(event["purpose"].is_null());
    assert_eq!(event["usage_complete"], true);
    assert_eq!(event["input_tokens"], 40);
    assert_eq!(event["cache_measured"], true);
    assert_eq!(event["cached_tokens"], cached);
    assert_eq!(event["cache_write_tokens"], 0);
    assert_eq!(event["output_tokens"], 2);
    assert_eq!(event["cost_known"], false);
    assert_eq!(event.get("cost_usd"), Some(&Value::Null));
}

fn totals(usage: &Value, calls: usize) {
    assert_eq!(usage["model_calls"], calls);
    assert_eq!(usage["turn"], calls);
    assert_eq!(usage["usage_complete"], true);
    assert_eq!(usage["input_tokens"], calls * 40);
    assert_eq!(usage["cached_tokens"], 8);
    assert_eq!(usage["cache_write_tokens"], 0);
    assert_eq!(usage["output_tokens"], calls * 2);
    assert_eq!(usage["cost_known"], false);
}

fn published(log: &[Value]) -> &Value {
    let results = events(log, "result");
    assert_eq!(results.len(), 1);
    let result = results[0];
    assert_eq!(log.last(), Some(result));
    assert_eq!(result["status"], "replied");
    assert_eq!(result["summary"], SECOND);
    totals(&result["usage"], 2);
    result
}

fn history(items: &Value, count: usize) -> usize {
    let items = items.as_array().unwrap();
    assert_eq!(items.len(), count);
    for (i, item) in items.iter().enumerate() {
        let (role, kind) = if i % 2 == 0 {
            ("user", "input_text")
        } else {
            ("assistant", "output_text")
        };
        let text = [FIRST, ANSWER, FOLLOW_UP, SECOND][i];
        assert_eq!(item["type"], "message");
        assert_eq!(item["role"], role);
        assert_eq!(item["content"], json!([{"type":kind,"text":text}]));
    }
    items.len()
}

fn submit(
    root: &Path,
    server: &Server,
    graph: bool,
    requests: &mut Vec<Value>,
    original: Option<&Value>,
) -> i32 {
    let resumed = original.is_some();
    let stdout = root.join("stdout");
    let mut cmd = Command::new(env::current_exe().unwrap());
    cmd.args(CHILD_ARGS)
        .current_dir(root)
        .env_clear()
        .env("HOME", root)
        .env("TMPDIR", root)
        .env("PATH", "")
        .env(CHILD, if resumed { FOLLOW_UP } else { FIRST })
        .stdin(Stdio::null())
        .stdout(fs::File::create(&stdout).unwrap());
    if graph {
        let port = server.server_addr().to_ip().unwrap().port();
        cmd.env(PORT, port.to_string());
    }
    let mut child = Process(cmd.spawn().unwrap());
    let start = Instant::now();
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
        assert_eq!(requests.len(), usize::from(resumed), "extra HTTP request");
        assert_eq!(req.method(), &tiny_http::Method::Post);
        assert_eq!(req.url(), "/responses");
        assert!(!req.headers().iter().any(|h| h.field.equiv("Authorization")));
        let body: Value = serde_json::from_reader(req.as_reader()).unwrap();
        assert_eq!(body["tools"], json!([]));
        assert_eq!(body["model"], "local");
        requests.push(body);
        let (text, cached) = if let Some(id) = original {
            // Reopen has finished, but the second call cannot have settled yet.
            let task = root.join("task");
            let meta = read(&task.join(".state/meta.json"));
            totals(&meta, 1);
            assert_eq!(&meta["last_billing_id"], id);
            let log = journal(&task);
            assert_eq!(events(&log, "usage").len(), 1);
            assert!(events(&log, "result").is_empty());
            assert!(!task.join("log/result.md").try_exists().unwrap());
            (SECOND, 0)
        } else {
            (ANSWER, 8)
        };
        let reply = json!({
            "status":"completed",
            "output":[{"type":"message","role":"assistant","content":[{"type":"output_text","text":text}]}],
            "usage":{"input_tokens":40,"input_tokens_details":{"cached_tokens":cached},"output_tokens":2}
        });
        req.respond(
            Response::from_string(reply.to_string())
                .with_header(Header::from_bytes("Content-Type", "application/json").unwrap()),
        )
        .unwrap();
    };
    assert_eq!(status.code(), Some(if resumed { 0 } else { 86 }));
    assert!(server.try_recv().unwrap().is_none());
    assert_eq!(requests.len(), 1 + usize::from(resumed));

    // Libtest may prefix the first JSON line with the test name.
    let output: Vec<Value> = fs::read_to_string(stdout)
        .unwrap()
        .lines()
        .filter_map(|line| line.find('{').map(|i| &line[i..]))
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    if resumed {
        let result = published(&output);
        if graph {
            assert_eq!(result["graph"]["exit"], "success");
            assert_eq!(result["graph"]["calls"], 1);
            assert_eq!(result["graph"]["output"], json!({"answer":SECOND}));
        }
    } else {
        assert!(events(&output, "result").is_empty());
    }
    status.code().unwrap()
}

fn exercise(graph: bool) -> ([usize; 10], Vec<Value>) {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let task = root.join("task");
    let server = Server::http("127.0.0.1:0").unwrap();
    if graph {
        fs::write(
            root.join("coder.sgl"),
            include_str!("../../benchmarks/sigil/coder.sgl"),
        )
        .unwrap();
    } else {
        fs::create_dir(&task).unwrap();
        let config = json!({
            "provider":"openai-responses", "api_base":format!("http://{}",server.server_addr()),
            "auth":"none", "model":"local", "stream":false, "workdir":".",
            "mid_turn_steering":false, "max_turns":1, "request_max_retries":0,
            "stream_max_retries":0, "unbounded_connection_retries":false
        });
        fs::write(task.join("config.json"), config.to_string()).unwrap();
    }

    let mut requests = vec![];
    let exit = submit(root, &server, graph, &mut requests, None);
    history(&requests[0]["input"], 1);
    let meta = read(&task.join(".state/meta.json"));
    totals(&meta, 1);
    assert_eq!(meta["status"], "done");
    assert!(meta["billing_receipt"].is_null());
    assert!(meta["finish_summary"].is_null());
    let id = &meta["last_billing_id"];
    let saved = read(&task.join(super::TRANSCRIPT));
    let committed = history(&saved["items"], 2);
    let cut = journal(&task);
    let charges = events(&cut, "usage");
    assert_eq!(charges.len(), 1);
    receipt(charges[0], 1, 8);
    assert_eq!(&charges[0]["billing_id"], id);
    let prior = events(&cut, "result").len();
    assert_eq!(prior, 0);
    assert!(!task.join("log/result.md").try_exists().unwrap());

    submit(root, &server, graph, &mut requests, Some(id));
    let resumed = history(&requests[1]["input"], 3);
    let key = requests[0]["prompt_cache_key"].as_str().unwrap();
    assert!(!key.is_empty());
    assert_eq!(meta["session_id"], key);
    assert_eq!(requests[1]["prompt_cache_key"], key);
    for request in &mut requests {
        request["prompt_cache_key"] = json!("SESSION");
    }
    let log = journal(&task);
    assert!(log.starts_with(&cut));
    let usage = events(&log, "usage");
    assert_eq!(usage.len(), 2);
    receipt(usage[1], 2, 0);
    assert_ne!(usage[0]["billing_id"], usage[1]["billing_id"]);
    let postings = usage.iter().filter(|e| &e["billing_id"] == id).count();
    assert_eq!(postings, 1);
    let end = read(&task.join(".state/meta.json"));
    totals(&end, 2);
    assert_eq!(end["status"], "idle");
    assert_eq!(end["last_billing_id"], usage[1]["billing_id"]);
    assert!(end["billing_receipt"].is_null());
    published(&log);
    assert!(!task.join("log/result.md").try_exists().unwrap());
    let transcript = read(&task.join(super::TRANSCRIPT));
    let items = history(&transcript["items"], 4);
    let row = [
        exit as usize,
        meta["model_calls"].as_u64().unwrap() as usize,
        committed,
        prior,
        requests.len(),
        resumed,
        postings,
        usage.len(),
        events(&log, "result").len(),
        items,
    ];
    (row, requests)
}

#[test]
fn interrupted_before_result() {
    if let Ok(message) = env::var(CHILD) {
        return dispatch(&message);
    }
    let (row, requests) = exercise(false);
    let (graph_row, graph_requests) = exercise(true);
    assert_eq!(requests, graph_requests);
    assert_eq!(row, graph_row);
    assert_eq!(row, [86, 1, 2, 0, 2, 3, 1, 2, 1, 4]);
    crate::receipts::observe("sigilPublishCut.json", &[row]);
}
