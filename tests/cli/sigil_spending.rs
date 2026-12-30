//! Check the same session cap before an empty-reply retry and a fresh process.

// Rust guideline compliant 2026-08-12

use super::{Fixture, body, receipts, reply, runtime::session, text};
use serde_json::{Value, json};
use std::{
    fs,
    time::{Duration, Instant},
};

const PROGRAM: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl");

#[derive(Clone, Copy, PartialEq)]
enum Host {
    Print,
    Task,
}

fn exercise(
    host: Host,
    graph: bool,
    capped: bool,
    quote: Option<u64>,
    measured: bool,
    blank: bool,
) -> (Vec<Value>, Vec<u64>) {
    let f = Fixture::new();
    let settings = json!({
        "api_base": f.base, "model": "unpriced-local", "auth": "none",
        "stream": false, "mid_turn_steering": false
    });
    let task = host == Host::Task;
    let batch = f.home.path().join("batch");
    if task {
        fs::create_dir(&batch).unwrap();
        fs::write(batch.join("task.md"), "initial").unwrap();
        let mut settings = settings;
        settings["workdir"] = json!(".");
        fs::write(batch.join("config.json"), settings.to_string()).unwrap();
    } else {
        fs::write(f.home.path().join("config.json"), settings.to_string()).unwrap();
    }
    let mut args = vec!["--timeout-s", "4", "--max-turns", "3"];
    if !graph {
        args.extend(["--context-policy", "full"]);
    }
    if capped {
        args.extend(["--max-cost-usd", "0.02"]);
    }
    if task {
        args.extend(["run-session", "batch", "--json"]);
    }
    if graph {
        args.extend([
            if task {
                "--program"
            } else {
                "--session-program"
            },
            PROGRAM,
        ]);
    }
    let mut requests = vec![];
    let mut key = None;
    let mut launch = |resume: bool| {
        let mut cmd = f.cmd(&args);
        if task {
            if resume {
                cmd.args(["--message", "followup"]);
            }
        } else if resume {
            cmd.args(["-c", "-p", "followup"]);
        } else {
            cmd.args(["-p", "initial"]);
        }
        let mut child = cmd.spawn().unwrap();
        let start = Instant::now();
        while child.try_wait().unwrap().is_none() {
            if start.elapsed() > Duration::from_secs(10) {
                let _ = child.kill();
                let _ = child.wait();
                panic!("stalled cap fixture");
            }
            let Some(mut req) = f.server.recv_timeout(Duration::from_millis(10)).unwrap() else {
                continue;
            };
            assert_eq!(req.url(), "/responses");
            let mut data = body(&mut req);
            let id = data["prompt_cache_key"].as_str().unwrap().to_owned();
            assert_eq!(*key.get_or_insert_with(|| id.clone()), id);
            data["prompt_cache_key"] = json!("SESSION");
            assert_eq!(data["tools"], json!([]));
            assert_eq!(
                data["input"].to_string().matches("followup").count(),
                usize::from(resume)
            );
            let first = requests.is_empty();
            requests.push(data);
            let mut answer = if first && blank {
                json!({"status":"completed","output":[]})
            } else {
                text("answered")
            };
            if measured || !first {
                answer["usage"] = json!({
                    "input_tokens": 40, "output_tokens": 2,
                    "input_tokens_details": {"cached_tokens": if first {8} else {0}}
                });
                if let Some(cents) = if first { quote } else { Some(1) } {
                    answer["usage"]["cost_usd"] = json!(cents as f64 / 100.0);
                }
            }
            reply(req, 200, answer);
        }
        let out = child.wait_with_output().unwrap();
        let reason = String::from_utf8_lossy(&out.stderr);
        let code = if task {
            let events = String::from_utf8(out.stdout).unwrap();
            let result: Value = serde_json::from_str(events.lines().last().unwrap()).unwrap();
            assert_eq!(result["type"], "result");
            let code = match result["status"].as_str().unwrap() {
                "done" if !resume => 0,
                "replied" if resume => 0,
                "stopped_max_cost" => 1,
                "error" if result["summary"].as_str().unwrap().contains("pricing") => 2,
                _ => panic!("Unexpected task result: {result}"),
            };
            assert_eq!(out.status.code(), Some(i32::from(code == 2)));
            code
        } else if out.status.success() {
            assert_eq!(out.stdout, b"answered\n");
            0
        } else {
            assert!(reason.contains("cost limit"), "{reason}");
            if reason.contains("pricing") { 2 } else { 1 }
        };
        (code, requests.len() as u64)
    };
    let (initial, before) = launch(false);
    let (followup, total) = launch(true);
    assert!(f.server.try_recv().unwrap().is_none());
    let dir = if task { batch } else { session(&f) };
    let meta: Value =
        serde_json::from_slice(&fs::read(dir.join(".state/meta.json")).unwrap()).unwrap();
    let log = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
    let events: Vec<Value> = log
        .lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect();
    let kind = |k: &str| events.iter().filter(|e| e["type"] == k).collect::<Vec<_>>();
    // Task.md is persisted directly, and even a denied --message publishes
    // a task result. Neither should add a user event for the rejected input.
    let users = kind("user").len() as u64 + u64::from(task);
    let results = kind("result");
    assert_eq!(results.len() as u64, if task { 2 } else { users });
    if task {
        assert_eq!(
            results[1]["status"],
            ["replied", "stopped_max_cost", "error"][followup as usize]
        );
        let published = fs::read_to_string(dir.join("log/result.md")).unwrap();
        assert_eq!(
            published,
            format!(
                "# {}\n\n{}\n",
                results[0]["status"].as_str().unwrap(),
                results[0]["summary"].as_str().unwrap()
            )
        );
    }
    assert_eq!(
        results[0]["status"],
        ["done", "stopped_max_cost", "error"][initial as usize]
    );
    assert_eq!(
        kind("sigil_graph").len() as u64,
        if graph { users } else { 0 }
    );
    assert_eq!(meta["model_calls"], total);
    let transcript = fs::read_to_string(dir.join("transcript.json")).unwrap();
    if task {
        assert_eq!(transcript.matches("initial").count(), 1);
    }
    assert_eq!(
        transcript.matches("followup").count(),
        usize::from(followup == 0)
    );
    let usage = kind("usage");
    assert_eq!(usage.len() as u64, total);
    for (i, event) in usage.iter().enumerate() {
        let counted = i > 0 || measured;
        assert_eq!(event["usage_complete"], counted);
        assert_eq!(event["cache_measured"], counted);
        assert_eq!(event["input_tokens"], if counted { 40 } else { 0 });
        assert_eq!(event["cache_write_tokens"], 0);
        assert_eq!(event["output_tokens"], if counted { 2 } else { 0 });
        assert_eq!(
            event["cached_tokens"],
            if measured && i == 0 { 8 } else { 0 }
        );
        let expected = if i == 0 { quote } else { Some(1) };
        assert_eq!(event["cost_known"], expected.is_some());
        assert_eq!(
            event["cost_usd"].as_f64(),
            expected.map(|c| c as f64 / 100.0)
        );
    }
    if followup == 0 {
        assert_eq!(results[1]["status"], "replied");
    }
    let row = vec![
        initial,
        followup,
        before,
        total - before,
        total,
        users,
        meta["cost_known"].as_bool().unwrap().into(),
        meta["usage_complete"].as_bool().unwrap().into(),
        usage[0]["cache_measured"].as_bool().unwrap().into(),
        meta["cached_tokens"].as_u64().unwrap(),
    ];
    (requests, row)
}

fn schedules(host: Host) -> Vec<Vec<u64>> {
    let mut rows = vec![];
    for (cap, quote, measured) in [
        (true, Some(2), true),
        (true, Some(3), true),
        (true, Some(1), true),
        (true, None, false),
        (true, None, true),
        (false, None, false),
    ] {
        for blank in [false, true] {
            let native = exercise(host, false, cap, quote, measured, blank);
            let graph = exercise(host, true, cap, quote, measured, blank);
            assert_eq!(native, graph);
            rows.push(graph.1);
        }
    }
    rows
}

#[test]
fn retry_and_resume() {
    receipts::observe("sigilSpending.json", &schedules(Host::Print));
}

#[test]
fn task_retry_and_resume() {
    receipts::observe("sigilTaskSpending.json", &schedules(Host::Task));
}

#[test]
fn blocked_followup_returns_to_composer() {
    use super::terminal::Terminal;
    let mut rows = vec![];
    for graph in [false, true] {
        let f = Fixture::new();
        let settings = json!({"api_base":f.base,"model":"unpriced-local","auth":"none",
            "mid_turn_steering":false,"session_titles":"off","max_cost_usd":0.02});
        fs::write(f.home.path().join("config.json"), settings.to_string()).unwrap();
        let args = if graph {
            ["--session-program", PROGRAM]
        } else {
            ["--context-policy", "full"]
        };
        let mut t = Terminal::sized(&f, &args, 32, 120);
        t.wait("Ask anything");
        t.send("initial\r");
        let req = f.request("/responses");
        t.wait("esc to interrupt");
        t.send("deferred request\r");
        t.wait("take back");
        let mut answer = text("limit reached");
        answer["usage"] = json!({"input_tokens":40,"input_tokens_details":{"cached_tokens":8},"output_tokens":2,"cost_usd":0.02});
        reply(req, 200, answer);
        t.wait_for("back in the input", "take back");
        t.wait("deferred request");
        let restored = t
            .visible()
            .lines()
            .filter(|s| s.trim_end() == "› deferred request")
            .count();
        assert_eq!(restored, 1);
        t.send("\x15");
        t.wait("Ask anything");
        t.finish();
        assert!(f.server.try_recv().unwrap().is_none());
        let dir = session(&f);
        let log = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
        let transcript = fs::read_to_string(dir.join("transcript.json")).unwrap();
        let events: Vec<Value> = log
            .lines()
            .map(|s| serde_json::from_str(s).unwrap())
            .collect();
        let count = |k: &str| events.iter().filter(|e| e["type"] == k).count();
        assert_eq!(count("sigil_graph"), usize::from(graph));
        let row = [
            count("user"),
            count("usage"),
            count("result"),
            restored,
            transcript.matches("deferred request").count(),
        ];
        assert_eq!(row, [1, 1, 1, 1, 0]);
        rows.push(row);
    }
    receipts::observe("sigilDeferred.json", &rows);
}
