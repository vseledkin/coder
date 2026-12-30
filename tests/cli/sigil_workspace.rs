//! Compare authorized workspace turns and tool-free restarts with native Full.

// Rust guideline compliant 2026-08-12

use super::{Fixture, body, header, receipts, reply, runtime::session, text};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    collections::HashSet,
    fs,
    path::Path,
    time::{Duration, Instant},
};

const PROGRAM: &[u8] = include_bytes!("../../benchmarks/sigil/coder.sgl");
const MODEL: &str = "unpriced-local";
const WRITE: &str = "printf verified >> proof.txt";
const READ: &str = "cat proof.txt";

#[derive(Clone, Copy, Debug, PartialEq)]
enum Case {
    Ordered,
    Mixed,
    Malformed,
    Cutoff,
    Limit,
}

fn batch(case: Case) -> Value {
    let write = json!({"type":"function_call","name":"bash","call_id":"write",
        "arguments":json!({"command":WRITE}).to_string()});
    let read = json!({"type":"function_call","name":"bash","call_id":"read",
        "arguments":json!({"command":READ}).to_string()});
    let unknown =
        json!({"type":"function_call","name":"unknown","call_id":"unknown","arguments":"{}"});
    let malformed = json!({"type":"function_call","name":"bash","call_id":"bad","arguments":"{"});
    let output = match case {
        Case::Ordered => vec![write, read],
        Case::Mixed => vec![write, unknown, read],
        Case::Malformed => vec![malformed, write],
        Case::Cutoff | Case::Limit => vec![write],
    };
    let mut response = json!({"status":"completed","output":output});
    if case == Case::Cutoff {
        response["status"] = json!("incomplete");
        response["incomplete_details"] = json!({"reason":"max_output_tokens"});
        response["output"][0]["status"] = json!("incomplete");
    }
    response
}

fn launch(f: &Fixture, case: Case, graph: bool, resume: bool) -> (usize, Vec<Value>) {
    let selector = match (graph, resume) {
        (false, _) => ["--context-policy", "full"],
        (true, false) => ["--agent-program", "coder.sgl"],
        (true, true) => ["--session-program", "coder.sgl"],
    };
    let limited = case == Case::Limit && !resume;
    let mut cmd = f.cmd(&selector);
    cmd.env("TMPDIR", f.home.path());
    if limited {
        cmd.args(["--max-turns", "1"]);
    }
    cmd.args(if resume {
        ["-c", "-p", "followup"]
    } else {
        ["--allow-bash", "-p", "begin"]
    });
    let mut child = cmd.spawn().unwrap();
    let mut requests = Vec::new();
    let start = Instant::now();
    while child.try_wait().unwrap().is_none() {
        if start.elapsed() > Duration::from_secs(12) || requests.len() > 2 {
            let _ = child.kill();
            let _ = child.wait();
            panic!("unbounded workspace run: {case:?}, graph={graph}, resume={resume}");
        }
        let Some(mut req) = f.server.recv_timeout(Duration::from_millis(10)).unwrap() else {
            continue;
        };
        assert_eq!(req.method(), &tiny_http::Method::Post);
        assert_eq!(req.url(), "/responses");
        assert!(header(&req, "Authorization").is_none());
        let data = body(&mut req);
        let key = uuid::Uuid::parse_str(header(&req, "session_id").unwrap()).unwrap();
        assert_eq!(data["prompt_cache_key"], key.simple().to_string());
        assert_eq!(data["model"], MODEL);
        assert_eq!(data["stream"], false);
        assert_eq!(
            data["tools"].as_array().unwrap().len(),
            usize::from(!resume)
        );
        if !resume {
            assert_eq!(data["tools"][0]["name"], "bash");
            assert_eq!(data["tools"][0]["type"], "function");
        }
        let first = !resume && requests.is_empty();
        let mut response = if first {
            batch(case)
        } else if resume {
            text("resumed")
        } else {
            text("answered")
        };
        response["usage"] = json!({"input_tokens":40,"output_tokens":2,
            "input_tokens_details":{"cached_tokens":if first {8} else {0}}});
        requests.push(data);
        reply(req, 200, response);
    }
    let out = child.wait_with_output().unwrap();
    let exit = out.status.code().unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(
        exit,
        i32::from(limited),
        "{case:?}, graph={graph}: {stderr}"
    );
    if limited {
        assert!(out.stdout.is_empty() && stderr.contains("Reached --max-turns 1"));
    } else {
        let answer = if resume { "resumed\n" } else { "answered\n" };
        assert_eq!(out.stdout, answer.as_bytes());
    }
    assert_eq!(requests.len(), if resume || limited { 1 } else { 2 });
    assert!(f.server.try_recv().unwrap().is_none());
    (usize::try_from(exit).unwrap(), requests)
}

fn events<'a>(journal: &'a [Value], name: &str) -> Vec<&'a Value> {
    journal.iter().filter(|e| e["type"] == name).collect()
}

fn check_usage(journal: &[Value], meta: &Value, requests: &[Value]) -> usize {
    let usage = events(journal, "usage");
    assert_eq!(usage.len(), requests.len());
    assert_eq!(events(journal, "model_call").len(), requests.len());
    let mut ids = HashSet::new();
    for (i, e) in usage.iter().enumerate() {
        let id = e["billing_id"].as_str().unwrap();
        assert!(!id.is_empty() && ids.insert(id));
        assert_eq!(requests[i]["prompt_cache_key"], meta["session_id"]);
        assert_eq!(e["turn"], i + 1);
        assert_eq!(e["model"], MODEL);
        assert_eq!(e["usage_complete"], true);
        assert_eq!(e["input_tokens"], 40);
        assert_eq!(e["output_tokens"], 2);
        assert_eq!(e["cache_measured"], true);
        assert_eq!(e["cached_tokens"], if i == 0 { 8 } else { 0 });
        assert_eq!(e["cache_write_tokens"], 0);
        assert_eq!(e["cost_known"], false);
        assert!(e["cost_usd"].is_null());
    }
    assert_eq!(meta["last_billing_id"], usage.last().unwrap()["billing_id"]);
    assert!(meta["billing_receipt"].is_null());
    let results = events(journal, "result");
    for totals in [meta, &results.last().unwrap()["usage"]] {
        assert_eq!(totals["turn"], requests.len());
        assert_eq!(totals["model_calls"], requests.len());
        assert_eq!(totals["input_tokens"], 40 * requests.len());
        assert_eq!(totals["output_tokens"], 2 * requests.len());
        assert_eq!(totals["cached_tokens"], 8);
        assert_eq!(totals["cache_write_tokens"], 0);
        assert_eq!(totals["usage_complete"], true);
        assert_eq!(totals["cost_known"], false);
    }
    usage.len()
}

fn check_tools(dir: &Path, case: Case, journal: &[Value], items: &[Value]) -> usize {
    let calls = batch(case)["output"].take();
    let calls = calls.as_array().unwrap();
    let tools: Vec<_> = journal
        .iter()
        .filter(|e| matches!(e["type"].as_str(), Some("tool_start" | "tool_end")))
        .collect();
    assert_eq!(tools.len(), 2 * calls.len());
    let mut completed = 0;
    for (i, call) in calls.iter().enumerate() {
        let start = tools[2 * i];
        let end = tools[2 * i + 1];
        assert_eq!(start["type"], "tool_start");
        assert_eq!(end["type"], "tool_end");
        for event in [start, end] {
            assert_eq!(event["call_id"], call["call_id"]);
            assert_eq!(event["name"], call["name"]);
        }
        let args = if call["call_id"] == "bad" {
            "null"
        } else {
            call["arguments"].as_str().unwrap()
        };
        assert_eq!(start["args"], args);
        let mut saved = call.clone();
        saved.as_object_mut().unwrap().remove("status");
        assert_eq!(items[1 + i], saved);
        assert_eq!(
            items[1 + calls.len() + i],
            json!({"type":"function_call_output",
            "call_id":call["call_id"],"output":end["result"]})
        );
        let result = end["result"].as_str().unwrap();
        let log = dir.join(format!("log/outputs/t001_c{}.txt", i + 1));
        if end["exit_code"].is_null() {
            assert!(end["output"].is_null() && !log.try_exists().unwrap());
            match call["call_id"].as_str().unwrap() {
                "unknown" => assert_eq!(result, "unknown tool unknown"),
                "bad" => assert!(result.contains("not valid JSON")),
                "write" if case == Case::Cutoff => assert!(result.contains("not run")),
                _ => panic!("valid call did not execute"),
            }
        } else {
            completed += 1;
            assert_eq!(end["exit_code"], 0);
            assert_eq!(end["killed"], false);
            let (command, stdout) = match call["call_id"].as_str().unwrap() {
                "write" if case != Case::Cutoff => (WRITE, ""),
                "read" => (READ, "verified"),
                _ => panic!("unexpected shell execution"),
            };
            assert_eq!(end["output"], log.to_str().unwrap());
            assert_eq!(
                fs::read_to_string(log).unwrap(),
                format!("$ {command}\n{stdout}")
            );
            let duration = end["duration_s"].as_f64().unwrap();
            assert_eq!(
                result,
                format!("{stdout}\n[exit 0, {duration:.1}s]").trim_start()
            );
        }
    }
    completed
}

#[derive(Debug, PartialEq)]
struct Capture {
    requests: Vec<Value>,
    history: Vec<Value>,
    journal: Vec<Value>,
}

// Check exact replay first, then remove only per-run identity and timing.
fn normalize(items: &mut [Value], cwd: &str) {
    let prompt = &mut items[0]["content"][0]["text"];
    let raw = prompt.as_str().unwrap();
    assert!(raw.starts_with(&format!("<context>\n<environment>\ncwd: {cwd}\n")));
    assert!(raw.ends_with("</context>\n\nbegin\n"));
    let (prefix, rest) = raw.split_once("\ndate: ").unwrap();
    let (date, suffix) = rest.split_once('\n').unwrap();
    assert!(!date.is_empty());
    *prompt = json!(format!(
        "{}\ndate: DATE\n{suffix}",
        prefix.replace(cwd, "ROOT")
    ));
    for item in items {
        if item["type"] == "function_call_output"
            && let Some((body, _)) = item["output"].as_str().unwrap().rsplit_once("[exit 0, ")
        {
            item["output"] = json!(format!("{body}[exit 0]"));
        }
    }
}

fn run(case: Case, graph: bool) -> (Capture, [usize; 11]) {
    let f = Fixture::new();
    let cwd = f.home.path().canonicalize().unwrap();
    let config = json!({"provider":"openai-responses","api_base":f.base,"auth":"none",
        "model":MODEL,"stream":false,"session_titles":"off","status_line":false,
        "shell_environment_policy":{"inherit":"none","set":{"PATH":"/usr/bin:/bin"}},
        "mid_turn_steering":false,
        "request_max_retries":0,"stream_max_retries":0,"unbounded_connection_retries":false});
    fs::write(cwd.join("config.json"), config.to_string()).unwrap();
    fs::write(cwd.join("coder.sgl"), PROGRAM).unwrap();
    let proof = cwd.join("proof.txt");
    assert!(!proof.try_exists().unwrap());
    let (exit, mut requests) = launch(&f, case, graph, false);
    let first = requests.len();
    let dir = session(&f).canonicalize().unwrap();
    let read =
        |file: &str| serde_json::from_slice::<Value>(&fs::read(dir.join(file)).unwrap()).unwrap();
    let journal = || {
        fs::read_to_string(dir.join("log/journal.jsonl"))
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str::<Value>(line).unwrap())
            .collect::<Vec<_>>()
    };
    let check_files = |agent: bool| {
        assert_eq!(fs::read_dir(cwd.join("sessions")).unwrap().count(), 1);
        assert_eq!(read("session.json")["agent"], agent);
        assert!(!cwd.join("bash-grants").try_exists().unwrap());
        assert!(!dir.join(".state/pending.json").try_exists().unwrap());
        let written = proof.try_exists().unwrap();
        assert_eq!(written, case != Case::Cutoff);
        if written {
            // Append rather than truncate so replaying a write is observable.
            assert_eq!(fs::read_to_string(&proof).unwrap(), "verified");
        }
        written
    };
    let written = check_files(true);
    let prior = journal();
    let meta = read(".state/meta.json");
    let postings = check_usage(&prior, &meta, &requests);
    assert_eq!(events(&prior, "user")[0]["text"], "begin");
    let starts = events(&prior, "tool_start").len();
    let ends = events(&prior, "tool_end").len();
    let before = read("transcript.json")["items"].take();
    let before = before.as_array().unwrap();
    let completed = check_tools(&dir, case, &prior, before);
    assert_eq!(meta["bash_calls"], completed);
    assert_eq!(meta["tool_calls"], ends);
    assert_eq!(requests[0]["input"], json!([before[0]]));
    let tail = 1 + starts + ends;
    let limited = case == Case::Limit;
    assert_eq!(
        before.len(),
        tail + usize::from(case == Case::Cutoff) + usize::from(!limited)
    );
    if case == Case::Cutoff {
        assert!(before[tail].to_string().contains("max_output_tokens"));
    }
    if !limited {
        assert_eq!(before.last().unwrap()["content"][0]["text"], "answered");
        let mut next = requests[0].clone();
        next["input"] = json!(&before[..before.len() - 1]);
        assert_eq!(requests[1], next);
    }
    let status = if limited { "stopped_max_turns" } else { "done" };
    assert_eq!(meta["status"], status);
    assert_eq!(events(&prior, "result")[0]["status"], status);
    assert_eq!(events(&prior, "sigil_graph").len(), usize::from(graph));

    let (_, resumed) = launch(&f, case, graph, true);
    check_files(false);
    let offered = resumed[0]["tools"].as_array().unwrap().len();
    let mut expected = before.clone();
    if !limited {
        let answer = expected.last_mut().unwrap().as_object_mut().unwrap();
        assert_eq!(answer.remove("id"), Some(Value::Null));
    }
    let followup =
        json!({"type":"message","role":"user","content":[{"type":"input_text","text":"followup"}]});
    expected.push(followup.clone());
    assert_eq!(resumed[0]["input"], Value::Array(expected));
    requests.extend(resumed);
    let mut history = read("transcript.json")["items"].as_array().unwrap().clone();
    assert!(history.starts_with(before));
    assert_eq!(history.len(), before.len() + 2);
    assert_eq!(history[before.len()], followup);
    assert_eq!(history.last().unwrap()["content"][0]["text"], "resumed");
    let log = journal();
    assert!(log.starts_with(&prior));
    assert_eq!(events(&log, "tool_start").len(), starts);
    assert_eq!(events(&log, "tool_end").len(), ends);
    assert_eq!(events(&log, "result").len(), 2);
    assert_eq!(events(&log, "result")[1]["status"], "replied");
    assert_eq!(events(&log, "user")[1]["text"], "followup");
    let sessions = events(&log, "session");
    assert_eq!(sessions.len(), 2);
    assert_eq!(sessions[0]["id"], sessions[1]["id"]);
    assert_eq!(sessions[0]["resumed"], false);
    assert_eq!(sessions[1]["resumed"], true);
    let markers = events(&log, "sigil_graph");
    assert_eq!(markers.len(), if graph { 2 } else { 0 });
    if graph {
        let revision: String = Sha256::digest(PROGRAM)
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect();
        for marker in &markers {
            assert_eq!(marker["revision"], revision);
        }
        assert_eq!(
            markers[0]["exit"],
            if limited { "TurnLimit" } else { "success" }
        );
        assert_eq!(markers[1]["exit"], "success");
    }
    let meta = read(".state/meta.json");
    assert_eq!(meta["bash_calls"], completed);
    assert_eq!(meta["tool_calls"], ends);
    assert_eq!(
        fs::read_dir(dir.join("log/outputs")).unwrap().count(),
        completed
    );
    let total = check_usage(&log, &meta, &requests);
    let cached = usize::try_from(meta["cached_tokens"].as_u64().unwrap()).unwrap();
    let row = [
        exit,
        first,
        starts,
        ends,
        completed,
        usize::from(written),
        postings,
        offered,
        total,
        markers.len(),
        cached,
    ];

    let path = dir.join("transcript.json");
    let path = path.to_str().unwrap();
    for (i, data) in requests.iter_mut().enumerate() {
        data["prompt_cache_key"] = json!("SESSION");
        let instructions = data["instructions"].as_str().unwrap();
        assert_eq!(instructions.contains(path), i < first);
        data["instructions"] = json!(instructions.replace(path, "TRANSCRIPT"));
        normalize(data["input"].as_array_mut().unwrap(), cwd.to_str().unwrap());
    }
    normalize(&mut history, cwd.to_str().unwrap());
    let journal = log
        .iter()
        .filter(|e| e["type"] != "sigil_graph")
        .map(|e| {
            json!([
                e["type"],
                e["turn"],
                e["resumed"],
                e["text"],
                e["name"],
                e["call_id"],
                e["args"],
                e["exit_code"],
                e["status"],
                e["summary"],
                e["model"],
                e["cached_tokens"]
            ])
        })
        .collect();
    (
        Capture {
            requests,
            history,
            journal,
        },
        row,
    )
}

#[test]
fn workspace_turns() {
    let mut rows = Vec::new();
    for case in [
        Case::Ordered,
        Case::Mixed,
        Case::Malformed,
        Case::Cutoff,
        Case::Limit,
    ] {
        let (native, control) = run(case, false);
        let (graph, row) = run(case, true);
        assert_eq!(native, graph, "{case:?}");
        assert_eq!(control[..9], row[..9], "{case:?}");
        assert_eq!(control[10], row[10], "{case:?}");
        rows.push(row);
    }
    receipts::observe("sigilWorkspace.json", &rows);
}
