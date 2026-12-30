//! Compare native and Sigil Bash cancellation across tool-free restarts.

// Rust guideline compliant 2026-08-12

use super::{
    Fixture, bash, body, design::observe, header, reply, runtime::session, terminal::Terminal, text,
};
use nix::{errno::Errno, sys::signal::kill, unistd::Pid};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    fs,
    path::Path,
    time::{Duration, Instant},
};

const PROGRAM: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl");
const MODEL: &str = "unpriced-local";
const FIRST: &str = "Start the check";
const DRAFT: &str = "Unsent follow-up";
const SECOND: &str = "Report the status";
const ANSWER: &str = "Check cancelled";
const HOLD: &str = "echo $$ >> marker; echo running-$(printf tool); exec /bin/sleep 20";
const NOTE: &str = "[harness] the user interrupted your previous turn.";
const MISSING: &str =
    "[harness] Interrupted before a result was recorded. Check side effects before retrying.";

#[derive(Clone, Copy, PartialEq)]
enum Restart {
    Terminal,
    CappedPrint,
}

fn read(dir: &Path, name: &str) -> Value {
    serde_json::from_slice(&fs::read(dir.join(name)).unwrap()).unwrap()
}

fn respond(
    mut req: tiny_http::Request,
    mut response: Value,
    cached: usize,
    cost: Option<f64>,
) -> Value {
    assert_eq!(req.url(), "/responses");
    assert_eq!(req.method(), &tiny_http::Method::Post);
    assert!(header(&req, "Authorization").is_none());
    let id = uuid::Uuid::parse_str(header(&req, "session_id").unwrap()).unwrap();
    let data = body(&mut req);
    assert_eq!(data["prompt_cache_key"], id.simple().to_string());
    assert_eq!(data["model"], MODEL);
    assert_eq!(data["stream"], false);
    response["usage"] = json!({"input_tokens":40,"output_tokens":2,
        "input_tokens_details":{"cached_tokens":cached}});
    if let Some(cost) = cost {
        response["usage"]["cost_usd"] = json!(cost);
    }
    reply(req, 200, response);
    data
}

fn cancel(t: &mut Terminal, f: &Fixture, restart: Restart) -> (usize, Value) {
    // Only the running shell can produce this cue, not the command preview.
    t.wait("running-tool");
    let marker = fs::read_to_string(f.home.path().join("marker")).unwrap();
    let pid = Pid::from_raw(marker.trim().parse().unwrap());
    let mut pending = read(&session(f), ".state/pending.json");
    if restart == Restart::CappedPrint {
        assert_eq!(pending["usage"]["cost_usd"], 0.02);
        assert_eq!(pending["tail"][2]["output"], MISSING);
        assert_eq!(pending["tail"][3]["output"], MISSING);
    }
    let stamp = pending["stamp"]["id"].take();
    assert!(stamp.as_str().is_some_and(|id| !id.is_empty()));
    t.send(&format!("{DRAFT}\r"));
    t.wait("take back");
    t.wait(DRAFT);
    kill(pid, None).unwrap();
    t.send("\x1b");
    t.wait_for("back in the input", "take back");
    t.wait("Interrupted");
    t.wait(&format!("› {DRAFT}"));
    assert_eq!(kill(pid, None), Err(Errno::ESRCH));
    let restored = t
        .visible()
        .lines()
        .filter(|line| {
            line.strip_prefix("› ")
                .is_some_and(|s| s.trim_end() == DRAFT)
        })
        .count();
    assert_eq!(restored, 1);
    t.send("\x15");
    t.wait_for("Ask anything", DRAFT);
    (restored, stamp)
}

fn journal(dir: &Path) -> Vec<Value> {
    let log = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
    assert!(!log.contains(DRAFT));
    log.lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect()
}

fn totals(meta: &Value, calls: usize, restart: Restart) {
    assert_eq!(meta["model_calls"], calls);
    assert_eq!(meta["input_tokens"], 40 * calls);
    assert_eq!(meta["output_tokens"], 2 * calls);
    assert_eq!(meta["cached_tokens"], 8);
    assert_eq!(meta["cache_write_tokens"], 0);
    assert_eq!(meta["usage_complete"], true);
    assert_eq!(meta["cost_known"], restart == Restart::CappedPrint);
    if restart == Restart::CappedPrint {
        assert_eq!(meta["cost_usd"], if calls == 1 { 0.02 } else { 0.03 });
    }
}

fn check_saved(
    dir: &Path,
    request: &Value,
    items: &[Value],
    calls: usize,
    restart: Restart,
) -> Value {
    let meta = read(dir, ".state/meta.json");
    assert_eq!(read(dir, "session.json")["agent"], calls == 1);
    assert_eq!(meta["status"], "idle");
    assert!(meta["finish_summary"].is_null());
    assert_eq!(meta["session_id"], request["prompt_cache_key"]);
    assert_eq!(meta["tool_calls"], 1);
    assert_eq!(meta["bash_calls"], 0);
    assert!(meta["billing_receipt"].is_null());
    assert!(!dir.join(".state/pending.json").try_exists().unwrap());
    totals(&meta, calls, restart);
    assert_eq!(read(dir, "transcript.json")["items"], json!(items));
    let messages = read(dir, "messages.json");
    let prompts: Vec<_> = messages
        .as_array()
        .unwrap()
        .iter()
        .map(|m| m["text"].as_str().unwrap())
        .collect();
    assert_eq!(prompts, [FIRST, SECOND][..calls]);
    meta
}

fn check_journal(log: &[Value], meta: &Value, graph: bool, resumed: bool, restart: Restart) {
    let events = |kind: &str| log.iter().filter(|e| e["type"] == kind).collect::<Vec<_>>();
    let single = |kind: &str| {
        let matches = events(kind);
        assert_eq!(matches.len(), 1, "expected one {kind}");
        matches[0]
    };
    let calls = 1 + usize::from(resumed);
    assert_eq!(single("session")["resumed"], resumed);
    assert_eq!(single("user")["text"], if resumed { SECOND } else { FIRST });
    assert_eq!(single("model_call")["turn"], calls);
    let result = single("result");
    assert_eq!(result["session"], single("session")["id"]);
    totals(&result["usage"], calls, restart);
    if resumed {
        for kind in ["interrupt", "tool_start", "tool_end"] {
            assert!(events(kind).is_empty());
        }
        let status = match restart {
            Restart::Terminal => "done",
            Restart::CappedPrint => "replied",
        };
        assert_eq!(result["status"], status);
        assert_eq!(result["summary"], ANSWER);
        assert_eq!(single("assistant")["text"], ANSWER);
    } else {
        assert_eq!(events("interrupt").len(), 1);
        assert_eq!(result["status"], "interrupted");
        let start = single("tool_start");
        let end = single("tool_end");
        for event in [start, end] {
            assert_eq!(event["name"], "bash");
            assert_eq!(event["call_id"], "edit");
        }
        assert_eq!(start["args"], bash(HOLD)["output"][0]["arguments"]);
        assert_eq!(end["result"], "bash: Interrupted");
        assert!(end["exit_code"].is_null());
    }
    let usage = single("usage");
    assert!(
        usage["billing_id"]
            .as_str()
            .is_some_and(|id| !id.is_empty())
    );
    assert_eq!(usage["billing_id"], meta["last_billing_id"]);
    assert_eq!(usage["model"], MODEL);
    assert_eq!(usage["turn"], calls);
    assert_eq!(usage["input_tokens"], 40);
    assert_eq!(usage["output_tokens"], 2);
    assert_eq!(usage["usage_complete"], true);
    assert_eq!(usage["cache_measured"], true);
    assert_eq!(usage["cached_tokens"], if resumed { 0 } else { 8 });
    assert_eq!(usage["cache_write_tokens"], 0);
    assert_eq!(usage["cost_known"], restart == Restart::CappedPrint);
    if restart == Restart::CappedPrint {
        let quote = if resumed { 0.01 } else { 0.02 };
        assert_eq!(usage["provider_cost_usd"], quote);
        assert_eq!(usage["cost_usd"], quote);
    } else {
        assert!(usage["cost_usd"].is_null());
    }
    if graph {
        let marker = single("sigil_graph");
        assert_eq!(
            marker["exit"],
            if resumed {
                "success"
            } else {
                "LoopbackFailure"
            }
        );
        assert!(marker.get("entry").is_none());
        let revision: String = Sha256::digest(fs::read(PROGRAM).unwrap())
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect();
        assert_eq!(marker["revision"], revision);
    } else {
        assert!(events("sigil_graph").is_empty());
    }
}

fn normalize(requests: &mut [Value], dir: &Path, root: &Path) {
    // Compare entire provider requests after checking each run's local identities.
    let path = dir.join("transcript.json");
    let path = path.to_str().unwrap();
    for (i, data) in requests.iter_mut().enumerate() {
        data["prompt_cache_key"] = json!("SESSION");
        let instructions = data["instructions"].as_str().unwrap();
        assert_eq!(instructions.contains(path), i == 0);
        data["instructions"] = json!(instructions.replace(path, "TRANSCRIPT"));
        let value = &mut data["input"][0]["content"][0]["text"];
        let (prefix, rest) = value.as_str().unwrap().split_once("\ndate: ").unwrap();
        let (date, suffix) = rest.split_once('\n').unwrap();
        assert!(!date.is_empty());
        let prefix = prefix.replace(root.to_str().unwrap(), "ROOT");
        *value = json!(format!("{prefix}\ndate: DATE\n{suffix}"));
    }
}

fn capped_restart(
    f: &Fixture,
    resume: &[&str],
    dir: &Path,
    before: &mut Vec<Value>,
) -> (Value, [usize; 2]) {
    // Count HTTP requests independently of the journal, including on a failed admission.
    let launch = |cap: &str, prompt: &str| {
        let mut child = f
            .cmd(resume)
            .args(["--max-cost-usd", cap, "--timeout-s", "4", "-p", prompt])
            .spawn()
            .unwrap();
        let mut sent = Vec::new();
        let start = Instant::now();
        while child.try_wait().unwrap().is_none() {
            if start.elapsed() > Duration::from_secs(10) {
                let _ = child.kill();
                let _ = child.wait();
                panic!("stalled print restart with cap {cap}");
            }
            if let Some(req) = f.server.recv_timeout(Duration::from_millis(10)).unwrap() {
                sent.push(respond(req, text(ANSWER), 0, Some(0.01)));
            }
        }
        assert!(f.server.try_recv().unwrap().is_none());
        (child.wait_with_output().unwrap(), sent)
    };
    let saved = || {
        ["transcript.json", "messages.json", ".state/meta.json"]
            .map(|file| fs::read(dir.join(file)).unwrap())
    };
    let interrupted = saved();
    assert!(!f.home.path().join("second").try_exists().unwrap());
    let (out, denied) = launch("0.02", "This input must be denied");
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("Reached cost limit of $0.02"));
    assert!(denied.is_empty());
    assert_eq!(saved(), interrupted);
    assert!(!dir.join(".state/pending.json").try_exists().unwrap());
    // Opening the session is allowed, but no user turn or graph may start.
    let log = journal(dir);
    assert!(log.starts_with(before));
    let opened = &log[before.len()..];
    assert_eq!(opened.len(), 1);
    assert_eq!(opened[0]["type"], "session");
    assert_eq!(opened[0]["resumed"], true);
    assert_eq!(opened[0]["id"], read(dir, "session.json")["id"]);
    *before = log;

    let (out, mut admitted) = launch("0.03", SECOND);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8(out.stdout).unwrap(),
        format!("{ANSWER}\n")
    );
    let sends = [denied.len(), admitted.len()];
    assert_eq!(admitted.len(), 1);
    (admitted.pop().unwrap(), sends)
}

fn run(graph: bool, restart: Restart) -> ([Value; 2], Vec<u64>) {
    let f = Fixture::new();
    let root = f.home.path().canonicalize().unwrap();
    let config = json!({"provider":"openai-responses","api_base":f.base,"auth":"none",
        "model":MODEL,"stream":false,"session_titles":"off","status_line":false,
        "project_instructions":false,"mid_turn_steering":false,"progress_updates":false,
        "projects":{(root.to_str().unwrap()):"trusted"},
        "shell_environment_policy":{"inherit":"none","set":{"PATH":"/usr/bin:/bin"}},
        "request_max_retries":0,"stream_max_retries":0,"unbounded_connection_retries":false});
    fs::write(root.join("config.json"), config.to_string()).unwrap();
    let mut args = if graph {
        vec!["--terminal-program", PROGRAM, "--allow-bash"]
    } else {
        vec!["--context-policy", "full", "--allow-bash"]
    };
    let capped = restart == Restart::CappedPrint;
    let mut response = bash(HOLD);
    if capped {
        args.extend(["--max-cost-usd", "0.02"]);
        let mut later = bash("echo ran >> second")["output"][0].take();
        later["call_id"] = json!("later");
        response["output"].as_array_mut().unwrap().push(later);
    }
    let mut t = Terminal::sized(&f, &args, 32, 120);
    t.wait("Ask anything");
    t.send(&format!("{FIRST}\r"));
    let first = respond(
        f.request("/responses"),
        response.clone(),
        8,
        capped.then_some(0.02),
    );
    let tools = first["tools"].as_array().unwrap();
    assert_eq!(tools.len(), 1);
    assert_eq!(tools[0]["type"], "function");
    assert_eq!(tools[0]["name"], "bash");
    let (restored, stamp) = cancel(&mut t, &f, restart);
    t.finish();
    assert!(f.server.try_recv().unwrap().is_none());
    let dir = session(&f).canonicalize().unwrap();
    let marker = root.join("marker");
    let written = fs::read_to_string(&marker).unwrap();
    assert_eq!(written.lines().count(), 1);
    let prompt = first["input"][0]["content"][0]["text"].as_str().unwrap();
    assert!(prompt.starts_with(&format!(
        "<context>\n<environment>\ncwd: {}\n",
        root.display()
    )));
    assert!(prompt.ends_with(&format!("</context>\n\n{FIRST}")));
    let message = |role: &str, text: &str| {
        json!({"type":"message","role":role,
        "content":[{"type":"input_text","text":text}]})
    };
    let mut items = vec![message("user", prompt)];
    assert_eq!(first["input"], json!(items));
    items.extend(response["output"].as_array().unwrap().iter().cloned());
    items
        .push(json!({"type":"function_call_output","call_id":"edit","output":"bash: Interrupted"}));
    if capped {
        items.push(json!({"type":"function_call_output","call_id":"later","output":MISSING}));
    }
    items.push(message("developer", NOTE));
    let prior = check_saved(&dir, &first, &items, 1, restart);
    assert_eq!(prior["last_billing_id"], stamp);
    let mut before = journal(&dir);
    check_journal(&before, &prior, graph, false, restart);
    if graph {
        assert!(!root.join("bash-grants").try_exists().unwrap());
    }

    let resume: &[&str] = if graph {
        &["--session-program", PROGRAM, "-c"]
    } else {
        &["--context-policy", "full", "-c", "--no-bash"]
    };
    let (second, sends) = if capped {
        let (second, counts) = capped_restart(&f, resume, &dir, &mut before);
        (second, Some(counts))
    } else {
        let mut t = Terminal::sized(&f, resume, 32, 120);
        t.wait("Ask anything");
        t.wait("Interrupted");
        assert!(!t.visible().contains(DRAFT));
        assert!(f.server.try_recv().unwrap().is_none());
        t.send(&format!("{SECOND}\r"));
        let second = respond(f.request("/responses"), text(ANSWER), 0, None);
        t.wait(ANSWER);
        t.wait_for("shortcuts", "esc to interrupt");
        t.finish();
        (second, None)
    };
    assert_eq!(second["prompt_cache_key"], first["prompt_cache_key"]);
    assert_eq!(second["tools"], json!([]));
    items.push(message("user", SECOND));
    assert_eq!(second["input"], json!(items));
    assert!(f.server.try_recv().unwrap().is_none());
    assert_eq!(fs::read_to_string(marker).unwrap(), written);
    assert_eq!(fs::read_dir(root.join("sessions")).unwrap().count(), 1);
    if graph {
        assert!(!root.join("bash-grants").try_exists().unwrap());
    }
    items.push(json!({"type":"message","role":"assistant","id":null,
        "content":[{"type":"output_text","text":ANSWER}]}));
    let meta = check_saved(&dir, &second, &items, 2, restart);
    let log = journal(&dir);
    assert!(log.starts_with(&before));
    check_journal(&log[before.len()..], &meta, graph, true, restart);
    assert_ne!(meta["last_billing_id"], stamp);
    let count = |kind: &str| log.iter().filter(|event| event["type"] == kind).count();
    let cached: usize = log
        .iter()
        .filter(|event| event["type"] == "usage")
        .map(|event| usize::try_from(event["cached_tokens"].as_u64().unwrap()).unwrap())
        .sum();
    let resumed_tools = second["tools"].as_array().unwrap().len();
    let drafts = second["input"].to_string().matches(DRAFT).count();
    let row = if let Some([denied, admitted]) = sends {
        let second_marker = root.join("second");
        let second_writes = if second_marker.try_exists().unwrap() {
            fs::read_to_string(second_marker).unwrap().lines().count()
        } else {
            0
        };
        assert_eq!(second_writes, 0);
        let recovered = second["input"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|item| item["type"] == "function_call_output")
            .count();
        vec![
            restored,
            count("tool_start"),
            count("tool_end"),
            written.lines().count(),
            second_writes,
            denied,
            admitted,
            resumed_tools,
            drafts,
            recovered,
            count("usage"),
            cached,
            count("sigil_graph"),
        ]
    } else {
        vec![
            tools.len(),
            restored,
            count("tool_start"),
            count("tool_end"),
            written.lines().count(),
            log.iter()
                .filter(|e| e["type"] == "result" && e["status"] == "interrupted")
                .count(),
            resumed_tools,
            drafts,
            count("usage"),
            cached,
            count("sigil_graph"),
        ]
    };
    let row = row.into_iter().map(|n| n as u64).collect();
    let mut requests = [first, second];
    normalize(&mut requests, &dir, &root);
    (requests, row)
}

#[test]
fn interrupt() {
    let (native, control) = run(false, Restart::Terminal);
    let (graph, row) = run(true, Restart::Terminal);
    assert_eq!(graph, native);
    assert_eq!(row[..10], control[..10]);
    observe("sigilTtyCancel.json", &[row]);
}

#[test]
fn capped() {
    let (native, control) = run(false, Restart::CappedPrint);
    let (graph, row) = run(true, Restart::CappedPrint);
    assert_eq!(graph, native);
    assert_eq!(row[..12], control[..12]);
    observe("sigilTtyCap.json", &[row]);
}
