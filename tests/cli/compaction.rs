//! Check compaction accounting and history at real provider boundaries.

// Rust guideline compliant 2026-08-12

use super::{Fixture, body, design::observe, reply, text};
use serde_json::{Value, json};
use std::{
    fs,
    time::{Duration, Instant},
};

#[derive(Clone, Copy, Debug, PartialEq)]
enum Outcome {
    Refused,
    Unknown,
    Invalid,
    Accepted,
    Below,
    SplitStop,
    SplitDone,
    Retry,
    Failure,
    Idle,
    Resume,
    SplitUnknown,
}

fn answer(provider: &str, outcome: Outcome, main: bool) -> Value {
    use Outcome::*;
    let value = if main { "finished" } else { "checkpoint" };
    let refused = !main && matches!(outcome, Refused | Unknown | Below | Retry);
    let bad = !main && outcome == Invalid;
    let mut v = match provider {
        "openai-responses" if refused => json!({"status":"completed","output":[
            {"type":"message","role":"assistant","content":[{"type":"refusal","refusal":"no"}]}]}),
        "openai-responses" if bad => {
            json!({"status":"completed","output":[{"type":"message","content":null}]})
        }
        "openai-responses" => text(value),
        "openai-chat" => {
            json!({"choices":[{"finish_reason":if refused {"content_filter"} else if bad {"invalid"} else {"stop"},
            "message":{"role":"assistant","content":value}}]})
        }
        _ => json!({"stop_reason":if refused {"refusal"} else if bad {"invalid"} else {"end_turn"},
            "content":[{"type":"text","text":value}]}),
    };
    if main || outcome != Unknown {
        let cost = if main || matches!(outcome, Below | SplitDone | Resume | SplitUnknown) {
            0.01
        } else {
            0.02
        };
        v["usage"] =
            json!({"input_tokens":if main {42} else {18},"output_tokens":2,"cost_usd":cost});
    }
    v
}

fn seed(f: &Fixture, provider: &str, outcome: Outcome) -> Value {
    use Outcome::*;
    let dir = f.home.path().join("task");
    fs::create_dir_all(dir.join(".state")).unwrap();
    fs::write(dir.join("prompt.md"), "Answer briefly").unwrap();
    let mut config = json!({
        "api_base": f.base, "provider": provider, "model": "unpriced-local", "workdir": ".",
        "compaction": {"enabled": true, "threshold_tokens": 1000, "keep_recent_tokens": 1},
        "max_cost_usd": 0.02, "request_max_retries": 1, "parallel_tool_calls": false,
        "request_extra": {
            "temperature": 0.3, "response_format": {"type":"json_object"}, "max_tokens": 1234,
            "functions": [{"name":"example","parameters":{"type":"object"}}],
            "function_call": {"name":"example"}, "tool_choice": "required", "parallel_tool_calls": false
        }
    });
    if outcome == Idle {
        config["stream_idle_timeout_ms"] = json!(150);
        config["stream_max_retries"] = json!(0);
    }
    fs::write(dir.join("config.json"), config.to_string()).unwrap();
    let mut items = vec![
        json!({"role":"user","content":"old request"}),
        json!({"role":"assistant","content":"x".repeat(8200)}),
        json!({"role":"user","content":"latest request"}),
    ];
    let split = matches!(outcome, SplitStop | SplitDone | SplitUnknown);
    if split {
        items.push(json!({"role":"assistant","content":"tail message"}));
    }
    let original = json!({"items":items});
    fs::write(dir.join("transcript.json"), original.to_string()).unwrap();
    fs::write(
        dir.join(".state/meta.json"),
        json!({"turn":1,"model_calls":1,"cost_usd":0.0,
        "cost_known":true,"last_context_tokens":71})
        .to_string(),
    )
    .unwrap();
    original
}

fn check_options(provider: &str, data: &Value, main: bool) {
    assert!(data["functions"].is_null() && data["function_call"].is_null());
    match provider {
        "openai-responses" => assert_eq!(data["parallel_tool_calls"], !main),
        "openai-chat" => {
            assert_eq!(data["temperature"], 0.3);
            assert_eq!(data["max_tokens"], if main { 1234 } else { 16384 });
            assert_eq!(data["response_format"].is_object(), main);
            assert_eq!(data["parallel_tool_calls"].is_boolean(), main);
            assert!(data["tool_choice"].is_null());
        }
        _ => assert_eq!(
            data["tool_choice"]["disable_parallel_tool_use"] == true,
            main
        ),
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Controller {
    NativeAgent,
    NativeChat,
    Graph,
}

fn exchange(
    controller: Controller,
    f: &Fixture,
    provider: &str,
    path: &str,
    outcome: Outcome,
) -> (std::process::Output, u64, u64, usize) {
    use Outcome::*;
    let mut command = f.cmd(&[]);
    if controller == Controller::NativeAgent {
        command.arg("--allow-bash");
    }
    command.args(["--timeout-s", "6", "run-session", "task", "--json"]);
    if controller == Controller::Graph {
        command.args([
            "--program",
            concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl"),
        ]);
        if provider != "openai-responses" {
            command.args(["--program-provider", provider]);
        }
    }
    let mut child = command.spawn().unwrap();
    let start = Instant::now();
    let (mut attempts, mut mains) = (0, 0);
    let mut summaries = 0;
    let mut stalled = None;
    while child.try_wait().unwrap().is_none() {
        assert!(
            start.elapsed() < Duration::from_secs(10),
            "{provider} {outcome:?}"
        );
        let Some(mut req) = f.server.recv_timeout(Duration::from_millis(15)).unwrap() else {
            continue;
        };
        assert_eq!(req.url(), path);
        let data = body(&mut req);
        // Both main and summary requests are tool-free in the chat comparison.
        let main = !data.to_string().contains("<conversation>");
        assert_eq!(
            !data["tools"].as_array().unwrap().is_empty(),
            main && controller == Controller::NativeAgent
        );
        check_options(provider, &data, main);
        if main {
            mains += 1;
            assert_eq!(data.to_string().contains("old request"), outcome != Resume);
            assert_eq!(data.to_string().contains("checkpoint"), outcome == Resume);
            assert!(data.to_string().contains("latest request"));
        } else {
            attempts += 1;
            if outcome == Idle {
                assert!(stalled.is_none());
                let mut stream = req.into_writer();
                stream.write_all(b"HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nConnection: close\r\n\r\n").unwrap();
                stream.flush().unwrap();
                stalled = Some(stream);
                continue;
            }
            if outcome == Retry && attempts == 1 {
                reply(req, 429, json!({"error":{"code":"rate_limit_exceeded"}}));
                continue;
            }
            if outcome == Failure {
                reply(req, 400, json!({"error":{"message":"no summary"}}));
                continue;
            }
            let prompt = data.to_string();
            assert_eq!(prompt.contains("old request"), summaries == 0);
            assert_eq!(prompt.contains("latest request"), summaries != 0);
            assert!(!prompt.contains("tail message"));
            summaries += 1;
        }
        let outcome = if outcome == SplitUnknown && summaries == 2 {
            Unknown
        } else {
            outcome
        };
        reply(req, 200, answer(provider, outcome, main));
    }
    drop(stalled);
    (
        child.wait_with_output().unwrap(),
        attempts,
        mains,
        summaries,
    )
}

fn run(controller: Controller, api: u64, provider: &str, path: &str, outcome: Outcome) -> Vec<u64> {
    use Outcome::*;
    let f = Fixture::new();
    let dir = f.home.path().join("task");
    let original = seed(&f, provider, outcome);
    let (out, attempts, mains, summaries) = exchange(controller, &f, provider, path, outcome);
    let report = String::from_utf8(out.stdout).unwrap();
    let meta = f.read("task/.state/meta.json");
    let transcript = f.read("task/transcript.json");
    let journal = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
    let events: Vec<Value> = journal
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    let markers = events.iter().filter(|e| e["type"] == "sigil_graph").count();
    assert_eq!(
        markers,
        usize::from(controller == Controller::Graph),
        "{provider} {outcome:?}: {report}"
    );
    let charges = events
        .iter()
        .filter(|e| e["kind"] == "model_call" && e["purpose"] == "compaction")
        .count();
    let archives: Vec<_> = fs::read_dir(dir.join("log/outputs"))
        .unwrap()
        .flatten()
        .filter(|e| e.file_name().to_string_lossy().starts_with("compaction-"))
        .collect();
    let committed = matches!(outcome, Accepted | SplitDone | Resume);
    let resumed = matches!(outcome, Below | Failure | Resume);
    assert_eq!(
        mains,
        u64::from(resumed),
        "{provider} {outcome:?}: {report}"
    );
    // An admitted request stalled after HTTP 200. Unlike an explicit
    // rejection it has no evidence of a zero charge. A cap must stop here.
    assert_eq!(
        charges,
        summaries + usize::from(outcome == Idle),
        "{provider} {outcome:?}: {report}"
    );
    if outcome == Idle {
        assert!(meta["economics"]["summaries"].is_null());
        assert_eq!(meta["cost_known"], false);
        assert_eq!(meta["economics"]["summary_calls"], 1);
    }
    if !committed {
        let failed = events
            .iter()
            .find(|e| e["type"] == "compaction_failed")
            .unwrap();
        let expected = match outcome {
            Idle | Unknown | SplitUnknown => "Compaction cost unknown",
            Failure => "Compaction cost $0.000",
            Below => "Compaction cost $0.010",
            _ => "Compaction cost $0.020",
        };
        assert_eq!(failed["economics"], expected, "{provider} {outcome:?}");
    }
    assert_eq!(archives.len(), usize::from(committed));
    if committed {
        let archived: Value =
            serde_json::from_slice(&fs::read(archives[0].path()).unwrap()).unwrap();
        assert_eq!(archived, original);
        assert_eq!(
            transcript["items"][1],
            *original["items"].as_array().unwrap().last().unwrap()
        );
        assert_eq!(
            transcript["items"][0]
                .to_string()
                .matches("checkpoint")
                .count(),
            summaries
        );
    } else if !resumed {
        assert_eq!(transcript, original);
    }
    let status = match meta["status"].as_str().unwrap() {
        "done" => 1,
        "stopped_max_cost" => 2,
        "error" => 3,
        _ => panic!("{report}"),
    };
    assert_eq!(out.status.success(), status != 3);
    vec![
        api,
        outcome as u64,
        attempts,
        mains,
        charges as u64,
        archives.len() as u64,
        status,
        meta["turn"].as_u64().unwrap(),
        meta["model_calls"].as_u64().unwrap(),
        meta["last_context_tokens"].as_u64().unwrap(),
        u64::from(meta["cost_known"] == true),
        (meta["cost_usd"].as_f64().unwrap() * 100.).round() as u64,
    ]
}

fn summary_cases(controller: Controller) -> Vec<Vec<u64>> {
    use Outcome::*;
    let mut rows = Vec::new();
    for (api, provider, path) in [
        (0, "openai-responses", "/responses"),
        (1, "openai-chat", "/chat/completions"),
        (2, "anthropic", "/v1/messages"),
    ] {
        for outcome in [
            Refused,
            Unknown,
            Invalid,
            Accepted,
            Below,
            SplitStop,
            SplitDone,
            Retry,
            Failure,
            Idle,
            Resume,
            SplitUnknown,
        ] {
            rows.push(run(controller, api, provider, path, outcome));
        }
    }
    rows
}

#[test]
fn summary_charges_and_history() {
    observe("compaction.json", &summary_cases(Controller::NativeAgent));
}

#[test]
fn sigil_summaries() {
    let native = summary_cases(Controller::NativeChat);
    let graph = summary_cases(Controller::Graph);
    assert_eq!(graph, native);
    observe("sigilWireSummaries.json", &graph);
}

#[test]
fn unusable_main_reply_is_charged_before_resume() {
    let mut rows = Vec::new();
    for (api, provider, path) in [
        (0, "openai-responses", "/responses"),
        (1, "openai-chat", "/chat/completions"),
        (2, "anthropic", "/v1/messages"),
    ] {
        for kind in [Outcome::Refused, Outcome::Unknown, Outcome::Invalid] {
            let f = Fixture::new();
            let first = f.task(&["--provider", provider, "--model", "unpriced-local"]);
            reply(f.request(path), 200, answer(provider, kind, false));
            let _ = first.wait_with_output().unwrap();
            let task = super::runtime::session(&f);
            let file = task.join("transcript.json");
            let original = fs::read(&file).unwrap();
            let meta: Value =
                serde_json::from_slice(&fs::read(task.join(".state/meta.json")).unwrap()).unwrap();
            assert_eq!(meta["model_calls"], 1, "{provider} {kind:?}");
            let out = f
                .cmd(&[
                    "-c",
                    "--max-cost-usd",
                    "0.02",
                    "--timeout-s",
                    "2",
                    "-p",
                    "unsent",
                ])
                .output()
                .unwrap();
            let sent = f.server.try_recv().unwrap().is_some();
            assert!(!sent && !out.status.success());
            assert!(String::from_utf8_lossy(&out.stderr).contains("cost limit"));
            let changed = fs::read(&file).unwrap() != original;
            assert!(!changed);
            rows.push(vec![
                api,
                kind as u64,
                meta["model_calls"].as_u64().unwrap(),
                meta["turn"].as_u64().unwrap(),
                u64::from(meta["usage_complete"] == true),
                meta["last_context_tokens"].as_u64().unwrap(),
                u64::from(meta["cost_known"] == true),
                (meta["cost_usd"].as_f64().unwrap() * 100.).round() as u64,
                sent.into(),
                changed.into(),
            ]);
        }
    }
    observe("unusable.json", &rows);
}

// Reopen the standalone task for each pass. Inspect every real HTTP body so
// a retry, a separate summary, and a provider switch stay distinguishable.
fn requests(f: &Fixture, provider: &str, failures: &[&str]) -> Vec<bool> {
    let path = match provider {
        "openai-responses" => "/responses",
        "openai-chat" => "/chat/completions",
        "anthropic" => "/v1/messages",
        _ => unreachable!(),
    };
    let mut child = resume(f);
    let mut failures = failures.iter();
    let mut summaries = Vec::new();
    let start = Instant::now();
    while child.try_wait().unwrap().is_none() {
        assert!(start.elapsed() < Duration::from_secs(8));
        let Some(mut req) = f.server.recv_timeout(Duration::from_millis(10)).unwrap() else {
            continue;
        };
        assert_eq!(req.url(), path);
        let data = body(&mut req);
        let main = data["tools"]
            .as_array()
            .is_some_and(|tools| !tools.is_empty());
        summaries.push(!main);
        assert!(summaries.len() <= 3, "unexpected retry {summaries:?}");
        if main {
            assert!(data.to_string().contains("latest request"));
            if let Some(message) = failures.next() {
                reply(req, 400, json!({"error":{"message":message}}));
                continue;
            }
        } else {
            assert!(data.to_string().contains("old request"));
            assert!(!data.to_string().contains("latest request"));
        }
        let mut response = answer(provider, Outcome::Resume, main);
        response["usage"]["input_tokens"] = json!(9000);
        reply(req, 200, response);
    }
    let out = child.wait_with_output().unwrap();
    assert!(failures.next().is_none(), "{out:?}");
    let status = f.read("task/.state/meta.json")["status"].clone();
    assert_eq!(out.status.success(), status != "error", "{out:?}");
    summaries
}

fn checkpoint_task(f: &Fixture) -> (Value, Value) {
    let original = seed(f, "openai-responses", Outcome::Resume);
    let mut cfg = f.read("task/config.json");
    cfg["max_cost_usd"] = json!(10);
    cfg["status_line"] = json!(false);
    cfg["compaction"]["threshold_tokens"] = json!(5000);
    fs::write(f.home.path().join("task/config.json"), cfg.to_string()).unwrap();
    assert_eq!(requests(f, "openai-responses", &[]), [false]);
    let meta = f.read("task/.state/meta.json");
    assert_eq!(meta["compaction_usage"]["tokens"], 9000);
    // hashlib.sha256(json.dumps(items, ensure_ascii=False, sort_keys=True).encode())
    assert_eq!(
        meta["compaction_usage"]["prefix"],
        "5a394bb6258944f73890c9a9b7bc3b0991c81137dff65619894cfcce3cc028e3"
    );
    (original, cfg)
}

#[test]
fn usage_checkpoint_survives_key_reordering_but_not_content_or_model_changes() {
    for change in ["reorder", "edit", "model", "provider", "instructions"] {
        let f = Fixture::new();
        let (mut transcript, mut cfg) = checkpoint_task(&f);
        transcript.sort_all_objects();
        match change {
            "edit" => transcript["items"][0]["content"] = json!("edited request"),
            "model" => cfg["model"] = json!("other-model"),
            "provider" => cfg["provider"] = json!("openai-chat"),
            "instructions" => {
                fs::write(f.home.path().join("task/prompt.md"), "changed instructions").unwrap()
            }
            _ => {}
        }
        fs::write(f.home.path().join("task/config.json"), cfg.to_string()).unwrap();
        fs::write(
            f.home.path().join("task/transcript.json"),
            transcript.to_string(),
        )
        .unwrap();
        let seen = requests(&f, cfg["provider"].as_str().unwrap(), &[]);
        if change == "reorder" {
            assert_eq!(seen, [true, false]);
        } else {
            assert_eq!(seen, [false], "{change}");
        }
    }
}

#[test]
fn disabled_threshold_waits_for_the_reserved_window_edge() {
    for (window, reserve, enabled, expected) in [
        (None, 1000, false, false),
        (Some(10000), 1000, false, false),
        (Some(10000), 1001, false, true),
        (Some(10000), 1000, true, false),
        (Some(10000), 1001, true, true),
    ] {
        let f = Fixture::new();
        let (original, mut cfg) = checkpoint_task(&f);
        cfg["context_window"] = json!(window);
        cfg["compaction"] = json!({"enabled":enabled,"threshold_tokens":1,"keep_recent_tokens":1,
        "model_overrides":{"openai-responses/unpriced-local":{
            "threshold_tokens": if enabled {9000} else {1}, "reserve_tokens":reserve
        }}});
        fs::write(f.home.path().join("task/config.json"), cfg.to_string()).unwrap();
        fs::write(
            f.home.path().join("task/transcript.json"),
            original.to_string(),
        )
        .unwrap();
        let seen = requests(&f, "openai-responses", &[]);
        assert_eq!(seen.first(), Some(&expected), "{cfg}");
        let journal = fs::read_to_string(f.home.path().join("task/log/journal.jsonl")).unwrap();
        let compacted = journal
            .lines()
            .map(|l| serde_json::from_str::<Value>(l).unwrap())
            .find(|e| e["type"] == "compaction");
        if expected {
            let event = compacted.unwrap();
            assert_eq!(
                event["reason"],
                if enabled { "threshold" } else { "fallback" }
            );
            assert_eq!(event["tokens_before"], 9000);
        } else {
            assert!(compacted.is_none());
        }
    }
}

#[test]
fn invalid_compaction_settings_never_commit_a_prompt() {
    for settings in [
        json!(false),
        json!({"enabled": 1}),
        json!({"threshold_tokens": 0}),
        json!({"threshold_tokens": 1u64 << 53}),
        json!({"reserve_tokens": false}),
        json!({"keep_recent_tokens": -1}),
        json!({"model_overrides": {"unqualified": {}}}),
        json!({"model_overrides": {"provider/": {}}}),
        json!({"model_overrides": {"/model": {}}}),
        json!({"model_overrides": {"other/model": {"enabled": true}}}),
        json!({"model_overrides": {"other/model": {"threshold_tokens": 1.5}}}),
        json!({"keep_tokens": 1}),
    ] {
        let f = Fixture::new();
        let original = seed(&f, "openai-responses", Outcome::Resume);
        let meta = f.read("task/.state/meta.json");
        let mut cfg = f.read("task/config.json");
        cfg["compaction"] = settings;
        fs::write(f.home.path().join("task/config.json"), cfg.to_string()).unwrap();
        let out = f
            .cmd(&["run-session", "task", "--message", "do not save", "--json"])
            .output()
            .unwrap();
        assert!(!out.status.success(), "{cfg}");
        assert_eq!(f.read("task/transcript.json"), original);
        assert_eq!(f.read("task/.state/meta.json"), meta);
        let error = fs::read_to_string(f.home.path().join("task/.state/last_error.txt")).unwrap();
        assert!(error.contains("compaction"), "{error}");
        assert!(f.server.try_recv().unwrap().is_none());
    }
}

#[test]
fn incompatible_context_settings_leave_the_session_untouched() {
    for (window, settings, field) in [
        (json!(0), json!({}), "context_window"),
        (json!(-1), json!({}), "context_window"),
        (json!("8192"), json!({}), "context_window"),
        (json!(8192.5), json!({}), "context_window"),
        (json!(1u64 << 53), json!({}), "context_window"),
        (
            json!(8192),
            json!({"reserve_tokens":8192}),
            "reserve_tokens",
        ),
        (
            json!(8192),
            json!({"threshold_tokens":8193}),
            "threshold_tokens",
        ),
        (
            json!(8192),
            json!({"keep_recent_tokens":6144}),
            "keep_recent_tokens",
        ),
        (
            Value::Null,
            json!({"reserve_tokens":272000}),
            "reserve_tokens",
        ),
        (
            Value::Null,
            json!({"threshold_tokens":30000,"keep_recent_tokens":30000}),
            "keep_recent_tokens",
        ),
        (
            Value::Null,
            json!({"model_overrides":{"openai-responses/gpt-6.3-astra":
            {"keep_recent_tokens":255617}}}),
            "keep_recent_tokens",
        ),
    ] {
        let f = Fixture::new();
        let original = seed(&f, "openai-responses", Outcome::Resume);
        let meta = f.read("task/.state/meta.json");
        let mut cfg = f.read("task/config.json");
        cfg["model"] = json!("gpt-6.3-astra");
        cfg["context_window"] = window;
        cfg["compaction"] = settings;
        fs::write(f.home.path().join("task/config.json"), cfg.to_string()).unwrap();
        let out = f
            .cmd(&[
                "--timeout-s",
                "2",
                "run-session",
                "task",
                "--message",
                "do not save",
                "--json",
            ])
            .output()
            .unwrap();
        assert!(!out.status.success(), "{cfg}");
        let error = fs::read_to_string(f.home.path().join("task/.state/last_error.txt")).unwrap();
        assert!(error.contains(field), "{field}: {error}");
        assert_eq!(f.read("task/transcript.json"), original);
        assert_eq!(f.read("task/.state/meta.json"), meta);
        assert!(f.server.try_recv().unwrap().is_none());
    }
}

fn resume(f: &Fixture) -> std::process::Child {
    f.cmd(&[
        "--allow-bash",
        "--timeout-s",
        "5",
        "run-session",
        "task",
        "--json",
    ])
    .spawn()
    .unwrap()
}

#[test]
fn resolved_window_bounds_summary_and_zero_output_limit_is_unset() {
    for (configured, cached, expected) in [
        (Some(9000), Some(11000), 9000),
        (None, Some(11000), 11000),
        (None, None, 272000),
    ] {
        let f = Fixture::new();
        let provider = "openai-responses";
        seed(&f, provider, Outcome::Resume);
        let mut cfg = f.read("task/config.json");
        cfg["model"] = json!("gw-gpt-6-astra");
        cfg["max_output_tokens"] = json!(0);
        cfg["context_window"] = json!(configured);
        fs::write(f.home.path().join("task/config.json"), cfg.to_string()).unwrap();
        let cache = json!({"models":{
            "gw-gpt-6-astra":{"context_window":cached},
            "gpt-6-astra":{"context_window":1000}
        }});
        fs::write(f.home.path().join("models.json"), cache.to_string()).unwrap();
        let child = resume(&f);
        let mut request = f.request("/responses");
        let summary = body(&mut request);
        assert_eq!(summary["tools"], json!([]));
        // The summary input includes the 8,200-character transcript plus
        // instructions. Leave at least the 1,024-token safety margin.
        let cap = summary["max_output_tokens"].as_u64().unwrap();
        if expected == 272000 {
            assert_eq!(cap, 16384);
        } else {
            assert!((expected - 4000..expected - 3000).contains(&cap), "{cap}");
        }
        reply(request, 200, answer(provider, Outcome::Resume, false));
        let mut request = f.request("/responses");
        let main = body(&mut request);
        assert!(main.get("max_output_tokens").is_none());
        assert!(main["input"][0].to_string().contains("checkpoint"));
        // A restart before this reply must recover the compacted estimate
        // with the replacement transcript, even if the request is abandoned.
        let pending = f.read("task/.state/meta.json");
        assert_eq!(pending["transcript_edit_pending"], true);
        assert!(pending["context_estimate"].as_u64().is_some_and(|n| n > 0));
        reply(request, 200, answer(provider, Outcome::Resume, true));
        let out = super::success(child);
        let events: Vec<Value> = out
            .lines()
            .map(|line| serde_json::from_str::<Value>(line).unwrap())
            .filter(|event| {
                matches!(
                    event["type"].as_str(),
                    Some("compaction_start" | "compaction" | "model_call")
                )
            })
            .collect();
        assert_eq!(events.len(), 3);
        assert_eq!(events[0]["type"], "compaction_start");
        assert_eq!(events[1]["type"], "compaction");
        assert_eq!(
            events[1]["estimated_tokens_after"],
            pending["context_estimate"]
        );
        assert_eq!(events[2]["type"], "model_call");
        let done = f.read("task/.state/meta.json");
        assert_eq!(done["context_window"], expected);
        assert!(done["context_estimate"].is_null());
    }
}

#[test]
fn failed_overflow_summary_preserves_context_full_and_billed_usage() {
    for case in ["no-room", "rejected", "empty", "cost-limit"] {
        let f = Fixture::new();
        let original = seed(&f, "openai-responses", Outcome::Resume);
        let mut cfg = f.read("task/config.json");
        cfg["context_window"] = json!(20000);
        cfg["compaction"] = json!({"reserve_tokens": 0, "keep_recent_tokens": 1});
        if case == "no-room" {
            cfg["max_output_tokens"] = json!(128);
        }
        fs::write(f.home.path().join("task/config.json"), cfg.to_string()).unwrap();
        let child = resume(&f);
        let mut first = f.request("/responses");
        assert!(!body(&mut first)["tools"].as_array().unwrap().is_empty());
        reply(
            first,
            400,
            json!({"error":{"message":"prompt is too long"}}),
        );
        if case != "no-room" {
            let mut summary = f.request("/responses");
            assert_eq!(body(&mut summary)["tools"], json!([]));
            if case == "rejected" {
                reply(
                    summary,
                    400,
                    json!({"error":{"message":"cannot summarize"}}),
                );
            } else {
                let mut response = text("");
                let cost = if case == "cost-limit" { 0.02 } else { 0.01 };
                response["usage"] = json!({"input_tokens":18, "output_tokens":2, "cost_usd":cost});
                reply(summary, 200, response);
            }
        }
        let out = child.wait_with_output().unwrap();
        let meta = f.read("task/.state/meta.json");
        let paid = matches!(case, "empty" | "cost-limit");
        assert!(out.status.success(), "{case} {out:?}");
        if case == "cost-limit" {
            assert_eq!(meta["status"], "stopped_max_cost");
        } else {
            assert_eq!(meta["status"], "context_full");
            let summary = meta["finish_summary"].as_str().unwrap();
            assert!(
                summary.contains("20,000 tokens") && summary.contains("71 input tokens"),
                "{summary}"
            );
        }
        assert_eq!(meta["last_context_tokens"], 71);
        assert_eq!(meta["model_calls"], if paid { 2 } else { 1 });
        assert_eq!(f.read("task/transcript.json"), original);
        assert!(f.server.try_recv().unwrap().is_none());
    }
}

#[test]
fn overflow_recovery_recognizes_gateway_errors_and_stops_after_one_retry() {
    for (provider, message, repeat, throttle) in [
        (
            "openai-responses",
            "input token count exceeds the maximum",
            false,
            false,
        ),
        (
            "openai-chat",
            "exceeds the available context size",
            false,
            false,
        ),
        ("anthropic", "prompt too long", true, false),
        (
            "openai-responses",
            "rate limit: maximum context window exceeded",
            false,
            true,
        ),
        (
            "openai-responses",
            "rate_limit_exceeded: maximum context window exceeded",
            false,
            true,
        ),
        (
            "openai-chat",
            "request throttled: prompt is too long",
            false,
            true,
        ),
    ] {
        let f = Fixture::new();
        let original = seed(&f, provider, Outcome::Resume);
        let mut cfg = f.read("task/config.json");
        cfg["compaction"]["enabled"] = json!(false);
        cfg["max_cost_usd"] = json!(10);
        fs::write(f.home.path().join("task/config.json"), cfg.to_string()).unwrap();
        let failures = vec![message; if repeat { 2 } else { 1 }];
        let seen = requests(&f, provider, &failures);
        let status = f.read("task/.state/meta.json")["status"].clone();
        if throttle {
            assert_eq!(seen, [false]);
            assert_eq!(status, "error");
            assert_eq!(f.read("task/transcript.json"), original);
        } else {
            assert_eq!(seen, [false, true, false], "{provider}: {status}");
            assert_eq!(status, if repeat { "context_full" } else { "done" });
            let saved = f.read("task/transcript.json");
            assert!(saved["items"][0].to_string().contains("checkpoint"));
            assert_eq!(saved["items"][1], original["items"][2]);
        }
    }
}

#[test]
fn default_compaction_respects_model_prices_and_explicit_settings() {
    let mut rows = Vec::new();
    let cases = [
        ("claude-haiku-5-5", 83_616, Value::Null),
        ("gemini-2.5-pro", 183_616, Value::Null),
        ("grok-4.7", 183_616, Value::Null),
        ("minimax-m3", 495_616, Value::Null),
        ("gpt-6.3-astra", 255_616, Value::Null),
        ("gpt-6.1-terra", 255_616, Value::Null),
        ("gpt-6-astra", 255_616, Value::Null),
        ("claude-opus-4-8", 983_616, Value::Null),
        ("gpt-6.3-astra", 1_033_616, json!({"enabled":false})),
        (
            "gpt-6.3-astra",
            450_000,
            json!({"enabled":true,"threshold_tokens":450_000}),
        ),
        (
            "gpt-6.3-astra",
            264_000,
            json!({"model_overrides":{"openai-responses/gpt-6.3-astra":{"reserve_tokens":8000}}}),
        ),
    ];
    for (index, (model, limit, settings)) in cases.into_iter().enumerate() {
        for used in [limit, limit + 1] {
            let f = Fixture::new();
            let mut original = seed(&f, "openai-responses", Outcome::Resume);
            let mut cfg = f.read("task/config.json");
            cfg["max_cost_usd"] = json!(100);
            cfg["model"] = json!(model);
            cfg["status_line"] = json!(false);
            if settings.is_null() {
                cfg.as_object_mut().unwrap().remove("compaction");
            } else {
                cfg["compaction"] = settings.clone();
            }
            // Keep a complete recent turn with the default 20k retention.
            original["items"][2]["content"] =
                json!(format!("latest request {}", "x".repeat(81_000)));
            let task = f.home.path().join("task");
            fs::write(task.join("config.json"), cfg.to_string()).unwrap();
            fs::write(task.join("transcript.json"), original.to_string()).unwrap();
            let first = resume(&f);
            let req = f.request("/responses");
            let mut response = answer("openai-responses", Outcome::Resume, true);
            response["usage"]["input_tokens"] = json!(used);
            reply(req, 200, response);
            super::success(first);
            fs::write(task.join("transcript.json"), original.to_string()).unwrap();
            let seen = requests(&f, "openai-responses", &[]);
            assert_eq!(
                seen.first(),
                Some(&(used > limit)),
                "{model} {used} {settings}"
            );
            rows.push(vec![index as u64, used, seen[0].into()]);
        }
    }
    observe("priceCompaction.json", &rows);
}

#[test]
fn oversized_history_uses_bounded_summary_requests() {
    let f = Fixture::new();
    let mut original = seed(&f, "openai-responses", Outcome::Resume);
    let mut cfg = f.read("task/config.json");
    cfg["model"] = json!("gpt-6.3-astra");
    cfg["max_cost_usd"] = json!(100);
    cfg.as_object_mut().unwrap().remove("compaction");
    original["items"][1]["content"] = json!("x".repeat(1_120_000));
    original["items"][2]["content"] = json!(format!("latest request {}", "y".repeat(81_000)));
    let task = f.home.path().join("task");
    fs::write(task.join("config.json"), cfg.to_string()).unwrap();
    fs::write(task.join("transcript.json"), original.to_string()).unwrap();
    let child = resume(&f);
    let mut total = 0;
    for _ in 0..2 {
        let mut req = f.request("/responses");
        let input = body(&mut req);
        assert_eq!(input["tools"], json!([]));
        let prompt = input["input"].to_string();
        assert!(!prompt.contains("latest request"));
        assert!(
            prompt.len().div_ceil(4) + input["max_output_tokens"].as_u64().unwrap() as usize + 1024
                <= 272_000
        );
        total += prompt.matches("xxxxxxxxxx").count();
        reply(req, 200, answer("openai-responses", Outcome::Resume, false));
    }
    assert!(total >= 111_999);
    let mut req = f.request("/responses");
    let main = body(&mut req);
    assert!(main["input"].to_string().contains("latest request"));
    assert!(main["input"].to_string().contains("checkpoint"));
    reply(req, 200, answer("openai-responses", Outcome::Resume, true));
    super::success(child);
}

#[test]
fn interrupted_summary_reconciles_submission_and_journal_once() {
    let mut rows = vec![];
    for stage in 0..3 {
        let f = Fixture::new();
        seed(&f, "openai-responses", Outcome::Accepted);
        let mut child = resume(&f);
        let request = f.request("/responses");
        let mut meta = f.read("task/.state/meta.json");
        assert!(meta["summary_submission"]["id"].is_string());
        let dir = f.home.path().join("task");
        let journal = dir.join("log/journal.jsonl");
        if stage == 0 {
            child.kill().unwrap();
            child.wait().unwrap();
            drop(request);
        } else {
            reply(
                request,
                200,
                answer("openai-responses", Outcome::Accepted, false),
            );
            super::success(child);
            meta = f.read("task/.state/meta.json");
            let log = fs::read_to_string(&journal).unwrap();
            let line = log
                .lines()
                .find(|line| line.contains("billing_id"))
                .unwrap();
            let event: Value = serde_json::from_str(line).unwrap();
            // Restore the committed outbox before or after journal append.
            meta["billing_receipt"] = event;
            fs::write(dir.join(".state/meta.json"), meta.to_string()).unwrap();
            if stage == 1 {
                fs::write(&journal, log.replace(line, "")).unwrap();
            }
        }
        for _ in 0..2 {
            let _ = resume(&f).wait_with_output().unwrap();
            assert!(f.server.try_recv().unwrap().is_none());
            let saved = f.read("task/.state/meta.json");
            assert!(saved["billing_receipt"].is_null() && saved["summary_submission"].is_null());
            let log = fs::read_to_string(&journal).unwrap();
            let charges = log
                .lines()
                .filter(|line| line.contains("billing_id"))
                .count();
            assert_eq!(charges, 1);
            rows.push(vec![
                stage,
                charges as u64,
                saved["model_calls"].as_u64().unwrap(),
                saved["economics"]["summary_calls"].as_u64().unwrap(),
                u64::from(saved["cost_known"] == true),
                (saved["cost_usd"].as_f64().unwrap() * 100.).round() as u64,
            ]);
        }
    }
    observe("summaryRecovery.json", &rows);
}

#[test]
fn summary_admission_preserves_usage_and_blocks_ambiguous_retries() {
    let mut rows = vec![];
    for (case, status) in [500, 502, 503, 504, 408, 200, 200, 400, 200, 0, 0, 0, 0]
        .into_iter()
        .enumerate()
    {
        let f = Fixture::new();
        let sdk = case >= 10;
        let original = seed(
            &f,
            if sdk { "copilot" } else { "openai-responses" },
            Outcome::Accepted,
        );
        let mut config = f.read("task/config.json");
        config["stream_max_retries"] = json!(1);
        let mut cmd = f.cmd(&[
            "--allow-bash",
            "--timeout-s",
            "5",
            "run-session",
            "task",
            "--json",
        ]);
        if sdk {
            // An explicit rejection can proceed to the ordinary call. A
            // local timeout after handing off the request must stop instead.
            let response = match case {
                // Wait for another line instead of racing a fixed sleep.
                10 => "IFS= read -r unexpected",
                11 => r#"echo '{"error":"denied","status":403}'"#,
                _ => r#"echo '{"error":"SDK failure","status":400}'"#,
            };
            let script = format!("IFS= read -r request; echo $$ >> received; {response}");
            let _ = super::copilot::adapter(&f, &script, json!({}));
            config.as_object_mut().unwrap().remove("api_base");
            config.as_object_mut().unwrap().remove("request_extra");
            // Idle time includes scheduling the new shell and draining the
            // pipe. Leave room for startup, still below the 5s task deadline.
            config["stream_idle_timeout_ms"] = json!(2000);
            cmd.env("CODER_COPILOT_PYTHON", f.home.path().join("adapter"))
                .env("GH_TOKEN", "fixture");
        } else if case == 9 {
            let addr = std::net::TcpListener::bind("127.0.0.1:0")
                .unwrap()
                .local_addr()
                .unwrap();
            config["api_base"] = json!(format!("http://{addr}"));
            config["request_max_retries"] = json!(0);
        }
        fs::write(f.home.path().join("task/config.json"), config.to_string()).unwrap();
        let child = cmd.spawn().unwrap();
        if status != 0 {
            let req = f.request("/responses");
            let usage = json!({"input_tokens":18,"output_tokens":2,"cost_usd":0.02,"input_tokens_details":{"cached_tokens":7}});
            match case {
                5 => reply(
                    req,
                    status,
                    json!({"status":"failed","output":[],"usage":usage}),
                ),
                6 | 7 => reply(
                    req,
                    status,
                    json!({"error":{"message":"failed"},"usage":usage}),
                ),
                8 => super::events(
                    req,
                    json!({"type":"response.failed","response":{"usage":usage,"error":{"message":"failed"}}}),
                ),
                _ => reply(req, status, json!({"error":{"message":"gateway timeout"}})),
            }
        }
        let out = child.wait_with_output().unwrap();
        let report = String::from_utf8_lossy(&out.stdout);
        let meta = f.read("task/.state/meta.json");
        assert!(
            f.server.try_recv().unwrap().is_none(),
            "case {case}: {report}"
        );
        if sdk {
            let started = super::copilot::pids(&f);
            assert_eq!(
                started.lines().count(),
                if case == 11 { 2 } else { 1 },
                "case {case}: {report}"
            );
            let received = fs::read_to_string(f.home.path().join("received"))
                .unwrap_or_else(|e| panic!("case {case}: {e}: {report}"));
            assert_eq!(received, started, "case {case}: {report}");
        }
        assert_eq!(f.read("task/transcript.json"), original);
        let log = fs::read_to_string(f.home.path().join("task/log/journal.jsonl")).unwrap();
        let failed = log
            .lines()
            .filter_map(|line| serde_json::from_str::<Value>(line).ok())
            .find(|e| e["type"] == "compaction_failed")
            .unwrap_or_else(|| panic!("case {case}: {report}"));
        if case == 10 {
            assert!(
                failed["error"]
                    .as_str()
                    .unwrap()
                    .contains("Copilot timed out"),
                "{failed}"
            );
        }
        let label = failed["economics"].as_str().unwrap();
        assert!(!label.contains("next step"));
        let expected = match case {
            5..=8 => "Compaction cost $0.020",
            9 | 11 => "Compaction cost $0.000",
            _ => "Compaction cost unknown",
        };
        assert_eq!(label, expected, "case {case}: {report}");
        rows.push(vec![
            case as u64,
            meta["economics"]["summary_calls"].as_u64().unwrap(),
            u64::from(meta["cost_known"] == true),
            (meta["cost_usd"].as_f64().unwrap() * 100.).round() as u64,
            meta["cached_tokens"].as_u64().unwrap(),
            log.lines()
                .filter(|l| {
                    l.contains("\"type\":\"request_start\"")
                        || l.contains("\"kind\":\"request_start\"")
                })
                .count() as u64,
            report.matches("\"type\":\"retry\"").count() as u64,
        ]);
    }
    observe("summaryAdmission.json", &rows);
}

#[test]
fn unresolved_summary_stops_automatic_replay_across_overflow_and_restart() {
    let mut rows = Vec::new();
    for interrupted in [false, true] {
        let f = Fixture::new();
        seed(&f, "openai-responses", Outcome::Resume);
        let mut cfg = f.read("task/config.json");
        cfg["context_window"] = json!(20000);
        cfg["max_cost_usd"] = Value::Null;
        cfg["request_max_retries"] = json!(0);
        fs::write(f.home.path().join("task/config.json"), cfg.to_string()).unwrap();
        let mut sent = 0;
        let mut first = None;
        for launch in 0..3 {
            let mut child = resume(&f);
            let start = Instant::now();
            let mut main = 0;
            while child.try_wait().unwrap().is_none() {
                assert!(start.elapsed() < Duration::from_secs(8));
                let Some(mut req) = f.server.recv_timeout(Duration::from_millis(20)).unwrap()
                else {
                    continue;
                };
                let data = body(&mut req);
                if data["tools"] == json!([]) {
                    sent += 1;
                    let stamp = f.read("task/.state/meta.json")["summary_submission"]["id"].clone();
                    assert!(stamp.is_string());
                    first.get_or_insert(stamp);
                    if interrupted && launch == 0 {
                        child.kill().unwrap();
                        child.wait().unwrap();
                        break;
                    }
                    reply(req, 504, json!({"error":{"message":"gateway timeout"}}));
                } else {
                    main += 1;
                    reply(req, 400, json!({"error":{"message":"prompt is too long"}}));
                }
            }
            if interrupted && launch == 0 {
                continue;
            }
            let out = child.wait_with_output().unwrap();
            let meta = f.read("task/.state/meta.json");
            assert_eq!(meta["status"], "context_full", "{out:?}");
            let journal = fs::read_to_string(f.home.path().join("task/log/journal.jsonl")).unwrap();
            let postings: Vec<Value> = journal
                .lines()
                .map(|line| serde_json::from_str::<Value>(line).unwrap())
                .filter(|e| e["purpose"] == "compaction" && e["type"] == "usage")
                .collect();
            assert_eq!(sent, 1, "duplicate automatic submission on launch {launch}");
            rows.push(vec![
                interrupted.into(),
                launch,
                sent,
                main,
                postings.len() as u64,
                (postings[0]["billing_id"] == *first.as_ref().unwrap()).into(),
                meta["economics"]["summary_calls"].as_u64().unwrap(),
                (meta["cost_known"] == true).into(),
            ]);
        }
    }
    observe("summaryReplay.json", &rows);
}

// A 429 may open a second wire attempt, not a new logical submission.
// Compare only identity equality: do not export UUIDs, timestamps or prompts.
#[test]
fn summary_attempt_identity() {
    let mut rows = Vec::new();
    for case in 0..4 {
        let f = Fixture::new();
        let original = seed(&f, "openai-responses", Outcome::Accepted);
        let mut config = f.read("task/config.json");
        // Leave room for another transport attempt so that a 503 must be
        // stopped by charge uncertainty, not retry exhaustion.
        config["request_max_retries"] = json!(2);
        fs::write(f.home.path().join("task/config.json"), config.to_string()).unwrap();
        let mut child = resume(&f);
        let mut first = f.request("/responses");
        let prompt = body(&mut first);
        assert!(prompt.to_string().contains("<conversation>"));
        let stamp = f.read("task/.state/meta.json")["summary_submission"].clone();
        assert!(stamp["id"].as_str().is_some_and(|id| !id.is_empty()));
        assert!(stamp["ts"].is_number() && stamp["prompt_hash"].is_string());
        reply(first, 429, json!({"error":{"code":"rate_limit_exceeded"}}));
        let mut second = f.request("/responses");
        assert_eq!(body(&mut second), prompt);
        let retry = f.read("task/.state/meta.json");
        assert_eq!(retry["summary_submission"], stamp);
        assert_eq!(retry["model_calls"], 1);
        let mut row = vec![
            case,
            (retry["summary_submission"] == stamp).into(),
            retry["model_calls"].as_u64().unwrap(),
        ];
        match case {
            0 => reply(
                second,
                400,
                json!({"error":{"message":"failed"},"usage":{"input_tokens":18,"output_tokens":2,"cost_usd":0.02,"input_tokens_details":{"cached_tokens":7}}}),
            ),
            1 => reply(second, 503, json!({"error":{"message":"gateway timeout"}})),
            2 => {
                child.kill().unwrap();
                drop(second);
            }
            _ => reply(
                second,
                200,
                answer("openai-responses", Outcome::Accepted, false),
            ),
        }
        let _ = child.wait_with_output().unwrap();
        for launch in 0..3 {
            if launch != 0 {
                let _ = resume(&f).wait_with_output().unwrap();
            }
            assert!(
                f.server.try_recv().unwrap().is_none(),
                "unexpected request for {case}/{launch}"
            );
            let meta = f.read("task/.state/meta.json");
            let journal = fs::read_to_string(f.home.path().join("task/log/journal.jsonl")).unwrap();
            let entries: Vec<Value> = journal
                .lines()
                .map(|line| serde_json::from_str::<Value>(line).unwrap())
                .filter(|event| event["type"] == "usage")
                .collect();
            let pending = case == 2 && launch == 0;
            if pending {
                assert_eq!(meta["summary_submission"], stamp);
                assert!(entries.is_empty());
            } else {
                assert!(meta["summary_submission"].is_null());
                assert_eq!(entries.len(), 1);
                assert_eq!(entries[0]["purpose"], "compaction");
                assert_eq!(entries[0]["billing_id"], stamp["id"]);
                assert_eq!(entries[0]["ts"], stamp["ts"]);
                assert_eq!(entries[0]["request_model"], stamp["model"]);
            }
            assert!(meta["billing_receipt"].is_null());
            let marker = &meta["uncertain_summaries"][stamp["prompt_hash"].as_str().unwrap()];
            assert!(marker.is_null() || *marker == stamp["id"]);
            if case != 3 {
                assert_eq!(f.read("task/transcript.json"), original);
            }
            row.extend([
                (!meta["summary_submission"].is_null()).into(),
                (meta["last_billing_id"] == stamp["id"]).into(),
                entries.len() as u64,
                meta["model_calls"].as_u64().unwrap(),
                meta["economics"]["summary_calls"]
                    .as_u64()
                    .unwrap_or_default(),
                (meta["cost_known"] == true).into(),
                (meta["cost_usd"].as_f64().unwrap() * 100.).round() as u64,
                (*marker == stamp["id"]).into(),
                meta["cached_tokens"].as_u64().unwrap_or_default(),
            ]);
        }
        rows.push(row);
    }
    observe("summaryAttempts.json", &rows);
}

// Restore a saved objective at the outstanding-intent boundary. The original
// foreground timer does not survive opening the session in another process.
#[test]
fn summary_goal_recovery() {
    let mut rows = Vec::new();
    for (case, status, cap) in [
        (0, "active", Some(40)),
        (1, "paused", Some(40)),
        (2, "active", None),
    ] {
        let f = Fixture::new();
        let original = seed(&f, "openai-responses", Outcome::Accepted);
        let mut child = resume(&f);
        let mut request = f.request("/responses");
        assert!(body(&mut request).to_string().contains("<conversation>"));
        child.kill().unwrap();
        child.wait().unwrap();
        drop(request);
        let mut meta = f.read("task/.state/meta.json");
        let stamp = meta["summary_submission"].clone();
        assert!(stamp["id"].is_string() && stamp["ts"].is_number());
        meta["thread_goal"] = json!({"objective":"verify widget", "token_budget":cap,
            "tokens_used":13,"status":status,"estimated":false,"elapsed_ms":27});
        fs::write(
            f.home.path().join("task/.state/meta.json"),
            meta.to_string(),
        )
        .unwrap();
        let mut row = vec![case];
        for _ in 0..2 {
            let _ = resume(&f).wait_with_output().unwrap();
            assert!(f.server.try_recv().unwrap().is_none());
            let saved = f.read("task/.state/meta.json");
            assert_eq!(f.read("task/transcript.json"), original);
            let goal = &saved["thread_goal"];
            assert_eq!(goal["objective"], "verify widget");
            assert_eq!(goal["token_budget"], json!(cap));
            assert_eq!(goal["elapsed_ms"], 27);
            assert!(saved["billing_receipt"].is_null() && saved["summary_submission"].is_null());
            assert_eq!(saved["last_billing_id"], stamp["id"]);
            let log = fs::read_to_string(f.home.path().join("task/log/journal.jsonl")).unwrap();
            let postings: Vec<Value> = log
                .lines()
                .map(|line| serde_json::from_str::<Value>(line).unwrap())
                .filter(|e| e["type"] == "usage")
                .collect();
            assert_eq!(postings.len(), 1);
            assert_eq!(postings[0]["billing_id"], stamp["id"]);
            assert_eq!(postings[0]["ts"], stamp["ts"]);
            assert_eq!(postings[0]["purpose"], "compaction");
            row.extend([
                match goal["status"].as_str().unwrap() {
                    "paused" => 0,
                    "usage_limited" => 1,
                    status => panic!("unexpected recovered status: {status}"),
                },
                goal["tokens_used"].as_u64().unwrap(),
                goal["estimated"].as_bool().unwrap().into(),
                saved["model_calls"].as_u64().unwrap(),
                saved["economics"]["summary_calls"].as_u64().unwrap(),
                saved["cost_known"].as_bool().unwrap().into(),
                postings.len() as u64,
            ]);
        }
        rows.push(row);
    }
    observe("summaryGoalRecovery.json", &rows);
}
