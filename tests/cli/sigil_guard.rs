//! Reject unauthorized agent launches and a replaced workspace during inference.

// Rust guideline compliant 2026-08-12

use super::{Fixture, bash, body, receipts, reply, runtime::session};
use serde_json::{Value, json};
use std::fs;

const PROGRAM: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl");

fn fixture() -> Fixture {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        json!({
            "provider":"openai-responses", "model":"unpriced-local", "api_base":f.base,
            "auth":"none", "stream":false, "session_titles":"off", "mid_turn_steering":false,
            "shell_environment_policy":{"inherit":"none"}, "project_instructions":false
        })
        .to_string(),
    )
    .unwrap();
    f
}

#[test]
fn agent_admission() {
    let f = fixture();
    let home = f.home.path();
    let mut altered = fs::read_to_string(PROGRAM).unwrap();
    altered.push('\n');
    fs::write(home.join("other.sgl"), altered).unwrap();
    let mut rows = Vec::new();
    let denied = [
        &["--agent-program", PROGRAM, "-p", "test"][..],
        &["--agent-program", PROGRAM, "--allow-bash"],
        &["--agent-program", "other.sgl", "--allow-bash", "-p", "test"],
    ];
    let incompatible = [
        &["-c"][..],
        &["--resume", "any"],
        &["--fork"],
        &["--worktree", "other"],
        &["--session-program", PROGRAM],
        &["--program", PROGRAM],
        &["acp"],
        &["--context-policy", "rolling"],
        &["--max-turns", "65537"],
        &["--provider", "anthropic"],
    ];
    let full = ["--agent-program", PROGRAM, "--allow-bash", "-p", "test"];
    let attempts = denied.into_iter().map(<[_]>::to_vec).chain(
        incompatible
            .into_iter()
            .map(|extra| [full.as_slice(), extra].concat()),
    );
    for (index, flags) in attempts.enumerate() {
        let out = f.cmd(&flags).output().unwrap();
        let rejected = !out.status.success() && out.stdout.is_empty();
        let opened = home
            .join("sessions")
            .read_dir()
            .is_ok_and(|mut entries| entries.next().is_some());
        let sent = f.server.try_recv().unwrap().is_some();
        assert!(rejected && !opened && !sent, "admission case {index}");
        assert!(!home.join("bash-grants").exists());
        rows.push([
            index,
            usize::from(rejected),
            usize::from(opened),
            usize::from(sent),
        ]);
    }
    receipts::observe("sigilAgentAdmission.json", &rows);
}

#[test]
fn moved_workspace() {
    let f = fixture();
    let original = f.home.path().join("work");
    let moved = f.home.path().join("moved");
    fs::create_dir(&original).unwrap();
    let child = f
        .cmd(&[
            "--agent-program",
            PROGRAM,
            "--allow-bash",
            "-p",
            "test",
            "--timeout-s",
            "10",
        ])
        .current_dir(&original)
        .spawn()
        .unwrap();
    let mut req = f.request("/responses");
    let sent = body(&mut req);
    assert_eq!(sent["tools"][0]["name"], "bash");
    fs::rename(&original, &moved).unwrap();
    fs::create_dir(&original).unwrap();
    let mut data = bash("printf wrong > proof");
    data["usage"] =
        json!({"input_tokens":40,"input_tokens_details":{"cached_tokens":0},"output_tokens":2});
    reply(req, 200, data);
    let out = child.wait_with_output().unwrap();
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("Sigil workspace grant does not match"));
    let dir = session(&f);
    let log = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
    let events: Vec<Value> = log
        .lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect();
    let count = |kind: &str| events.iter().filter(|e| e["type"] == kind).count();
    let writes = [original, moved]
        .iter()
        .filter(|p| p.join("proof").exists())
        .count();
    assert!(!dir.join(".state/pending.json").exists());
    assert_eq!(count("tool_start") + count("tool_end") + writes, 0);
    assert_eq!(count("usage"), 1);
    assert!(events.iter().any(|e| e["type"] == "usage"
        && e["cache_measured"] == true
        && e["cached_tokens"] == 0
        && e["cost_known"] == false));
    assert!(
        events
            .iter()
            .any(|e| e["type"] == "sigil_graph" && e["exit"] == "LoopbackFailure")
    );
    assert!(f.server.try_recv().unwrap().is_none());
    receipts::observe(
        "sigilMoved.json",
        &[[
            sent["tools"].as_array().unwrap().len(),
            count("tool_start"),
            writes,
            count("usage"),
            count("sigil_graph"),
        ]],
    );
}

// Wait for a physical effect, not a timer or a tool_start event. Keep the
// first command alive while a second process tries to acquire the session.
fn interrupt(graph: bool) -> (Vec<usize>, Value) {
    use nix::{
        sys::signal::{Signal, kill},
        unistd::Pid,
    };
    use std::time::{Duration, Instant};
    use wait_timeout::ChildExt;
    let f = fixture();
    let selector = if graph {
        ["--agent-program", PROGRAM]
    } else {
        ["--context-policy", "full"]
    };
    let mut child = f
        .cmd(&selector)
        .args(["--allow-bash", "-p", "test", "--timeout-s", "20"])
        .spawn()
        .unwrap();
    let mut req = f.request("/responses");
    let sent = body(&mut req);
    let mut data = bash("printf started > first; exec /bin/sleep 15");
    let mut next = bash("printf wrong > second");
    next["output"][0]["call_id"] = json!("later");
    data["output"]
        .as_array_mut()
        .unwrap()
        .push(next["output"][0].take());
    data["usage"] =
        json!({"input_tokens":40,"input_tokens_details":{"cached_tokens":8},"output_tokens":2});
    reply(req, 200, data);
    let first = f.home.path().join("first");
    let start = Instant::now();
    while fs::read_to_string(&first).as_deref().ok() != Some("started") {
        assert!(start.elapsed() < Duration::from_secs(5) && child.try_wait().unwrap().is_none());
        std::thread::sleep(Duration::from_millis(10));
    }
    let dir = session(&f);
    let pending = dir.join(".state/pending.json");
    let reserved = fs::read(&pending).unwrap();
    let stamp = serde_json::from_slice::<Value>(&reserved).unwrap()["stamp"]["id"].take();
    assert!(stamp.as_str().is_some_and(|id| !id.is_empty()));
    let resume = if graph {
        ["--session-program", PROGRAM]
    } else {
        ["--context-policy", "full"]
    };
    let contender = f
        .cmd(&resume)
        .args(["-c", "-p", "busy", "--timeout-s", "2"])
        .output()
        .unwrap();
    assert!(!contender.status.success());
    assert!(
        String::from_utf8_lossy(&contender.stderr).contains("already in use"),
        "{}",
        String::from_utf8_lossy(&contender.stderr)
    );
    assert_eq!(fs::read(&pending).unwrap(), reserved);
    assert!(f.server.try_recv().unwrap().is_none());
    kill(Pid::from_raw(child.id() as i32), Signal::SIGINT).unwrap();
    let exit = child
        .wait_timeout(Duration::from_secs(5))
        .unwrap()
        .unwrap()
        .code()
        .unwrap();
    assert_eq!(exit, 130);
    let follow = f.cmd(&resume).args(["-c", "-p", "resume"]).spawn().unwrap();
    let mut req = f.request("/responses");
    let mut wire = body(&mut req);
    assert_eq!(wire["prompt_cache_key"], sent["prompt_cache_key"]);
    assert_eq!(wire["tools"], json!([]));
    let input = wire["input"].as_array_mut().unwrap();
    assert_eq!(input[0], sent["input"][0]);
    assert_eq!(input.len(), 8);
    assert_eq!(
        input[3],
        json!({"type":"function_call_output","call_id":"edit","output":"bash: Interrupted"})
    );
    assert_eq!(
        input[4],
        json!({"type":"function_call_output","call_id":"later","output":"[harness] Interrupted before a result was recorded. Check side effects before retrying."})
    );
    assert_eq!(input[5]["role"], "developer");
    let note = input[5]["content"][0]["text"].as_str().unwrap();
    let (prefix, elapsed) = note.rsplit_once(" | ").unwrap();
    assert!(
        elapsed
            .strip_suffix(" min elapsed")
            .unwrap()
            .parse::<f64>()
            .unwrap()
            .is_finite()
    );
    input[5]["content"][0]["text"] = json!(prefix);
    assert_eq!(
        input[6]["content"][0]["text"],
        "[harness] the user interrupted your previous turn."
    );
    assert_eq!(input[7]["content"][0]["text"], "resume");
    let history = json!(&input[1..]);
    assert!(!history.to_string().contains("busy"));
    let mut answer = super::text("ok");
    answer["usage"] =
        json!({"input_tokens":40,"input_tokens_details":{"cached_tokens":0},"output_tokens":2});
    reply(req, 200, answer);
    assert_eq!(super::success(follow), "ok\n");
    let events: Vec<Value> = fs::read_to_string(dir.join("log/journal.jsonl"))
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    let count = |kind: &str| events.iter().filter(|e| e["type"] == kind).count();
    assert!(!pending.exists() && !f.home.path().join("second").exists());
    assert_eq!(count("sigil_graph"), if graph { 2 } else { 0 });
    let usage: Vec<_> = events.iter().filter(|e| e["type"] == "usage").collect();
    assert_eq!(usage.len(), 2);
    assert_eq!(usage[0]["billing_id"], stamp);
    assert_ne!(usage[1]["billing_id"], stamp);
    for (e, reads) in usage.iter().zip([8, 0]) {
        assert_eq!(e["cached_tokens"], reads);
        assert_eq!(e["cache_measured"], true);
        assert_eq!(e["cost_known"], false);
    }
    assert!(f.server.try_recv().unwrap().is_none());
    let row = vec![
        exit as usize,
        contender.status.code().unwrap() as usize,
        count("tool_start"),
        count("tool_end"),
        count("usage"),
        count("result"),
        input
            .iter()
            .filter(|v| v["type"] == "function_call_output")
            .count(),
    ];
    (row, history)
}

#[test]
fn cancel_batch() {
    let native = interrupt(false);
    let graph = interrupt(true);
    assert_eq!(native, graph);
    receipts::observe("sigilAgentCancel.json", &[graph.0]);
}

fn clip(graph: bool) -> [usize; 4] {
    let f = fixture();
    let mut config = f.read("config.json");
    config["tool_output_max_chars"] = json!(5);
    fs::write(f.home.path().join("config.json"), config.to_string()).unwrap();
    let selector = if graph {
        ["--agent-program", PROGRAM]
    } else {
        ["--context-policy", "full"]
    };
    let child = f
        .cmd(&selector)
        .args(["--allow-bash", "-p", "test", "--timeout-s", "10"])
        .spawn()
        .unwrap();
    let mut req = f.request("/responses");
    let sent = body(&mut req);
    let value = "🌲二abcde六七八";
    let command = format!("printf '{value}'");
    let mut data = bash(&command);
    data["usage"] =
        json!({"input_tokens":40,"input_tokens_details":{"cached_tokens":8},"output_tokens":2});
    reply(req, 200, data);
    let mut req = f.request("/responses");
    let next = body(&mut req);
    assert_eq!(sent["prompt_cache_key"], next["prompt_cache_key"]);
    let dir = session(&f).canonicalize().unwrap();
    let log = dir.join("log/outputs/t001_c1.txt");
    assert_eq!(
        fs::read_to_string(&log).unwrap(),
        format!("$ {command}\n{value}")
    );
    let slot = &next["input"][2];
    assert_eq!(slot["call_id"], "edit");
    let output = slot["output"].as_str().unwrap();
    let (head, rest) = output.split_once("\n…[").unwrap();
    let (label, rest) = rest.split_once("]…\n").unwrap();
    let (tail, seconds) = rest.split_once("\n[exit 0, ").unwrap();
    assert_eq!(head, "🌲二");
    assert_eq!(tail, "六七八");
    assert!(
        seconds
            .strip_suffix("s]")
            .unwrap()
            .parse::<f64>()
            .unwrap()
            .is_finite()
    );
    let (omitted, path) = label.split_once(" chars truncated; full output: ").unwrap();
    assert_eq!(path, log.to_str().unwrap());
    let mut answer = super::text("ok");
    answer["usage"] =
        json!({"input_tokens":40,"input_tokens_details":{"cached_tokens":0},"output_tokens":2});
    reply(req, 200, answer);
    assert_eq!(super::success(child), "ok\n");
    let events: Vec<Value> = fs::read_to_string(dir.join("log/journal.jsonl"))
        .unwrap()
        .lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect();
    let end = events.iter().find(|e| e["type"] == "tool_end").unwrap();
    assert_eq!(end["result"], output);
    assert_eq!(
        events.iter().filter(|e| e["type"] == "sigil_graph").count(),
        usize::from(graph)
    );
    assert!(f.server.try_recv().unwrap().is_none());
    [
        end["chars"].as_u64().unwrap() as usize,
        head.chars().count(),
        omitted.parse().unwrap(),
        tail.chars().count(),
    ]
}

#[test]
fn clipped_output() {
    let native = clip(false);
    let graph = clip(true);
    assert_eq!(native, graph);
    receipts::observe("sigilAgentClip.json", &[graph]);
}

fn duplicate(graph: bool) -> Vec<usize> {
    let f = fixture();
    let selector = if graph {
        ["--agent-program", PROGRAM]
    } else {
        ["--context-policy", "full"]
    };
    let child = f
        .cmd(&selector)
        .args(["--allow-bash", "-p", "test", "--timeout-s", "5"])
        .spawn()
        .unwrap();
    let req = f.request("/responses");
    let mut data = bash("printf wrong >> proof");
    let repeated = data["output"][0].clone();
    data["output"].as_array_mut().unwrap().push(repeated);
    data["usage"] =
        json!({"input_tokens":40,"input_tokens_details":{"cached_tokens":8},"output_tokens":2});
    reply(req, 200, data);
    let out = child.wait_with_output().unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("Duplicate tool call ID"),
        "graph={graph}: {stderr}"
    );
    let dir = session(&f);
    assert!(!f.home.path().join("proof").exists());
    assert!(!dir.join(".state/pending.json").exists());
    assert!(f.server.try_recv().unwrap().is_none());
    let log = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
    let events: Vec<Value> = log
        .lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect();
    let count = |kind: &str| events.iter().filter(|e| e["type"] == kind).count();
    assert_eq!(count("sigil_graph"), usize::from(graph));
    assert!(events.iter().any(|e| e["type"] == "result"
        && e["status"] == "error"
        && e["summary"] == "Duplicate tool call ID"));
    vec![
        out.status.code().unwrap() as usize,
        count("tool_start"),
        count("tool_end"),
        count("usage"),
        count("result"),
    ]
}

#[test]
fn duplicate_batch() {
    let native = duplicate(false);
    let graph = duplicate(true);
    assert_eq!(native, graph);
    receipts::observe("sigilAgentDuplicate.json", &[graph]);
}
