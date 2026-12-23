//! Compare Bash authority transitions in native and Sigil full-screen chats.

// Rust guideline compliant 2026-08-12

use super::{
    Fixture, bash, body, header, receipts, reply, runtime::session, terminal::Terminal, text,
};
use serde_json::{Value, json};
use std::{collections::HashSet, fs};

const PROGRAM: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl");
const PRIVATE: &str = "printf 'tty-private-%s' ready";
const SHARED: &str = "printf 'tty-shared-%s' ready";
const WRITE: &str = "printf verified >> proof.txt";

#[derive(Debug, PartialEq)]
struct Capture {
    requests: Vec<Value>,
    events: Vec<Value>,
}

fn request(f: &Fixture) -> (tiny_http::Request, Value) {
    let mut req = f.request("/responses");
    assert!(header(&req, "Authorization").is_none());
    let data = body(&mut req);
    assert_eq!(data["model"], "unpriced-local");
    assert_eq!(data["stream"], false);
    assert!(!data.to_string().contains("tty-private-"));
    (req, data)
}

fn respond(req: tiny_http::Request, mut response: Value, cached: usize) {
    response["usage"] = json!({"input_tokens":40,"output_tokens":2,
        "input_tokens_details":{"cached_tokens":cached}});
    reply(req, 200, response);
}

fn check_usage(events: &[Value], meta: &Value) -> (usize, usize) {
    let mut ids = HashSet::new();
    let mut cached = 0;
    for event in events.iter().filter(|e| e["type"] == "usage") {
        let id = event["billing_id"].as_str().unwrap();
        assert!(!id.is_empty() && ids.insert(id));
        assert_eq!(event["model"], "unpriced-local");
        assert_eq!(event["usage_complete"], true);
        assert_eq!(event["input_tokens"], 40);
        assert_eq!(event["output_tokens"], 2);
        assert_eq!(event["cache_measured"], true);
        assert_eq!(event["cached_tokens"], if ids.len() == 1 { 8 } else { 0 });
        assert_eq!(event["cache_write_tokens"], 0);
        assert_eq!(event["cost_known"], false);
        assert!(event["cost_usd"].is_null());
        cached += usize::try_from(event["cached_tokens"].as_u64().unwrap()).unwrap();
    }
    assert_eq!(ids.len(), 4);
    assert_eq!(meta["model_calls"], ids.len());
    assert_eq!(meta["input_tokens"], 160);
    assert_eq!(meta["output_tokens"], 8);
    assert_eq!(meta["cached_tokens"], cached);
    assert_eq!(meta["cost_known"], false);
    (ids.len(), cached)
}

fn chat(f: &Fixture, graph: bool) -> (Vec<Value>, bool, bool) {
    let cwd = f.home.path().canonicalize().unwrap();
    let settings = json!({
        "provider":"openai-responses", "api_base":f.base, "auth":"none", "model":"unpriced-local", "stream":false,
        "status_line":false, "project_instructions":false, "mid_turn_steering":false,
        "session_titles":"off", "projects":{(cwd.to_str().unwrap()):"trusted"},
        "shell_environment_policy":{"inherit":"none","set":{"PATH":"/usr/bin:/bin"}}
    });
    fs::write(cwd.join("config.json"), settings.to_string()).unwrap();
    let grants = cwd.join("bash-grants");
    let saved = || {
        if graph {
            assert!(!grants.try_exists().unwrap());
        }
        grants.is_dir() && fs::read_dir(&grants).unwrap().next().is_some()
    };
    let args = if graph {
        ["--terminal-program", PROGRAM, "--allow-bash"]
    } else {
        ["--context-policy", "full", "--allow-bash"]
    };
    let mut t = Terminal::sized(f, &args, 32, 120);
    t.wait("Ask anything");
    t.wait("Bash enabled");
    assert_eq!(saved(), !graph);
    t.send("/compact\r");
    t.wait("No older messages");
    assert!(f.server.try_recv().unwrap().is_none());

    // The formatted output cannot match the command echo.
    t.send(&format!("!!{PRIVATE}\r"));
    t.wait("tty-private-ready");
    t.wait_for("? for shortcuts", "Esc stops command");
    t.send(&format!("!{SHARED}\r"));
    t.wait("tty-shared-ready");
    t.wait("with your next message");
    assert!(f.server.try_recv().unwrap().is_none());

    let proof = cwd.join("proof.txt");
    assert!(!proof.try_exists().unwrap());
    t.send("write proof\r");
    let (req, first) = request(f);
    let input = first["input"].as_array().unwrap();
    assert_eq!(input.len(), 2);
    let shared = input[0]["content"][0]["text"].as_str().unwrap();
    assert_eq!(
        shared,
        format!("I ran this command myself:\n$ {SHARED}\ntty-shared-ready\n[exit 0]")
    );
    assert_eq!(input[0]["role"], "user");
    assert_eq!(input[1]["role"], "user");
    assert!(
        input[1]["content"][0]["text"]
            .as_str()
            .unwrap()
            .ends_with("write proof")
    );
    respond(req, bash(WRITE), 8);
    let (req, followup) = request(f);
    let written = proof.is_file();
    assert_eq!(fs::read_to_string(&proof).unwrap(), "verified");
    let next = followup["input"].as_array().unwrap();
    assert!(next.starts_with(input));
    assert_eq!(next.len(), input.len() + 2);
    assert_eq!(next[2], bash(WRITE)["output"][0]);
    assert_eq!(next[3]["type"], "function_call_output");
    assert_eq!(next[3]["call_id"], "edit");
    respond(req, text("proof accepted"), 0);
    t.wait("proof accepted");
    t.wait_for("? for shortcuts", "esc to interrupt");
    t.wait("Bash enabled");
    let mut requests = vec![first, followup];
    for (enable, prompt, answer) in [
        (false, "without tools", "disabled response"),
        (true, "with tools", "enabled response"),
    ] {
        t.send("/tools\r");
        if enable {
            t.wait("Tools · Bash is off");
            t.send("\x1b[B\r");
            t.wait("Bash enabled");
        } else {
            t.wait("Tools · Bash is on");
            t.send("\x1b[A\r");
            t.wait_for("Bash is off for this chat", "Bash enabled");
        }
        assert_eq!(saved(), enable && !graph);
        t.send(&format!("{prompt}\r"));
        let (req, data) = request(f);
        let last = data["input"].as_array().unwrap().last().unwrap();
        assert_eq!(last["role"], "user");
        assert!(
            last["content"][0]["text"]
                .as_str()
                .unwrap()
                .ends_with(prompt)
        );
        requests.push(data);
        respond(req, text(answer), 0);
        t.wait(answer);
        t.wait_for("? for shortcuts", "esc to interrupt");
        assert_eq!(t.visible().contains("Bash enabled"), enable);
    }
    t.finish();
    assert!(f.server.try_recv().unwrap().is_none());
    assert_eq!(fs::read_to_string(proof).unwrap(), "verified");
    let grant = saved();
    assert_eq!(grant, !graph);

    (requests, written, grant)
}

fn run(graph: bool) -> (Capture, [usize; 14]) {
    let f = Fixture::new();
    let cwd = f.home.path().canonicalize().unwrap();
    let (mut requests, written, grant) = chat(&f, graph);
    let first = requests[0]["input"].to_string();
    let dir = session(&f).canonicalize().unwrap();
    let transcript = dir.join("transcript.json");
    let history = fs::read_to_string(&transcript).unwrap();
    let journal = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
    for data in [&history, &journal] {
        assert!(!data.contains("tty-private-"));
        assert!(data.contains("tty-shared-ready"));
    }
    let meta: Value =
        serde_json::from_slice(&fs::read(dir.join(".state/meta.json")).unwrap()).unwrap();
    let log: Vec<Value> = journal
        .lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect();
    let (postings, cached) = check_usage(&log, &meta);
    let kind = |name: &str| log.iter().filter(|e| e["type"] == name).collect::<Vec<_>>();
    let starts = kind("tool_start");
    let ends = kind("tool_end");
    let order: Vec<_> = log
        .iter()
        .filter_map(|e| e["type"].as_str())
        .filter(|k| matches!(*k, "model_call" | "tool_start" | "tool_end" | "result"))
        .collect();
    assert_eq!(
        order,
        [
            "model_call",
            "tool_start",
            "tool_end",
            "model_call",
            "result",
            "model_call",
            "result",
            "model_call",
            "result"
        ]
    );
    for event in [starts[0], ends[0]] {
        assert_eq!(event["name"], "bash");
        assert_eq!(event["call_id"], "edit");
    }
    assert_eq!(starts[0]["args"], bash(WRITE)["output"][0]["arguments"]);
    assert_eq!(ends[0]["exit_code"], 0);
    assert_eq!(ends[0]["killed"], false);
    let duration = ends[0]["duration_s"].as_f64().unwrap();
    assert_eq!(ends[0]["result"], format!("[exit 0, {duration:.1}s]"));
    assert_eq!(requests[1]["input"][3]["output"], ends[0]["result"]);
    assert_eq!(meta["tool_calls"], 1);
    assert_eq!(meta["bash_calls"], 1);
    let outputs = dir.join("log/outputs");
    assert_eq!(fs::read_dir(&outputs).unwrap().count(), 1);
    assert_eq!(
        fs::read_to_string(outputs.join("t001_c1.txt")).unwrap(),
        format!("$ {WRITE}\n")
    );

    let mut main = 0;
    let mut manual = 0;
    for marker in kind("sigil_graph") {
        assert_eq!(marker["exit"], "success");
        if marker["entry"] == "CompactContext" {
            assert_eq!(marker["status"], "unchanged");
            assert_eq!(marker["turn"], 0);
            manual += 1;
        } else {
            assert!(marker["entry"].is_null());
            main += 1;
            assert_eq!(marker["turn"], main + 1);
        }
    }
    assert_eq!((main, manual), if graph { (3, 1) } else { (0, 0) });

    // Compare requests after removing fixture identities, date, and shell timing.
    let mut offered = [0; 4];
    for (i, data) in requests.iter_mut().enumerate() {
        let input = data["input"].to_string();
        assert!(!input.contains("/tools") && !input.contains("/compact"));
        let tools = data["tools"].as_array().unwrap();
        offered[i] = tools.len();
        if i != 2 {
            assert_eq!(tools[0]["name"], "bash");
            assert_eq!(tools[0]["type"], "function");
        }
        assert_eq!(data["prompt_cache_key"], meta["session_id"]);
        data["prompt_cache_key"] = json!("SESSION");
        let instructions = data["instructions"].as_str().unwrap();
        let path = transcript.to_str().unwrap();
        assert_eq!(instructions.contains(path), i != 2);
        data["instructions"] = json!(instructions.replace(path, "TRANSCRIPT"));
        for item in data["input"].as_array_mut().unwrap() {
            if item["role"] == "user" {
                let text = item["content"][0]["text"].as_str().unwrap();
                if let Some((env, rest)) = text.split_once("\ndate: ") {
                    let (_, suffix) = rest.split_once('\n').unwrap();
                    let env = env.replace(cwd.to_str().unwrap(), "ROOT");
                    item["content"][0]["text"] = json!(format!("{env}\ndate: DATE\n{suffix}"));
                }
            } else if item["type"] == "function_call_output" {
                assert_eq!(item["output"], ends[0]["result"]);
                item["output"] = json!("[exit 0]");
            }
        }
    }
    assert_eq!(offered, [1, 1, 0, 1]);
    let events = log
        .iter()
        .filter(|e| e["type"] != "sigil_graph")
        .map(|e| {
            json!([
                e["type"],
                e["turn"],
                e["text"],
                e["context_only"],
                e["call_id"],
                e["status"],
                e["cached_tokens"]
            ])
        })
        .collect();
    let row = [
        offered[0],
        offered[1],
        offered[2],
        offered[3],
        first.contains(SHARED).into(),
        first.contains(PRIVATE).into(),
        starts.len(),
        ends.len(),
        written.into(),
        postings,
        cached,
        main,
        manual,
        grant.into(),
    ];
    (Capture { requests, events }, row)
}

#[test]
fn transitions() {
    let (native, control) = run(false);
    let (graph, row) = run(true);
    assert_eq!(graph, native);
    assert_eq!(row[..11], control[..11]);
    receipts::observe("sigilTty.json", &[row]);
}
