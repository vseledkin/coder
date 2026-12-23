//! Compare concurrent ACP workspace turns and authorized reload with native Full.

// Rust guideline compliant 2026-08-12

use super::{Fixture, acp::Peer, bash, body, header, receipts, reply, text};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{fs, path::Path, time::Duration};

const PROGRAM: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl");
const MODEL: &str = "unpriced-local";
const HOLD: &str = "printf A >> marker; echo $$ > pid; printf ready; exec /bin/sleep 15";
const WRITE: &str = "printf B >> marker";
const INTERRUPTED: &str = "bash: Interrupted";

fn respond(f: &Fixture, requests: &mut Vec<Value>, mut response: Value) {
    let mut req = f.request("/responses");
    assert_eq!(req.method(), &tiny_http::Method::Post);
    assert!(header(&req, "Authorization").is_none());
    let id = uuid::Uuid::parse_str(header(&req, "session_id").unwrap()).unwrap();
    let data = body(&mut req);
    assert_eq!(data["prompt_cache_key"], id.simple().to_string());
    assert_eq!(data["model"], MODEL);
    assert_eq!(data["stream"], false);
    assert_eq!(data["tools"].as_array().unwrap().len(), 1);
    assert_eq!(data["tools"][0]["type"], "function");
    assert_eq!(data["tools"][0]["name"], "bash");
    let cached = if requests.is_empty() { 8 } else { 0 };
    response["usage"] = json!({"input_tokens":40,"output_tokens":2,
        "input_tokens_details":{"cached_tokens":cached}});
    requests.push(data);
    reply(req, 200, response);
}

// Read complete frames so a correctly shaped update on the wrong chat also fails.
fn update(peer: &Peer, sid: &str, kind: &str) -> Value {
    let mut frame = peer.rx.recv_timeout(Duration::from_secs(5)).unwrap();
    assert_eq!(frame["method"], "session/update");
    assert_eq!(frame["params"]["sessionId"], sid);
    let update = frame["params"]["update"].take();
    assert_eq!(update["sessionUpdate"], kind);
    update
}

fn start(peer: &Peer, sid: &str, command: &str) -> String {
    let call = update(peer, sid, "tool_call");
    assert_eq!(call["status"], "in_progress");
    assert_eq!(call["kind"], "execute");
    assert_eq!(call["rawInput"], json!({"command":command}));
    let id = call["toolCallId"].as_str().unwrap();
    assert!(!id.is_empty());
    id.to_owned()
}

fn output(peer: &Peer, sid: &str, id: &str, status: &str, expected: &str) {
    let event = update(peer, sid, "tool_call_update");
    assert_eq!(event["toolCallId"], id);
    assert_eq!(event["status"], status);
    assert_eq!(event["content"][0]["content"]["text"], expected);
}

fn stop(peer: &mut Peer, id: u64, reason: &str) -> String {
    let result = peer.until(id);
    assert!(peer.events.is_empty(), "unexpected ACP updates");
    let actual = result["result"]["stopReason"].as_str().unwrap();
    assert_eq!(actual, reason);
    actual.to_owned()
}

fn check_usage(meta: &Value, usage: &[&Value], calls: usize) -> usize {
    assert_eq!(usage.len(), calls);
    assert_ne!(usage[0]["billing_id"], usage[1]["billing_id"]);
    assert_eq!(meta["last_billing_id"], usage[1]["billing_id"]);
    let mut cached = 0;
    for (i, event) in usage.iter().enumerate() {
        assert!(
            event["billing_id"]
                .as_str()
                .is_some_and(|id| !id.is_empty())
        );
        assert_eq!(event["model"], MODEL);
        assert_eq!(event["turn"], i + 1);
        assert_eq!(event["input_tokens"], 40);
        assert_eq!(event["output_tokens"], 2);
        assert_eq!(event["usage_complete"], true);
        assert_eq!(event["cache_measured"], true);
        assert_eq!(event["cached_tokens"], if i == 0 { 8 } else { 0 });
        assert_eq!(event["cache_write_tokens"], 0);
        assert_eq!(event["cost_known"], false);
        assert!(event["cost_usd"].is_null());
        cached += usize::try_from(event["cached_tokens"].as_u64().unwrap()).unwrap();
    }
    assert_eq!(meta["model_calls"], calls);
    assert_eq!(meta["input_tokens"], 80);
    assert_eq!(meta["output_tokens"], 4);
    assert_eq!(meta["cached_tokens"], cached);
    assert_eq!(meta["cache_write_tokens"], 0);
    assert_eq!(meta["usage_complete"], true);
    assert_eq!(meta["cost_known"], false);
    cached
}

struct Counts {
    starts: usize,
    ends: usize,
    postings: usize,
    markers: usize,
    cached: usize,
}

fn check_session(
    root: &Path,
    sid: &str,
    requests: &mut [Value],
    resumed: bool,
    graph: bool,
) -> Counts {
    let dir = root.join("sessions").join(sid);
    let read =
        |file: &str| serde_json::from_slice::<Value>(&fs::read(dir.join(file)).unwrap()).unwrap();
    let meta = read(".state/meta.json");
    assert_eq!(meta["status"], "idle");
    assert!(meta["finish_summary"].is_null());
    assert!(meta["billing_receipt"].is_null());
    assert!(!dir.join(".state/pending.json").try_exists().unwrap());
    let log = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
    let journal: Vec<Value> = log
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    let events = |kind: &str| {
        journal
            .iter()
            .filter(|e| e["type"] == kind)
            .collect::<Vec<_>>()
    };
    let fields = |kind: &str, key: &str| {
        events(kind)
            .into_iter()
            .map(|e| e[key].as_str().unwrap())
            .collect::<Vec<_>>()
    };
    let (project, question, command, answer, foreign) = if resumed {
        ("one", "hold alpha", HOLD, "alpha resumed", "write beta")
    } else {
        ("two", "write beta", WRITE, "beta done", "hold alpha")
    };
    let transcript = read("transcript.json");
    let items = transcript["items"].as_array().unwrap();
    assert!(!log.contains(foreign) && !transcript.to_string().contains(foreign));
    assert_eq!(items.len(), if resumed { 6 } else { 4 });
    let cwd = root.join(project);
    let prompt = items[0]["content"][0]["text"].as_str().unwrap();
    assert!(prompt.starts_with(&format!(
        "<context>\n<environment>\ncwd: {}\n",
        cwd.display()
    )));
    assert!(prompt.ends_with(&format!("</context>\n\n{question}")));
    assert_eq!(items[0]["role"], "user");
    assert_eq!(items[1], bash(command)["output"][0]);
    let starts = events("tool_start");
    let ends = events("tool_end");
    assert_eq!((starts.len(), ends.len()), (1, 1));
    for event in [starts[0], ends[0]] {
        assert_eq!(event["name"], "bash");
        assert_eq!(event["call_id"], items[1]["call_id"]);
    }
    assert_eq!(starts[0]["args"], items[1]["arguments"]);
    assert_eq!(
        items[2],
        json!({"type":"function_call_output","call_id":"edit","output":ends[0]["result"]})
    );
    assert_eq!(events("interrupt").len(), usize::from(resumed));
    if resumed {
        assert_eq!(items[2]["output"], INTERRUPTED);
        assert!(ends[0]["exit_code"].is_null());
        assert_eq!(items[3]["role"], "developer");
        assert_eq!(
            items[3]["content"][0]["text"],
            "[harness] the user interrupted your previous turn."
        );
        assert_eq!(items[4]["role"], "user");
        assert_eq!(
            items[4]["content"][0]["text"],
            "No MCP servers.\n\nresume alpha"
        );
        assert_eq!(fields("user", "text"), [question, "resume alpha"]);
        assert_eq!(fields("result", "status"), ["interrupted", "done"]);
    } else {
        assert_eq!(ends[0]["exit_code"], 0);
        assert_eq!(ends[0]["killed"], false);
        let duration = ends[0]["duration_s"].as_f64().unwrap();
        assert_eq!(items[2]["output"], format!("[exit 0, {duration:.1}s]"));
        assert_eq!(fields("user", "text"), [question]);
        assert_eq!(fields("result", "status"), ["done"]);
    }
    assert_eq!(fields("assistant", "text"), [answer]);
    let last = items.last().unwrap();
    assert_eq!(last["role"], "assistant");
    assert_eq!(last["content"][0]["text"], answer);
    let markers = fields("sigil_graph", "exit");
    if graph {
        if resumed {
            assert_eq!(markers, ["LoopbackFailure", "success"]);
        } else {
            assert_eq!(markers, ["success"]);
        }
        let revision: String = Sha256::digest(fs::read(PROGRAM).unwrap())
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect();
        for marker in events("sigil_graph") {
            assert_eq!(marker["revision"], revision);
        }
    } else {
        assert!(markers.is_empty());
    }

    let usage = events("usage");
    assert_eq!(requests.len(), 2);
    assert_eq!(events("model_call").len(), requests.len());
    let cached = check_usage(&meta, &usage, requests.len());

    // Compare exact history before removing per-run paths, identities and timing.
    assert_eq!(requests[0]["input"], json!(&items[..1]));
    assert_eq!(requests[1]["input"], json!(&items[..items.len() - 1]));
    let path = dir.join("transcript.json");
    let path = path.to_str().unwrap();
    let (prefix, rest) = prompt.split_once("\ndate: ").unwrap();
    let (date, suffix) = rest.split_once('\n').unwrap();
    assert!(!date.is_empty());
    let prefix = prefix.replace(cwd.to_str().unwrap(), "ROOT");
    let normalized = format!("{prefix}\ndate: DATE\n{suffix}");
    assert_eq!(requests[0]["tools"], requests[1]["tools"]);
    assert_eq!(requests[0]["instructions"], requests[1]["instructions"]);
    for request in requests.iter_mut() {
        assert_eq!(request["prompt_cache_key"], meta["session_id"]);
        request["prompt_cache_key"] = json!("SESSION");
        let instructions = request["instructions"].as_str().unwrap();
        assert!(instructions.contains(path));
        request["instructions"] = json!(instructions.replace(path, "TRANSCRIPT"));
        request["input"][0]["content"][0]["text"] = json!(normalized);
    }
    if !resumed {
        requests[1]["input"][2]["output"] = json!("[exit 0]");
    }
    Counts {
        starts: starts.len(),
        ends: ends.len(),
        postings: usage.len(),
        markers: markers.len(),
        cached,
    }
}

fn run(graph: bool) -> ([Vec<Value>; 2], [usize; 13]) {
    let f = Fixture::new();
    let root = f.home.path().canonicalize().unwrap();
    let config = json!({"provider":"openai-responses","api_base":f.base,"auth":"none",
        "model":MODEL,"stream":false,"session_titles":"off","status_line":false,
        "shell_environment_policy":{"inherit":"none","set":{"PATH":"/usr/bin:/bin"}},
        "project_instructions":false,"mid_turn_steering":false,"progress_updates":false,
        "request_max_retries":0,"stream_max_retries":0,"unbounded_connection_retries":false});
    fs::write(root.join("config.json"), config.to_string()).unwrap();
    let args = if graph {
        ["acp", "--agent-program", PROGRAM, "--allow-bash"]
    } else {
        ["--context-policy", "full", "acp", "--allow-bash"]
    };
    let editor = || {
        let mut cmd = f.cmd(&args);
        cmd.env("CODER_HOME", &root).env("TMPDIR", &root);
        Peer::start(cmd)
    };
    let mut peer = editor();
    let one = root.join("one");
    let two = root.join("two");
    let [a, b] = [(2, &one), (3, &two)].map(|(id, cwd)| {
        fs::create_dir(cwd).unwrap();
        peer.send(id, "session/new", json!({"cwd":cwd,"mcpServers":[]}));
        peer.until(id)["result"]["sessionId"]
            .as_str()
            .unwrap()
            .to_owned()
    });
    assert_ne!(a, b);
    let prompt =
        |sid: &str, text: &str| json!({"sessionId":sid,"prompt":[{"type":"text","text":text}]});
    let mut first = Vec::new();
    let mut second = Vec::new();
    peer.send(4, "session/prompt", prompt(&a, "hold alpha"));
    respond(&f, &mut first, bash(HOLD));
    let hold = start(&peer, &a, HOLD);
    output(&peer, &a, &hold, "in_progress", "ready");
    assert_eq!(fs::read_to_string(one.join("marker")).unwrap(), "A");
    assert!(!two.join("marker").try_exists().unwrap());
    let pid = fs::read_to_string(one.join("pid"))
        .unwrap()
        .trim()
        .parse()
        .unwrap();
    let process = nix::unistd::Pid::from_raw(pid);

    // B must finish its whole turn while A's shell is still running.
    peer.send(5, "session/prompt", prompt(&b, "write beta"));
    respond(&f, &mut second, bash(WRITE));
    let write = start(&peer, &b, WRITE);
    assert_ne!(hold, write);
    output(&peer, &b, &write, "completed", "");
    respond(&f, &mut second, text("beta done"));
    assert_eq!(
        update(&peer, &b, "agent_message_chunk")["content"]["text"],
        "beta done"
    );
    let done_b = stop(&mut peer, 5, "end_turn");
    assert_eq!(fs::read_to_string(two.join("marker")).unwrap(), "B");
    nix::sys::signal::kill(process, None).unwrap();
    peer.send(0, "session/cancel", json!({"sessionId":a}));
    output(&peer, &a, &hold, "failed", INTERRUPTED);
    let interrupted = stop(&mut peer, 4, "cancelled");
    assert_eq!(
        nix::sys::signal::kill(process, None),
        Err(nix::errno::Errno::ESRCH)
    );
    drop(peer);
    assert!(f.server.try_recv().unwrap().is_none());
    let prior = f.read(&format!("sessions/{a}/.state/meta.json"));
    assert_eq!(prior["status"], "idle");
    assert_eq!(prior["session_id"], first[0]["prompt_cache_key"]);
    assert_eq!(prior["model_calls"], 1);
    assert_eq!(prior["cached_tokens"], 8);

    let mut peer = editor();
    peer.send(
        6,
        "session/load",
        json!({"sessionId":a,"cwd":one,"mcpServers":[]}),
    );
    assert_eq!(
        update(&peer, &a, "user_message_chunk")["content"]["text"],
        "hold alpha"
    );
    let replay = start(&peer, &a, HOLD);
    output(&peer, &a, &replay, "failed", INTERRUPTED);
    assert_eq!(peer.until(6)["result"], json!({}));
    assert!(peer.events.is_empty());
    assert!(f.server.try_recv().unwrap().is_none());
    peer.send(7, "session/prompt", prompt(&a, "resume alpha"));
    respond(&f, &mut first, text("alpha resumed"));
    assert_eq!(
        update(&peer, &a, "agent_message_chunk")["content"]["text"],
        "alpha resumed"
    );
    let done_a = stop(&mut peer, 7, "end_turn");
    drop(peer);
    assert!(f.server.try_recv().unwrap().is_none());
    assert_eq!(fs::read_to_string(one.join("marker")).unwrap(), "A");
    assert_eq!(fs::read_to_string(two.join("marker")).unwrap(), "B");
    assert!(!root.join("marker").try_exists().unwrap());
    assert!(!two.join("pid").try_exists().unwrap());
    assert_ne!(first[0]["prompt_cache_key"], second[0]["prompt_cache_key"]);
    let offered = first[1]["tools"].as_array().unwrap().len();
    let a = check_session(&root, &a, &mut first, true, graph);
    let b = check_session(&root, &b, &mut second, false, graph);
    let successes = [done_a, done_b]
        .into_iter()
        .filter(|reason| reason == "end_turn")
        .count();
    let row = [
        first.len(),
        second.len(),
        a.starts,
        a.ends,
        b.starts,
        b.ends,
        a.postings,
        b.postings,
        usize::from(interrupted == "cancelled"),
        successes,
        offered,
        a.markers + b.markers,
        a.cached + b.cached,
    ];
    ([first, second], row)
}

#[test]
fn isolated_tools() {
    let (native, control) = run(false);
    let (graph, row) = run(true);
    assert_eq!(native, graph);
    assert_eq!(control[..11], row[..11]);
    assert_eq!(control[12], row[12]);
    receipts::observe("sigilEditor.json", &[row]);
}
