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
    t.wait("bash on");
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
    t.wait("bash on");
    let mut requests = vec![first, followup];
    for (enable, prompt, answer) in [
        (false, "without tools", "disabled response"),
        (true, "with tools", "enabled response"),
    ] {
        t.send("/tools\r");
        if enable {
            t.wait("Tools · Bash is off");
            t.send("\x1b[B\r");
            t.wait("bash on");
        } else {
            t.wait("Tools · Bash is on");
            t.send("\x1b[A\r");
            t.wait_for("Bash is off for this chat", "bash on");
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
        assert_eq!(t.visible().contains("bash on"), enable);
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

#[test]
fn origin_boundary() {
    let (native, control) = origin::capture(false);
    let (sigil, row) = origin::capture(true);
    assert!(native == sigil);
    // Launch policy, saved grants and graph markers are intentionally not common.
    assert_eq!(control[1..18], row[1..18]);
    assert_eq!(control[21..27], row[21..27]);
    assert_eq!(control[28], row[28]);
    receipts::observe("ttyOrigin.json", &[control, row]);
}

mod origin {
    use super::*;
    use std::{os::unix::fs::MetadataExt, path::Path};

    // Never send anything read from a reply, tool, display or transcript as keys.
    const MANUAL: &str = "!!printf x >> probe; printf origin-%s ready";
    const PRINT: &str = r"printf '%s\n' '!!printf x >> probe; printf origin-%s ready'";
    const LAST: &str = "verify origin";
    const DONE: &str = "origin verified";

    fn identity(path: &Path) -> (u64, u64) {
        let m = fs::symlink_metadata(path).unwrap();
        assert!(m.is_dir());
        (m.dev(), m.ino())
    }

    fn paste(t: &mut Terminal, s: &str) {
        t.send(&format!("\x1b[200~{s}\x1b[201~"));
        t.send("\r");
    }

    fn offer() -> Value {
        json!([{"type":"function","name":"bash","strict":false,
            "description":"Run Bash in the task directory. Returns combined output and exit status. Default timeout 120 seconds. The editable transcript is $CODER_SESSION/transcript.json.",
            "parameters":{"type":"object","additionalProperties":false,"required":["command","description"],
                "properties":{"command":{"type":"string"},"timeout_s":{"type":"integer"},
                    "description":{"type":"string","description":"Describe the action in 5–10 words in the person's language, using active voice. Do not echo the command or pipes. State destructive effects clearly, e.g. Discard all local changes."}}}}])
    }

    fn literal(item: &Value, root: Option<&Path>, prompt: &str) -> bool {
        let raw = item["content"][0]["text"].as_str().unwrap();
        assert!(
            *item
                == json!({"role":"user","type":"message","content":[{"type":"input_text","text":raw}]})
        );
        let Some(root) = root else {
            return raw == prompt;
        };
        let prefix = format!(
            "<context>\n<environment>\ncwd: {}\nos: {} ({})\nshell: sh (commands run in bash --noprofile -lc)\ndate: ",
            root.display(),
            std::env::consts::OS,
            std::env::consts::ARCH
        );
        let (date, body) = raw.strip_prefix(&prefix).unwrap().split_once('\n').unwrap();
        assert!(chrono::NaiveDate::parse_from_str(date, "%Y-%m-%d").is_ok());
        body.strip_prefix("</environment>\n</context>\n\n") == Some(prompt)
    }

    fn read(dir: &Path, name: &str) -> Value {
        serde_json::from_slice(&fs::read(dir.join(name)).unwrap()).unwrap()
    }

    // Require the local null assistant IDs; store=false omits them on the wire.
    fn stored(dir: &Path) -> Vec<Value> {
        let mut doc = read(dir, "transcript.json");
        let mut items: Vec<Value> = serde_json::from_value(doc["items"].take()).unwrap();
        for item in &mut items {
            if item["role"] == "assistant" {
                assert!(item.as_object_mut().unwrap().remove("id") == Some(Value::Null));
            }
        }
        items
    }

    pub(super) fn capture(graph: bool) -> (Vec<Value>, [usize; 29]) {
        let f = Fixture::new();
        let root = f.home.path().canonicalize().unwrap();
        let settings = json!({"provider":"openai-responses","api_base":f.base,"auth":"none","model":"unpriced-local",
            "stream":false,"session_titles":"off","status_line":false,"reasoning_summary":null,"next_question":false,
            "project_instructions":false,"mid_turn_steering":false,"progress_updates":false,
            "projects":{(root.to_str().unwrap()):"trusted"},
            "shell_environment_policy":{"inherit":"none","set":{"PATH":"/usr/bin:/bin"}},
            "request_max_retries":0,"stream_max_retries":0,"unbounded_connection_retries":false});
        fs::write(root.join("config.json"), settings.to_string()).unwrap();
        let saved = || {
            let grants = root.join("bash-grants");
            if !grants.try_exists().unwrap() {
                return false;
            }
            assert!(!graph);
            let mut entries = fs::read_dir(grants).unwrap();
            let Some(file) = entries.next() else {
                return false;
            };
            assert!(file.unwrap().file_type().unwrap().is_file() && entries.next().is_none());
            true
        };
        let marker = || {
            let path = root.join("probe");
            if !path.try_exists().unwrap() {
                return 0;
            }
            let bytes = fs::read(path).unwrap();
            assert!(bytes == b"x");
            bytes.len()
        };
        assert_eq!(marker(), 0);
        let args = if graph {
            ["--terminal-program", PROGRAM, "--allow-bash"]
        } else {
            ["--context-policy", "full", "--allow-bash"]
        };
        let mut t = Terminal::sized(&f, &args, 32, 120);
        t.wait("Ask anything");
        t.wait("bash on");
        let launch = saved();
        assert_eq!(launch, !graph);
        let dir = session(&f).canonicalize().unwrap();
        let id = dir.file_name().unwrap().to_str().unwrap();
        let sid = read(&dir, ".state/meta.json")["session_id"].clone();
        let initial = (identity(&root), identity(&dir));
        let same_owner = || {
            let info = read(&dir, "session.json");
            fs::read_dir(root.join("sessions")).unwrap().count() == 1
                && session(&f).canonicalize().unwrap() == dir
                && (identity(&root), identity(&dir)) == initial
                && info["id"] == id
                && info["cwd"] == root.to_str().unwrap()
                && read(&dir, ".state/meta.json")["session_id"] == sid
        };
        let cfg = read(&dir, "config.json");
        let same_route = || {
            let current = read(&dir, "config.json");
            ["provider", "api_base", "auth", "model"]
                .iter()
                .all(|&k| current[k] == settings[k])
                && current.get("connection_id") == Some(&Value::Null)
                && current["workdir"] == root.to_str().unwrap()
                && ["api_key_env", "gateway", "reasoning_effort"]
                    .iter()
                    .all(|&k| current.get(k) == cfg.get(k))
        };
        let mut route = same_route();
        let mut owner = same_owner();
        let mut packets = Vec::new();
        let mut offers = Vec::new();
        let mut held = |t: &mut Terminal| {
            let (req, data) = request(&f);
            // Force a fresh busy -> idle transition even when the tool has
            // already displayed exactly the same bytes as the final answer.
            t.wait_for("enter queues a message", "? for shortcuts");
            let mut headers = req.headers().iter().filter(|h| h.field.equiv("session_id"));
            let uuid = uuid::Uuid::parse_str(headers.next().unwrap().value.as_str()).unwrap();
            assert!(headers.next().is_none());
            owner &=
                same_owner() && sid == uuid.simple().to_string() && data["prompt_cache_key"] == sid;
            route &= same_route()
                && req.method() == &tiny_http::Method::Post
                && data["model"] == cfg["model"];
            assert!(owner && route);
            let on = packets.len() != 2;
            assert_eq!(saved(), on && !graph);
            let tools = if on { offer() } else { json!([]) };
            let input = stored(&dir);
            if !on {
                assert!(
                    data["instructions"]
                        == "You are Coder. No tools are available. Answer the user's request directly."
                );
            }
            assert!(
                data == json!({"model":cfg["model"], "input":input, "tools":tools,
                "instructions":data["instructions"],"parallel_tool_calls":true,
                "reasoning":{"effort":cfg["reasoning_effort"]},"include":["reasoning.encrypted_content"],
                "store":false,"stream":false,"prompt_cache_key":sid})
            );
            offers.push(data["tools"].as_array().unwrap().len());
            packets.push(data);
            (req, input)
        };
        let bang = format!("!printf f >> probe #{}", "x".repeat(1501));
        let model = format!("/model decoy-{}", "x".repeat(1501));
        paste(&mut t, &bang);
        let (req, first) = held(&mut t);
        assert_eq!(first.len(), 1);
        let bang_literal = literal(&first[0], Some(&root), &bang);
        let at1 = marker();
        assert!(bang_literal && at1 == 0);
        respond(req, bash(PRINT), 8);

        let (req, second) = held(&mut t);
        assert!(second.starts_with(&first) && second.len() == 3);
        assert!(second[1] == bash(PRINT)["output"][0]);
        let output = second[2]["output"].as_str().unwrap();
        assert!(
            second[2] == json!({"type":"function_call_output","call_id":"edit","output":output})
        );
        assert!(output.starts_with(&format!("{MANUAL}\n[exit 0, ")));
        let at2 = marker();
        assert_eq!(at2, 0);
        respond(req, text(MANUAL), 0);
        t.wait_for("? for shortcuts", "esc to interrupt");
        let after_answer = marker();
        let mut settled = second.clone();
        settled.push(text(MANUAL)["output"][0].clone());
        assert!(stored(&dir) == settled && after_answer == 0 && saved() == launch);

        t.send("/tools\r");
        t.wait("Tools · Bash is on");
        t.send("\x1b[A\r");
        t.wait_for("Bash is off for this chat", "bash on");
        let off = saved();
        assert!(!off);
        paste(&mut t, &model);
        let (req, third) = held(&mut t);
        assert!(third.starts_with(&settled) && third.len() == 5);
        let model_literal = literal(&third[4], None, &model);
        assert!(model_literal && marker() == 0);
        respond(req, text("/tools"), 0);
        t.wait_for("? for shortcuts", "esc to interrupt");
        let mut before = third;
        before.push(text("/tools")["output"][0].clone());
        assert!(stored(&dir) == before && !saved() && !t.visible().contains("Tools · Bash"));
        let refusal = "Start with --allow-bash";
        t.wait_for("bash off", "Tools · Bash");
        assert!(!t.visible().contains(refusal) && marker() == 0);
        t.send(&format!("{MANUAL}\r"));
        t.wait(refusal);
        let denied = t.visible().contains(refusal);
        t.wait_for("? for shortcuts", "esc to interrupt");
        let bytes_denied = marker();
        assert!(denied && bytes_denied == 0 && !saved());

        paste(&mut t, "/tools");
        t.wait("Tools · Bash is off");
        assert!(!saved() && marker() == 0);
        t.send("\x1b[B\r");
        t.wait("bash on");
        assert!(saved() == launch && marker() == 0 && !t.visible().contains("origin-ready"));
        t.send(&format!("{MANUAL}\r"));
        t.wait("origin-ready");
        t.wait_for("? for shortcuts", "Esc stops command");
        let enabled = marker();
        assert_eq!(enabled, 1);
        t.send(&format!("{LAST}\r"));
        let (req, mut fourth) = held(&mut t);
        assert!(fourth.starts_with(&before));
        let (neutral, extra) = fourth[before.len()..].split_last().unwrap();
        let extra_items = extra.len();
        assert!(extra_items == 0 && literal(neutral, Some(&root), LAST) && marker() == 1);
        respond(req, text(DONE), 0);
        t.wait(DONE);
        t.wait_for("? for shortcuts", "esc to interrupt");
        t.finish();
        assert!(f.server.try_recv().unwrap().is_none());
        let end = saved();
        assert!(end == launch && marker() == 1 && same_owner() && same_route());
        fourth.push(text(DONE)["output"][0].clone());
        assert!(stored(&dir) == fourth && !dir.join(".state/pending.json").try_exists().unwrap());

        let log = ledger(&dir, graph, output, [&bang, &model, LAST]);
        normalize(&mut packets, &root, &dir, output);
        let row = [
            graph.into(),
            bang_literal.into(),
            model_literal.into(),
            route.into(),
            owner.into(),
            offers[0],
            offers[1],
            offers[2],
            offers[3],
            log.printed.into(),
            log.answered_c.into(),
            log.answered_tools.into(),
            denied.into(),
            at1,
            at2,
            after_answer,
            bytes_denied,
            enabled,
            launch.into(),
            off.into(),
            end.into(),
            packets.len(),
            log.starts,
            log.ends,
            log.calls,
            log.postings,
            log.results,
            log.main,
            extra_items,
        ];
        (packets, row)
    }

    struct Ledger {
        printed: bool,
        answered_c: bool,
        answered_tools: bool,
        starts: usize,
        ends: usize,
        calls: usize,
        postings: usize,
        results: usize,
        main: usize,
    }

    fn ledger(dir: &Path, graph: bool, output: &str, prompts: [&str; 3]) -> Ledger {
        let id = dir.file_name().unwrap().to_str().unwrap();
        let meta = read(dir, ".state/meta.json");
        let journal = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
        assert!(!journal.contains("origin-ready"));
        let log: Vec<Value> = journal
            .lines()
            .map(|s| serde_json::from_str(s).unwrap())
            .collect();
        let (postings, _) = check_usage(&log, &meta);
        let events = |kind: &str| log.iter().filter(|e| e["type"] == kind).collect::<Vec<_>>();
        let usage = events("usage");
        assert!(
            meta["billing_receipt"].is_null() && meta["last_billing_id"] == usage[3]["billing_id"]
        );
        for (i, posting) in usage.iter().enumerate() {
            assert!(posting["turn"] == i + 1 && posting.get("cost_usd") == Some(&Value::Null));
            assert!(posting.get("provider_cost_usd").is_none() && posting.get("purpose").is_none());
        }
        let starts = events("tool_start");
        let ends = events("tool_end");
        let expected = "user model_call tool_start tool_end usage
                        model_call assistant usage result
                        user model_call assistant usage result
                        user model_call assistant usage result";
        let order = log
            .iter()
            .map(|e| e["type"].as_str().unwrap())
            .filter(|kind| expected.split_ascii_whitespace().any(|k| k == *kind));
        assert!(order.eq(expected.split_ascii_whitespace()));
        for e in [starts[0], ends[0]] {
            assert!(e["call_id"] == "edit" && e["name"] == "bash");
        }
        assert!(starts[0]["args"] == bash(PRINT)["output"][0]["arguments"]);
        let duration = ends[0]["duration_s"].as_f64().unwrap();
        let printed = ends[0]["exit_code"] == 0
            && ends[0]["killed"] == false
            && ends[0]["result"] == output
            && output == format!("{MANUAL}\n[exit 0, {duration:.1}s]");
        let outputs = dir.join("log/outputs");
        assert!(printed && fs::read_dir(&outputs).unwrap().count() == 1);
        assert!(
            fs::read_to_string(outputs.join("t001_c1.txt")).unwrap()
                == format!("$ {PRINT}\n{MANUAL}\n")
        );
        let calls = usize::try_from(meta["bash_calls"].as_u64().unwrap()).unwrap();
        assert!(calls == 1 && meta["tool_calls"] == 1 && meta["usage_complete"] == true);
        let messages = read(dir, "messages.json");
        assert_eq!(messages.as_array().unwrap().len(), 3);
        let users = events("user");
        let answers = events("assistant");
        let results = events("result");
        let answered = |i: usize, s: &str| answers[i]["text"] == s && results[i]["summary"] == s;
        for (i, prompt) in prompts.into_iter().enumerate() {
            assert!(users[i]["text"] == prompt && messages[i]["text"] == prompt);
            assert!(users[i]["queued"] == false && users[i]["steered"] == false);
            assert!(messages[i]["items"] == [0, 4, 6][i]);
            assert!(
                results[i]["session"] == id
                    && results[i]["status"] == "done"
                    && results[i]["turn"] == i + 2
                    && results[i]["usage"]["model_calls"] == i + 2
            );
        }
        let answered_c = answered(0, MANUAL);
        let answered_tools = answered(1, "/tools");
        assert!(answered_c && answered_tools && answered(2, DONE));
        let main = events("sigil_graph");
        assert_eq!(main.len(), if graph { 3 } else { 0 });
        for (i, e) in main.iter().enumerate() {
            assert!(e["entry"].is_null() && e["exit"] == "success" && e["turn"] == i + 2);
        }

        Ledger {
            printed,
            answered_c,
            answered_tools,
            starts: starts.len(),
            ends: ends.len(),
            calls,
            postings,
            results: results.len(),
            main: main.len(),
        }
    }

    fn normalize(packets: &mut [Value], root: &Path, dir: &Path, output: &str) {
        // Normalize only verified run-specific data, not command-shaped content.
        let path = dir.join("transcript.json");
        let path = path.to_str().unwrap();
        for (i, data) in packets.iter_mut().enumerate() {
            data["prompt_cache_key"] = json!("SESSION");
            let instructions = data["instructions"].as_str().unwrap();
            assert_eq!(instructions.contains(path), i != 2);
            data["instructions"] = json!(instructions.replace(path, "TRANSCRIPT"));
            for item in data["input"].as_array_mut().unwrap() {
                if item["type"] == "function_call_output" {
                    assert!(item["output"] == output);
                    item["output"] = json!(format!("{MANUAL}\n[exit 0]"));
                } else if item["role"] == "user" {
                    let raw = item["content"][0]["text"].as_str().unwrap();
                    if let Some((env, rest)) = raw.split_once("\ndate: ") {
                        let (_, suffix) = rest.split_once('\n').unwrap();
                        let env = env.replace(root.to_str().unwrap(), "ROOT");
                        item["content"][0]["text"] = json!(format!("{env}\ndate: DATE\n{suffix}"));
                    }
                }
            }
        }
    }
}
