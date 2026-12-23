//! A busy task rejects new input and recovers its interrupted owner's prompt.

// Rust guideline compliant 2026-08-12

use super::{Fixture, body, design::observe, header, reply, text};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs,
    os::unix::process::ExitStatusExt,
    path::{Path, PathBuf},
    process::Child,
    time::{Duration, SystemTime},
};
use wait_timeout::ChildExt;

const PROGRAM: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl");
const OWNER: &str = "recover this owner input";
const LOSER: &str = "reject this contender input";
const ANSWER: &str = "recovered answer";

// A failed assertion must not strand a runner waiting for the mock provider.
struct Runner(Child);

impl Drop for Runner {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

impl Runner {
    fn finish(mut self) -> (i32, Value) {
        let status = self
            .0
            .wait_timeout(Duration::from_secs(7))
            .unwrap()
            .expect("task did not exit");
        let stdout = std::io::read_to_string(self.0.stdout.take().unwrap()).unwrap();
        let events = records(&stdout);
        let result = events.last().unwrap();
        assert_eq!(result["type"], "result");
        assert_eq!(events.iter().filter(|e| e["type"] == "result").count(), 1);
        (status.code().unwrap(), result.clone())
    }
}

fn records(log: &str) -> Vec<Value> {
    log.lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect()
}

// Include the sibling trace, directory entries, and same-content rewrites.
fn snapshot(root: &Path) -> BTreeMap<PathBuf, (SystemTime, Vec<u8>)> {
    let mut files = BTreeMap::new();
    for entry in fs::read_dir(root).unwrap() {
        let path = entry.unwrap().path();
        let meta = path.symlink_metadata().unwrap();
        let bytes = if meta.is_dir() {
            files.extend(snapshot(&path));
            Vec::new()
        } else {
            assert!(meta.is_file());
            fs::read(&path).unwrap()
        };
        files.insert(path, (meta.modified().unwrap(), bytes));
    }
    files
}

fn exercise(graph: bool) -> (Value, Vec<u64>) {
    let f = Fixture::new();
    let home = f.home.path();
    let dir = home.join("batch");
    fs::create_dir(&dir).unwrap();
    let config = json!({
        "provider":"openai-responses", "api_base":f.base, "auth":"none",
        "model":"unpriced-local", "stream":false, "workdir":".", "max_turns":1,
        "context_policy":"full", "mid_turn_steering":false, "request_max_retries":0
    });
    fs::write(dir.join("config.json"), config.to_string()).unwrap();
    let launch = |message: Option<&str>| {
        let mut cmd = f.cmd(&["run-session", "batch"]);
        if graph {
            cmd.args(["--program", PROGRAM]);
        }
        cmd.arg("--json");
        if let Some(message) = message {
            cmd.args(["--message", message]);
        }
        Runner(cmd.spawn().unwrap())
    };
    let request = || {
        let mut req = f.request("/responses");
        assert!(header(&req, "Authorization").is_none());
        let wire = body(&mut req);
        assert_eq!(wire["model"], "unpriced-local");
        assert_eq!(wire["stream"], false);
        assert_eq!(wire["tools"], json!([]));
        (req, wire)
    };
    let journal = || records(&fs::read_to_string(dir.join("log/journal.jsonl")).unwrap());
    let result_file = dir.join("log/result.md");
    let mut owner = launch(Some(OWNER));
    let (pending, first) = request();
    assert_eq!(first["input"].as_array().unwrap().len(), 1);
    assert_eq!(first["input"][0]["content"][0]["text"], OWNER);
    assert_eq!(f.read("batch/transcript.json")["items"], first["input"]);
    let before = snapshot(home);
    let (busy, error) = launch(Some(LOSER)).finish();
    assert_eq!(busy, 2);
    assert_eq!(error["status"], "error");
    assert!(
        error["summary"]
            .as_str()
            .unwrap()
            .contains("already in use")
    );
    let unchanged = before == snapshot(home);
    assert!(unchanged, "busy contender changed the fixture");
    assert!(f.server.try_recv().unwrap().is_none());
    let cut = journal();
    for kind in ["usage", "sigil_graph", "result"] {
        assert!(!cut.iter().any(|e| e["type"] == kind));
    }
    assert!(!result_file.try_exists().unwrap());
    owner.0.kill().unwrap();
    assert_eq!(owner.0.wait().unwrap().signal(), Some(nix::libc::SIGKILL));
    drop(pending);

    assert!(!dir.join("task.md").try_exists().unwrap());
    let restart = launch(None);
    let (req, mut sent) = request();
    assert_eq!(sent, first);
    let input = sent["input"].to_string();
    let copies = input.matches(OWNER).count();
    let rejected = input.matches(LOSER).count();
    assert_eq!((copies, rejected), (1, 0));
    let mut answer = text(ANSWER);
    answer["usage"] = json!({
        "input_tokens":40, "output_tokens":2, "input_tokens_details":{"cached_tokens":8}
    });
    reply(req, 200, answer);
    let (code, result) = restart.finish();
    assert_eq!(code, 0);
    assert_eq!(result["status"], "done");
    assert_eq!(result["summary"], ANSWER);
    assert!(f.server.try_recv().unwrap().is_none());
    let done = result_file.try_exists().unwrap();
    let published = fs::read_to_string(result_file).unwrap();
    assert_eq!(published.trim(), format!("# done\n\n{ANSWER}"));
    let saved = f.read("batch/transcript.json");
    let items = saved["items"].as_array().unwrap();
    assert_eq!(items.len(), 2);
    assert_eq!(items[0], sent["input"][0]);
    assert_eq!(items[1]["role"], "assistant");
    assert_eq!(items[1]["content"][0]["text"], ANSWER);
    assert!(!home.join("bash-grants").try_exists().unwrap());
    assert!(!dir.join(".state/pending.json").try_exists().unwrap());
    let lock = fs::File::open(dir.join(".state/session.lock")).unwrap();
    lock.try_lock().unwrap();

    let trace_file = home.join(".batch.trace/requests.jsonl");
    let trace = records(&fs::read_to_string(trace_file).unwrap());
    let requests = trace.iter().filter(|e| e["kind"] == "request").count();
    assert_eq!(requests, 2);
    assert_eq!(trace.len(), 3);
    assert_eq!(trace[2]["kind"], "response");
    assert_eq!(trace[2]["ok"], true);
    assert_eq!(trace[2]["n"], trace[1]["n"]);
    let log = journal();
    assert!(log.starts_with(&cut));
    let events = |kind: &str| log.iter().filter(|e| e["type"] == kind).collect::<Vec<_>>();
    assert_eq!(events("model_call").len(), requests);
    assert_eq!(events("user").len(), 1);
    assert_eq!(events("result"), [&result]);
    let markers = events("sigil_graph");
    assert_eq!(markers.len(), usize::from(graph));
    if graph {
        assert_eq!(markers[0]["exit"], "success");
    }
    let usage = events("usage");
    assert_eq!(usage.len(), 1);
    assert_eq!(usage[0]["cache_measured"], true);
    assert_eq!(usage[0].get("cost_usd"), Some(&Value::Null));
    assert_eq!(usage[0]["request"], trace[2]["n"]);
    assert!(usage[0]["billing_id"].is_string());
    let meta = f.read("batch/.state/meta.json");
    assert_eq!(meta["status"], "done");
    assert_eq!(meta["finish_summary"], ANSWER);
    assert_eq!(meta["session_id"], sent["prompt_cache_key"]);
    assert_eq!(meta["last_billing_id"], usage[0]["billing_id"]);
    assert!(meta["billing_receipt"].is_null());
    assert_eq!(meta["model_calls"], 1);
    for counts in [usage[0], &meta, &result["usage"]] {
        assert_eq!(counts["usage_complete"], true);
        assert_eq!(counts["input_tokens"], 40);
        assert_eq!(counts["output_tokens"], 2);
        assert_eq!(counts["cached_tokens"], 8);
        assert_eq!(counts["cache_write_tokens"], 0);
        assert_eq!(counts["cost_known"], false);
    }
    let row = vec![
        busy as u64,
        unchanged.into(),
        requests as u64,
        copies as u64,
        rejected as u64,
        sent["tools"].as_array().unwrap().len() as u64,
        usage.len() as u64,
        usage[0]["cached_tokens"].as_u64().unwrap(),
        markers.len() as u64,
        done.into(),
    ];
    sent["prompt_cache_key"] = json!("SESSION");
    (sent, row)
}

#[test]
fn busy() {
    let (native, mut control) = exercise(false);
    let (selected, row) = exercise(true);
    assert_eq!(selected, native);
    // Only the selected controller publishes a graph marker.
    control[8] += 1;
    assert_eq!(row, control);
    observe("sigilTaskLease.json", &[row]);
}
