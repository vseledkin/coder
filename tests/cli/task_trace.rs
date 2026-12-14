//! The standalone runner must leave a recoverable call history outside the task.

// Rust guideline compliant 2026-08-12

use super::{Fixture, body, design::observe, reply, success, text};
use serde_json::{Value, json};
use std::{
    fs,
    io::Write,
    os::unix::fs::{PermissionsExt, symlink},
    path::{Path, PathBuf},
};

fn task(f: &Fixture) -> PathBuf {
    let root = f.home.path().join("batch");
    fs::create_dir(&root).unwrap();
    fs::write(
        root.join("config.json"),
        json!({"model":"custom","api_base":f.base,"workdir":"workspace"}).to_string(),
    )
    .unwrap();
    f.home.path().join(".batch.trace")
}

fn submit(f: &Fixture, prompt: &str) -> Value {
    let proc = f
        .cmd(&["run-session", "batch", "--message", prompt])
        .spawn()
        .unwrap();
    let mut req = f.request("/responses");
    let sent = body(&mut req);
    reply(req, 200, text("reply"));
    success(proc);
    sent
}

fn records(path: &Path) -> Vec<Value> {
    fs::read_to_string(path)
        .unwrap()
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect()
}

#[test]
fn standalone_trace_preserves_requests_after_interrupted_appends() {
    let mut rows = Vec::new();
    for (case, tail) in [b"".as_slice(), br#"{"n":"#, b"{\"h\":\"\xf0\x9f"]
        .into_iter()
        .enumerate()
    {
        let f = Fixture::new();
        let dir = task(&f);
        let requests = dir.join("requests.jsonl");
        let blobs = dir.join("blobs.jsonl");
        let first = submit(&f, "one");
        for path in [&requests, &blobs] {
            assert_eq!(path.metadata().unwrap().permissions().mode() & 0o777, 0o600);
            let mut bytes = fs::read(path).unwrap();
            if case == 0 {
                assert_eq!(bytes.pop(), Some(b'\n'));
            } else {
                bytes.extend(tail);
            }
            fs::write(path, bytes).unwrap();
        }
        let second = submit(&f, "two");
        let summary = success(
            f.cmd(&["trace", "--task", "batch", "--verify"])
                .spawn()
                .unwrap(),
        );
        assert!(summary.contains("2 of 2"), "{summary}");
        let request = success(
            f.cmd(&["trace", "--task", "batch", "--request", "2"])
                .spawn()
                .unwrap(),
        );
        assert_eq!(serde_json::from_str::<Value>(&request).unwrap(), second);
        let mut values = std::collections::HashMap::new();
        for blob in records(&blobs) {
            assert!(
                values
                    .insert(blob["h"].as_str().unwrap().to_owned(), blob["v"].clone())
                    .is_none()
            );
        }
        let log = records(&requests);
        assert_eq!(log.len(), 4);
        let mut ids = Vec::new();
        for (index, sent) in [first, second].into_iter().enumerate() {
            let request = &log[2 * index];
            let response = &log[2 * index + 1];
            assert_eq!(request["kind"], "request");
            assert_eq!(response["ok"], true);
            assert_eq!(response["n"], request["n"]);
            let keep = request["keep"].as_u64().unwrap();
            let add = request["add"].as_array().unwrap();
            ids.truncate(keep as usize);
            ids.extend(add.iter().map(|h| h.as_str().unwrap()));
            let mut rebuilt = values[request["frame"].as_str().unwrap()].clone();
            rebuilt["input"] = Value::Array(ids.iter().map(|&h| values[h].clone()).collect());
            assert_eq!(rebuilt, sent);
            rows.push(vec![
                case as u64,
                request["n"].as_u64().unwrap(),
                keep,
                add.len() as u64,
                request["items"].as_u64().unwrap(),
            ]);
        }
        assert!(!f.home.path().join("batch/log/requests.jsonl").exists());
        assert!(!f.home.path().join("trace").exists());
    }
    observe("traceResume.json", &rows);
}

#[test]
fn standalone_trace_never_follows_a_link_or_hides_completed_corruption() {
    for name in ["folder", "requests.jsonl", "blobs.jsonl"] {
        let f = Fixture::new();
        let dir = task(&f);
        let other = f.home.path().join("other");
        if name == "folder" {
            fs::create_dir(&other).unwrap();
            symlink(&other, &dir).unwrap();
        } else {
            fs::create_dir(&dir).unwrap();
            fs::write(&other, "private").unwrap();
            symlink(&other, dir.join(name)).unwrap();
        }
        submit(&f, "first");
        if name == "folder" {
            assert_eq!(fs::read_dir(other).unwrap().count(), 0);
        } else {
            assert_eq!(fs::read_to_string(other).unwrap(), "private");
        }
    }
    let f = Fixture::new();
    let first = f.task(&[]);
    reply(f.request("/responses"), 200, text("ok"));
    success(first);
    let file = fs::read_dir(f.home.path().join("trace"))
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path()
        .join("requests.jsonl");
    let mut data = fs::read(&file).unwrap();
    data.extend(b"{\"n\":");
    fs::write(&file, &data).unwrap();
    assert!(success(f.cmd(&["trace", "--verify"]).spawn().unwrap()).contains("1 of 1"));
    assert_eq!(fs::read(&file).unwrap(), data);
    fs::OpenOptions::new()
        .append(true)
        .open(&file)
        .unwrap()
        .write_all(b"\n")
        .unwrap();
    assert!(!f.cmd(&["trace", "--verify"]).status().unwrap().success());
}

#[test]
fn classifier_refusal_is_linked_to_the_request_without_replaying_discarded_blocks() {
    let f = Fixture::new();
    let dir = task(&f);
    let proc = f
        .cmd(&["run-session", "batch", "--message", "test"])
        .spawn()
        .unwrap();
    reply(
        f.request("/responses"),
        200,
        json!({"status":"completed",
            "refusal":{"type":"refusal","category":"fixture","message":"secret details"},
            "output":[{"type":"message","content":"discarded text"},{"type":"function_call","name":"bash","arguments":"discarded command"}]
        }),
    );
    success(proc);
    let log = records(&dir.join("requests.jsonl"));
    let note = log.iter().find(|row| row["kind"] == "refusal").unwrap();
    assert_eq!(note["n"], 1);
    assert_eq!(note["category"], "fixture");
    assert_eq!(note["discarded_blocks"], 2);
    for path in ["batch/log/journal.jsonl", "batch/transcript.json"] {
        let saved = fs::read_to_string(f.home.path().join(path)).unwrap();
        for private in ["secret details", "discarded text", "discarded command"] {
            assert!(!saved.contains(private));
        }
    }
}
