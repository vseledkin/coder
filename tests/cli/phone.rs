//! Exercise phone routing and native workers with an isolated loopback provider.

// Rust guideline compliant 2026-08-12

use super::{Fixture, body, reply, text};
use serde_json::{Value, json};
use std::{
    fs,
    io::{BufRead, BufReader, Write},
    os::unix::process::CommandExt,
    process::{Child, Stdio},
    sync::mpsc,
    time::{Duration, Instant},
};
use tiny_http::Request;
use uuid::Uuid;
use wait_timeout::ChildExt;

const WAIT: Duration = Duration::from_secs(10);

struct Phone {
    host: Child,
    killed: bool,
    frames: mpsc::Receiver<Value>,
}

impl Drop for Phone {
    fn drop(&mut self) {
        if self.killed {
            return;
        }
        self.host.stdin.take();
        let status = self.host.wait_timeout(WAIT);
        if !matches!(status, Ok(Some(_))) {
            let _ = self.host.kill();
            let _ = self.host.wait();
        }
        if !std::thread::panicking() {
            assert!(status.unwrap().expect("host did not exit").success());
        }
    }
}

fn request(kind: &str, route: &Value, body: Value) -> Value {
    let mut frame = json!({"v":2,"id":Uuid::new_v4().to_string(),"type":kind,"body":body});
    if !route.is_null() {
        frame["workspace"] = route["workspace"].clone();
        frame["session"] = route["session"].clone();
    }
    frame
}

impl Phone {
    fn connect(f: &Fixture) -> Self {
        let mut host = f
            .cmd(&["--api-base", &f.base, "serve", "--stdio"])
            .process_group(0)
            .stdin(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .unwrap();
        let stdout = host.stdout.take().unwrap();
        let (tx, frames) = mpsc::channel();
        std::thread::spawn(move || {
            for line in BufReader::new(stdout).lines().map_while(Result::ok) {
                if tx.send(serde_json::from_str(&line).unwrap()).is_err() {
                    break;
                }
            }
        });
        let mut phone = Self {
            host,
            frames,
            killed: false,
        };
        phone.call(&request("hello", &Value::Null, json!({})), "hello");
        phone
    }

    fn call(&mut self, frame: &Value, expected: &str) -> Value {
        writeln!(self.host.stdin.as_mut().unwrap(), "{frame}").unwrap();
        self.receive(frame, expected)
    }

    // Control provider writes so only one route can advance at a time.
    fn receive(&self, frame: &Value, expected: &str) -> Value {
        let deadline = Instant::now() + WAIT;
        loop {
            let msg = self
                .frames
                .recv_timeout(deadline.saturating_duration_since(Instant::now()))
                .unwrap_or_else(|_| panic!("missing phone {expected}"));
            assert_eq!(msg["v"], 2);
            assert_eq!(msg["id"], frame["id"]);
            if frame.get("session").is_some() {
                assert_eq!(msg["session"], frame["session"]);
                assert_eq!(msg["workspace"], frame["workspace"]);
            }
            if frame["type"] == "turn.send" && expected != "error" {
                assert!(msg["seq"].as_u64().unwrap() > 0);
                assert_eq!(msg["body"]["text"], frame["body"]["text"]);
                if msg["type"] == "progress"
                    && (expected != "progress" || msg["body"]["answer"] == "")
                {
                    continue;
                }
            }
            assert_eq!(msg["type"], expected);
            return msg;
        }
    }

    fn create(&mut self, f: &Fixture, name: &str) -> Value {
        let path = f.home.path().join(name);
        fs::create_dir_all(&path).unwrap();
        let resolve = request("directory.resolve", &Value::Null, json!({"path":path}));
        let dir = self.call(&resolve, "directory");
        let create = request(
            "session.create",
            &Value::Null,
            json!({"handle":dir["body"]["handle"]}),
        );
        let session = self.call(&create, "session.created");
        for key in ["session", "workspace"] {
            assert!(session[key].is_string());
            assert_eq!(session[key], session["body"][key]);
        }
        session
    }

    fn send(&mut self, route: &Value, prompt: &str) -> Value {
        let job = request("turn.send", route, json!({"text":prompt}));
        self.call(&job, "accepted");
        job
    }

    fn cancel(&mut self, job: &Value) -> Value {
        let cancel = request("turn.cancel", job, json!({"job":job["id"]}));
        assert_eq!(
            self.call(&cancel, "cancel.requested")["body"],
            cancel["body"]
        );
        self.receive(job, "stopped")
    }

    fn history(&mut self, route: &Value) -> Value {
        let attach = request("session.attach", route, json!({"offset":0}));
        self.call(&attach, "session.attached")["body"]["entries"].take()
    }
}

fn provider(f: &Fixture, job: &Value) -> (Request, String) {
    let mut req = f
        .server
        .recv_timeout(WAIT)
        .unwrap()
        .expect("worker did not reach provider");
    assert_eq!(req.url(), "/responses");
    let input = body(&mut req)["input"].to_string();
    assert!(input.contains(job["body"]["text"].as_str().unwrap()));
    (req, input)
}

fn stream(f: &Fixture, phone: &Phone, job: &Value, fragment: &str) -> Box<dyn Write + Send> {
    let (req, _) = provider(f, job);
    let mut writer = req.into_writer();
    let delta = json!({"type":"response.output_text.delta","delta":fragment});
    write!(writer, "HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nConnection: close\r\n\r\ndata: {delta}\n\n").unwrap();
    writer.flush().unwrap();
    let progress = phone.receive(job, "progress");
    assert_eq!(progress["body"]["answer"], fragment);
    writer
}

fn finish(mut writer: Box<dyn Write + Send>, answer: &str) {
    let done = json!({"type":"response.completed","response":text(answer)});
    write!(writer, "data: {done}\n\n").unwrap();
    writer.flush().unwrap();
}

#[test]
fn parallel_streams_cancel_only_the_target_session() {
    let f = Fixture::new();
    let mut phone = Phone::connect(&f);
    let a = phone.create(&f, "left");
    let b = phone.create(&f, "right");
    assert_ne!(a["workspace"], b["workspace"]);
    let left = phone.send(&a, "left-prompt");
    let held = stream(&f, &phone, &left, "left fragment\n");
    let right = phone.send(&b, "right-prompt");
    let live = stream(&f, &phone, &right, "right fragment\n");

    let list = request("session.list", &Value::Null, json!({"offset":0}));
    assert_eq!(
        phone.call(&list, "sessions")["body"]["entries"]
            .as_array()
            .unwrap()
            .len(),
        2
    );
    let wrong = request("turn.cancel", &b, json!({"job":left["id"]}));
    phone.call(&wrong, "error");
    let mut mixed = request("session.attach", &a, json!({"offset":0}));
    mixed["session"] = b["session"].clone();
    phone.call(&mixed, "error");

    let stopped = phone.cancel(&left);
    assert_eq!(stopped["body"]["answer"], "left fragment\n");
    drop(held);
    finish(live, "right fragment\ncomplete");
    let done = phone.receive(&right, "done");
    assert_eq!(done["body"]["answer"], "right fragment\ncomplete");
    assert_eq!(phone.history(&a), json!([stopped]));
    assert_eq!(phone.history(&b), json!([done]));
}

#[test]
fn shared_workspace_serializes_sessions_and_skips_cancelled_jobs() {
    let f = Fixture::new();
    let mut phone = Phone::connect(&f);
    let a = phone.create(&f, "shared");
    let b = phone.create(&f, "shared");
    assert_eq!(a["workspace"], b["workspace"]);
    assert_ne!(a["session"], b["session"]);
    let first = phone.send(&a, "active-prompt");
    let held = stream(&f, &phone, &first, "active answer\n");
    let skip = phone.send(&b, "never-dispatch");
    let stopped = phone.cancel(&skip);
    let next = phone.send(&b, "next-prompt");
    // Attach is a barrier after scheduling, not a timing guess about worker startup.
    let queued = phone.history(&b);
    assert_eq!(queued[0], stopped);
    assert_eq!(queued[1]["id"], next["id"]);
    assert_eq!(queued[1]["type"], "accepted");
    assert!(f.server.try_recv().unwrap().is_none());
    finish(held, "active answer\nfinished");
    phone.receive(&first, "done");
    let (req, input) = provider(&f, &next);
    assert!(!input.contains("never-dispatch") && !input.contains("active-prompt"));
    reply(req, 200, text("next answer"));
    assert_eq!(
        phone.receive(&next, "done")["body"]["answer"],
        "next answer"
    );
}

#[test]
fn reconnect_replays_once_and_resumes_native_history() {
    let f = Fixture::new();
    let mut phone = Phone::connect(&f);
    let session = phone.create(&f, "resume");
    let first = phone.send(&session, "original-prompt");
    let held = stream(&f, &phone, &first, "original answer\n");
    let replay = phone.call(&first, "progress");
    assert_eq!(replay["body"]["answer"], "original answer\n");
    finish(held, "original answer\nfinished");
    let done = phone.receive(&first, "done");
    assert!(done["seq"].as_u64().unwrap() > replay["seq"].as_u64().unwrap());
    drop(phone);

    let mut phone = Phone::connect(&f);
    assert_eq!(phone.history(&session), json!([done]));
    assert_eq!(phone.call(&first, "done"), done);
    let mut conflict = first.clone();
    conflict["body"]["text"] = json!("conflicting-prompt");
    phone.call(&conflict, "error");
    let next = phone.send(&session, "follow-up-prompt");
    let (req, input) = provider(&f, &next);
    for marker in ["original-prompt", "original answer", "follow-up-prompt"] {
        assert_eq!(input.matches(marker).count(), 1);
    }
    reply(req, 200, text("follow-up answer"));
    let final_job = phone.receive(&next, "done");
    assert_eq!(phone.history(&session), json!([done, final_job]));
    let id = session["session"].as_str().unwrap();
    let transcript = f
        .read(&format!("sessions/{id}/transcript.json"))
        .to_string();
    for answer in ["original answer", "follow-up answer"] {
        assert_eq!(transcript.matches(answer).count(), 1);
    }
    assert!(f.server.try_recv().unwrap().is_none());
}

#[test]
fn exact_journal_receipt_recovers_without_dispatch() {
    let f = Fixture::new();
    let mut phone = Phone::connect(&f);
    let route = phone.create(&f, "receipt");
    let rename = |title: &str| request("session.rename", &route, json!({"title":title}));
    phone.call(&rename("Project"), "session.renamed");
    let job = phone.send(&route, "original");
    let (req, _) = provider(&f, &job);
    reply(req, 200, text("\x1b[32manswer\x1b[0m"));
    let done = phone.receive(&job, "done");
    assert_eq!(done["body"]["answer"], "answer");
    assert!(done["body"]["status"].as_str().unwrap().contains("Context"));
    phone.call(&rename("bad\ntitle"), "error");
    let renamed = phone.call(&rename("Renamed"), "session.renamed");
    let id = route["session"].as_str().unwrap();
    let native = f.read(&format!("sessions/{id}/session.json"));
    assert_eq!(native["title"], "Renamed");
    assert_eq!(native["id"], id);
    drop(phone);
    let mut evidence = vec![vec![
        u8::from(renamed["session"] == route["session"]),
        u8::from(native["title"] == renamed["body"]["title"]),
    ]];
    // Reproduce the durable boundaries of a lost completion, then a torn journal.
    // Keep the native status idle in BOTH cases: it does not prove completion.
    for exact in [true, false] {
        let db = rusqlite::Connection::open(f.home.path().join("phone/local.sqlite")).unwrap();
        assert_eq!(
            db.execute(
                "UPDATE jobs SET state='progress',answer='',seq=2 WHERE id=?",
                [job["id"].as_str().unwrap()]
            )
            .unwrap(),
            1
        );
        drop(db);
        if !exact {
            let journal = f
                .home
                .path()
                .join("sessions")
                .join(id)
                .join("log/journal.jsonl");
            let file = fs::OpenOptions::new().write(true).open(journal).unwrap();
            file.set_len(file.metadata().unwrap().len() - 1).unwrap();
        }
        let mut phone = Phone::connect(&f);
        let saved = phone.history(&route)[0].take();
        assert_eq!(saved["seq"], 3);
        assert_eq!(saved["body"]["answer"], if exact { "answer" } else { "" });
        let replay = phone.call(&job, if exact { "done" } else { "interrupted" });
        assert_eq!(saved, replay);
        evidence.push(vec![
            u8::from(exact),
            u8::from(replay["type"] == "done"),
            u8::from(replay["body"]["answer"] == "answer"),
            u8::from(f.server.try_recv().unwrap().is_some()),
        ]);
    }
    super::receipts::observe("phoneCompletion.json", &evidence);
}

#[test]
fn interruption_requires_exact_confirmation_before_followup() {
    let f = Fixture::new();
    let mut phone = Phone::connect(&f);
    let a = phone.create(&f, "paused");
    let b = phone.create(&f, "independent");
    let held = phone.send(&a, "never rerun");
    let writer = stream(&f, &phone, &held, "partial\n");
    let next = phone.send(&a, "after confirmation");
    // Stop the isolated process group during the stream. No worker may
    // accidentally turn the interruption into a clean Stop on EOF.
    let pid = nix::unistd::Pid::from_raw(phone.host.id() as i32);
    nix::sys::signal::killpg(pid, nix::sys::signal::Signal::SIGKILL).unwrap();
    assert!(!phone.host.wait().unwrap().success());
    phone.killed = true;
    drop(phone);
    drop(writer);
    let mut reopened = Phone::connect(&f);
    let paused = reopened.history(&a);
    assert_eq!(paused[0]["type"], "interrupted");
    assert_eq!(paused[1]["type"], "accepted");
    let ack = |route: &Value| request("turn.resolve", route, json!({"job":held["id"]}));
    reopened.call(&ack(&b), "error");
    assert_eq!(reopened.history(&a), paused);
    let other = reopened.send(&b, "elsewhere");
    let (req, _) = provider(&f, &other);
    reply(req, 200, text("independent answer"));
    reopened.receive(&other, "done");
    reopened.call(&ack(&a), "turn.resolved");
    let resolved = reopened.receive(&held, "resolved");
    let (req, _) = provider(&f, &next);
    reply(req, 200, text("finished"));
    reopened.receive(&next, "done");
    reopened.call(&ack(&a), "turn.resolved");
    assert_eq!(reopened.receive(&held, "resolved"), resolved);
    assert!(f.server.try_recv().unwrap().is_none());
}
