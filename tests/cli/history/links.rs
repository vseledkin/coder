//! Imported session links must never redirect management or exports.

// Rust guideline compliant 2026-08-12

use super::{Fixture, saved};
use serde_json::json;
use std::{fs, os::unix::fs::symlink};

#[test]
fn session_management_rejects_linked_roots_locks_and_traces() {
    for name in [
        "sessions",
        "sessions/saved",
        "sessions/saved/.state",
        "sessions/saved/.state/session.lock",
        "trash",
        "trash/saved",
        "trace",
        "trace/saved",
    ] {
        let f = Fixture::new();
        let root = f.home.path();
        let dir = saved(&f, "saved", json!([{"time": 1}]), json!({}), json!([]));
        let link = root.join(name);
        let other = root.join("unrelated");
        fs::create_dir_all(link.parent().unwrap()).unwrap();
        if link.exists() {
            fs::rename(&link, &other).unwrap();
        } else if !name.ends_with("session.lock") && name != "trash/saved" {
            fs::create_dir(&other).unwrap();
        }
        symlink(&other, &link).unwrap();
        if name == "sessions" {
            let list = f.cmd(&["sessions", "list", "--all"]).output().unwrap();
            assert!(!list.status.success());
            assert!(list.stdout.is_empty());
        }
        let result = f
            .cmd(&["sessions", "rm", "saved", "--yes"])
            .output()
            .unwrap();
        assert!(!result.status.success(), "{name}");
        assert!(link.is_symlink(), "{name}");
        assert!(dir.join("session.json").is_file(), "{name}");
        assert!(!dir.join(".trashed-at").exists(), "{name}");
        if name.starts_with("sessions") {
            assert!(!dir.join(".state/session.lock").exists(), "{name}");
        }
    }
}

#[test]
fn exports_never_publish_linked_session_data() {
    for (name, output) in [
        ("session.json", "out.md"),
        ("config.json", "out.html"),
        ("messages.json", "out.md"),
        (".state/meta.json", "out.html"),
        ("transcript.json", "out.json"),
        ("transcript.json", "out.html"),
        ("log", "out.html"),
        ("log/journal.jsonl", "out.md"),
    ] {
        let f = Fixture::new();
        let root = f.home.path();
        let dir = saved(
            &f,
            "saved",
            json!([]),
            json!({}),
            json!([{"role":"user","content":"unrelated"}]),
        );
        let link = dir.join(name);
        let other = root.join("unrelated");
        fs::rename(&link, &other).unwrap();
        symlink(&other, &link).unwrap();
        let result = f
            .cmd(&["sessions", "export", "saved", "-o", output])
            .output()
            .unwrap();
        assert!(!result.status.success(), "{name}");
        assert!(result.stdout.is_empty(), "{name}");
        assert!(!root.join(output).exists(), "{name}");
        assert!(link.is_symlink(), "{name}");
    }
}

#[test]
fn reopen_rejects_redirected_or_blocking_artifacts() {
    use nix::{sys::stat::Mode, unistd::mkfifo};
    use std::time::{Duration, Instant};

    let mut rows = Vec::new();
    for fork in [false, true] {
        // Missing logs are allowed for older sessions.
        for (case, (name, kind)) in [
            ("log", "link"),
            ("log/journal.jsonl", "link"),
            ("prompt.md", "link"),
            ("log/outputs", "link"),
            ("task.md", "link"),
            ("log/journal.jsonl", "fifo"),
            ("prompt.md", "fifo"),
            ("transcript.json", "fifo"),
            (".state/checkpoint.json", "fifo"),
            (".state/pending.json", "link"),
            (".state/transcript.last_good.json", "link"),
            ("log/journal.jsonl", "alias"),
            ("log", "absent"),
            ("log/journal.jsonl", "regular"),
        ]
        .into_iter()
        .enumerate()
        {
            let f = Fixture::new();
            let root = f.home.path();
            let dir = saved(
                &f,
                "saved",
                json!([{"text":"previous"}]),
                json!({}),
                json!({"items":[{"role":"user","content":[{"type":"input_text","text":"previous"}]}]}),
            );
            let other = root.join("unrelated");
            let path = dir.join(name);
            let folder = matches!(name, "log" | "log/outputs");
            if kind != "regular" {
                if path.exists() {
                    fs::rename(&path, root.join("original")).unwrap();
                }
                if folder {
                    fs::create_dir(&other).unwrap();
                } else {
                    fs::write(&other, b"{\"text\":\"foreign history\"}\n").unwrap();
                }
                match kind {
                    "link" => symlink(&other, &path).unwrap(),
                    "alias" => fs::hard_link(&other, &path).unwrap(),
                    "fifo" => mkfifo(&path, Mode::S_IRUSR | Mode::S_IWUSR).unwrap(),
                    "absent" => (),
                    _ => unreachable!(),
                }
            }
            let data = || {
                ["session.json", "messages.json", ".state/meta.json"]
                    .map(|p| fs::read(dir.join(p)).unwrap())
            };
            let prior = data();
            let mut child = if fork {
                f.cmd(&["--resume", "saved", "--fork"])
            } else {
                f.cmd(&[
                    "run-session",
                    "sessions/saved",
                    "--json",
                    "--message",
                    "new turn",
                ])
            }
            .spawn()
            .unwrap();
            let start = Instant::now();
            let mut requests = 0;
            while child.try_wait().unwrap().is_none() {
                if start.elapsed() > Duration::from_secs(6) {
                    let _ = child.kill();
                    panic!("stalled on {name} {kind}: {:?}", child.wait_with_output());
                }
                if let Some(req) = f.server.recv_timeout(Duration::from_millis(10)).unwrap() {
                    requests += 1;
                    super::reply(req, 200, super::text("done"));
                }
            }
            let out = child.wait_with_output().unwrap();
            let accepted = matches!(kind, "absent" | "regular");
            assert_eq!(
                out.status.success(),
                accepted,
                "{name} {kind} fork={fork} {out:?}"
            );
            let branches = fs::read_dir(root.join("sessions")).unwrap().count() - 1;
            if !accepted {
                assert!(!format!("{out:?}").contains("foreign history"));
                assert_eq!(data(), prior, "{name}");
                if folder {
                    assert_eq!(fs::read_dir(other).unwrap().count(), 0);
                } else {
                    assert_eq!(
                        fs::read(other).unwrap(),
                        b"{\"text\":\"foreign history\"}\n"
                    );
                }
            }
            let mut row = vec![
                u64::from(fork),
                case as u64,
                u64::from(out.status.success()),
                requests,
                branches as u64,
                u64::from(data() != prior),
                u64::from(dir.join(".state/last_error.txt").try_exists().unwrap()),
            ];
            row.extend(name.chars().map(u64::from));
            rows.push(row);
        }
    }
    crate::design::observe("sessionFiles.json", &rows);
}
