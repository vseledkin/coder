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
