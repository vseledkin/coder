//! Test task and command dispatch before any changes to the selected home.

// Rust guideline compliant 2026-08-12

use super::{Fixture, body, reply, success, text};
use serde_json::Value;
use std::{fs, process::Output};

fn result(out: &Output) -> Value {
    let event: Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|_| panic!("{out:?}"));
    assert_eq!(event["type"], "result");
    assert_eq!(event["status"], "error");
    assert!(!event["summary"].as_str().unwrap().is_empty());
    event
}

#[test]
fn mixed_launch_modes_never_apply_a_subcommand() {
    let mut rows = vec![];
    for (index, args) in [
        &["--json", "-p", "private", "trust"][..],
        &["-p", "private", "sessions", "list"],
        &["--print=private", "--json", "gc", "--days", "0"],
        &["--resume", "id", "trust"],
        &["--continue", "untrust"],
        &["--fork-session", "trust"],
        &["--worktree", "scratch", "trust"],
        &["--json", "-p", "-", "run-session", "absent"],
        &["-c", "run-session", "absent", "--json"],
        &["--base", "main", "trust"],
        &["--no-bash", "acp", "--allow-bash"],
        &["--switch-provider", "trust"],
    ]
    .into_iter()
    .enumerate()
    {
        let f = Fixture::new();
        let config = f.home.path().join("config.json");
        let initial = br#"{"projects":{},"session_titles":"off"}"#;
        fs::write(&config, initial).unwrap();
        let out = f.cmd(args).output().unwrap();
        let unchanged = fs::read(&config).unwrap() == initial
            && fs::read_dir(f.home.path()).unwrap().count() == 1;
        assert!(unchanged, "{args:?} changed the home");
        assert_eq!(out.status.code(), Some(2), "{args:?}: {out:?}");
        if args.contains(&"--json") {
            assert!(!result(&out).to_string().contains("private"));
        } else {
            assert!(out.stdout.is_empty(), "{args:?}: {out:?}");
        }
        assert!(f.server.try_recv().unwrap().is_none());
        rows.push(vec![
            index as u64,
            out.status.code().unwrap() as u64,
            u64::from(unchanged),
            u64::from(!out.stdout.is_empty()),
        ]);
    }
    super::design::observe("launchConflicts.json", &rows);
}

#[test]
fn json_task_errors_are_consistent_before_dispatch() {
    let f = Fixture::new();
    for args in [
        &["--json", "run-session", "absent"][..],
        &["run-session", "absent", "--json"],
        &["run-session", "--json"],
        &["--json", "run-session"],
        &["--json", "-p", "private", "--effort", "typo"],
        &["--print=private", "--json", "--max-turns", "0"],
        &["-p", "private", "--json", "--model"],
        &["--json", "-p"],
        &["--effort", "wrong", "--json", "-p", "private"],
        &["-p", "private", "--oops", "--json"],
        &["--json", "--oops", "--print=private"],
        &["-cpprivate", "--json", "--invalid"],
        &["--json", "--prompt", "private", "--oops"],
        &["--json", "-p", "private", "--resume", "id", "--continue"],
    ] {
        let out = f.cmd(args).output().unwrap();
        assert_eq!(out.status.code(), Some(2), "{args:?}: {out:?}");
        assert!(!result(&out).to_string().contains("private"));
        assert!(!out.stderr.is_empty());
    }
    for args in [
        &["sessions", "export", "--json"][..],
        &["mcp", "call", "--json"],
        &["--effort", "typo", "--", "--json", "-p"],
        &["--model=-p", "--json", "--effort", "typo"],
        &["run-session", "--message", "--json"],
    ] {
        let out = f.cmd(args).output().unwrap();
        assert!(!out.status.success());
        assert!(out.stdout.is_empty(), "{args:?}: {out:?}");
    }
    let help = f
        .cmd(&["-p", "private", "--json", "--help"])
        .output()
        .unwrap();
    assert!(help.status.success());
    assert!(String::from_utf8_lossy(&help.stdout).contains("Usage:"));
}

#[test]
fn subcommand_words_used_as_prompt_and_model_stay_literal() {
    for arg in ["trust", "status", "sessions", "check", "run-session"] {
        let f = Fixture::new();
        let child = f.task(&["--model", arg]);
        let mut req = f.request("/responses");
        let sent = body(&mut req);
        assert_eq!(sent["model"], arg);
        reply(req, 200, text("ok"));
        assert_eq!(success(child), "ok\n");
        let child = f.cmd(&["--api-base", &f.base, "-p", arg]).spawn().unwrap();
        let mut req = f.request("/responses");
        let sent = body(&mut req);
        assert_eq!(
            sent["input"][0]["content"][0]["text"]
                .as_str()
                .unwrap()
                .trim(),
            arg
        );
        reply(req, 200, text("ok"));
        assert_eq!(success(child), "ok\n");
        assert!(!f.home.path().join("config.json").exists());
    }
}
