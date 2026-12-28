//! Local commands must not turn a viewer request into a chat prompt.

// Rust guideline compliant 2026-08-12

use super::*;

#[test]
fn opens_sessions_locally_from_console_and_subcommand() {
    let f = Fixture::new();
    let home = f.home.path();
    fs::set_permissions(home, fs::Permissions::from_mode(0o700)).unwrap();
    let mut window = scope_window::Lease::acquire(home).unwrap().unwrap();
    let fake = home.join("coder-scope");
    fs::write(&fake, "#!/bin/sh\n/usr/bin/touch unsafe\n").unwrap();
    fs::set_permissions(&fake, fs::Permissions::from_mode(0o755)).unwrap();
    fs::write(home.join("config.json"), b"not a valid configuration").unwrap();
    let out = f.cmd(&["coderscope"]).env("PATH", home).output().unwrap();
    assert!(out.status.success());
    assert!(!String::from_utf8_lossy(&out.stdout).contains("no live graph"));
    assert!(window.requested());
    assert!(!home.join("sessions").exists());
    assert!(!home.join("unsafe").exists());
    let out = f
        .cmd(&["-p", "not a command", "coderscope"])
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(!window.requested());
    fs::remove_file(home.join("config.json")).unwrap();
    let mut chat = f
        .cmd(&[
            "--plain",
            "--auth",
            "none",
            "--api-base",
            &f.base,
            "--model",
            "local",
        ])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    writeln!(chat.stdin.take().unwrap(), "/coderscope\n/quit").unwrap();
    let output = success(chat);
    assert!(output.contains("Live graphs require a local Sigil program"));
    assert!(window.requested());
    assert!(f.server.try_recv().unwrap().is_none());
}

#[test]
fn explains_sessions_only_after_hello_and_during_a_reply() {
    let mut rows = vec![];
    for busy in [false, true] {
        let f = Fixture::new();
        let home = f.home.path();
        fs::set_permissions(home, fs::Permissions::from_mode(0o700)).unwrap();
        let mut window = scope_window::Lease::acquire(home).unwrap().unwrap();
        let config = json!({"api_base": f.base, "auth":"none", "session_titles":"off"});
        fs::write(home.join("config.json"), config.to_string()).unwrap();
        let mut t = terminal::Terminal::sized(&f, &[], 28, 104);
        t.wait("Ask anything");
        t.send("hello\r");
        let mut pending = Some(f.request("/responses"));
        if !busy {
            reply(pending.take().unwrap(), 200, text("hello back"));
            t.wait("hello back");
            t.wait("shortcuts");
        }
        t.send("/coderscope\r");
        t.wait("Requested Sessions refresh");
        let screen = t.visible();
        let explained = screen.contains("no live graph")
            && screen.contains("browse saved sessions")
            && screen.contains("Live graphs require a local Sigil program");
        let launch =
            screen.contains("coder --session-program benchmarks/sigil/coder.sgl --scope on");
        if let Some(request) = pending {
            reply(request, 200, text("hello back"));
            t.wait("hello back");
            t.wait("shortcuts");
        }
        let output = t.finish();
        let focused = window.requested();
        let attached = output.contains("Live Scope relay attached");
        let extra_request = f.server.try_recv().unwrap().is_some();
        assert!(focused && explained && launch && !attached && !extra_request);
        rows.push(vec![
            busy.into(),
            focused.into(),
            explained.into(),
            launch.into(),
            attached.into(),
            extra_request.into(),
        ]);
    }
    super::design::observe("scopeGuidance.json", &rows);
}

#[test]
fn live_opt_in_refuses_unsafe_terminals_before_launch() {
    const GRAPH: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl");
    for context in ["off", "hooks", "SSH_TTY", "CI", "bash"] {
        let f = Fixture::new();
        let home = f.home.path();
        fs::set_permissions(home, fs::Permissions::from_mode(0o700)).unwrap();
        let mut window = scope_window::Lease::acquire(home).unwrap().unwrap();
        let mut config = json!({"provider":"openai-responses","api_base":f.base,"auth":"none","model":"unpriced-local","stream":false,"session_titles":"off","project_instructions":false,"mid_turn_steering":false});
        if context == "bash" {
            config["projects"] =
                json!({(home.canonicalize().unwrap().to_str().unwrap()):"trusted"});
        }
        if context == "hooks" {
            config["hooks"] = json!({});
        }
        fs::write(home.join("config.json"), config.to_string()).unwrap();
        let mut command = if context == "bash" {
            f.cmd(&[
                "--terminal-program",
                GRAPH,
                "--allow-bash",
                "--scope",
                "off",
            ])
        } else {
            f.cmd(&[
                "--session-program",
                GRAPH,
                "--scope",
                if context == "off" { "off" } else { "on" },
            ])
        };
        if matches!(context, "SSH_TTY" | "CI") {
            command.env(context, "1");
        }
        let mut terminal = terminal::Terminal::run(&mut command, 32, 130);
        drop(command); // Release the test parent's copies of the PTY slave.

        terminal.wait("Ask anything");
        if context == "bash" {
            terminal.wait("Bash enabled");
        }
        if matches!(context, "off" | "bash") {
            terminal.send("/coderscope live\r");
        }
        terminal.wait("Use a local --session-program");
        assert!(!terminal.finish().contains("Live Scope relay attached"));
        assert!(!window.requested());
        assert!(f.server.try_recv().unwrap().is_none());
    }
}
