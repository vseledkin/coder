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
    let _ = success(chat);
    assert!(window.requested());
    assert!(f.server.try_recv().unwrap().is_none());
}
