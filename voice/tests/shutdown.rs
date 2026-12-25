//! Exercise normal process exit with both GGML backends alive.

// Rust guideline compliant 2026-08-12

use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};

#[test]
#[ignore = "requires CODER_TEST_ISOLATOR and CODER_TEST_WHISPER local weights"]
fn quit_releases_both_models() {
    let mut child = Command::new(env!("CARGO_BIN_EXE_coder-voice"))
        .args(["serve", "--model"])
        .arg(std::env::var_os("CODER_TEST_WHISPER").expect("Whisper model"))
        .arg("--isolate")
        .arg(std::env::var_os("CODER_TEST_ISOLATOR").expect("Inworld checkpoint"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut line = String::new();
    BufReader::new(child.stdout.take().unwrap())
        .read_line(&mut line)
        .unwrap();
    let event: serde_json::Value = serde_json::from_str(&line).unwrap();
    assert_eq!(event["type"], "ready");
    writeln!(child.stdin.take().unwrap(), "{{\"type\":\"quit\"}}").unwrap();
    assert!(child.wait().unwrap().success());
}
