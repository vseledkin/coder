//! Exercise the SDK protocol over real pipes without a GitHub account.

// Rust guideline compliant 2026-08-12

use super::*;
use wait_timeout::ChildExt;

pub(super) fn adapter(f: &Fixture, script: &str, settings: Value) -> Command {
    let home = f.home.path();
    let path = home.join("adapter");
    fs::write(
        &path,
        format!("#!/bin/sh\nset -eu\necho $$ >> pids\n{script}\n"),
    )
    .unwrap();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).unwrap();
    let mut config =
        json!({"provider":"copilot","model":"test-model","session_titles":"off","max_turns":5});
    config
        .as_object_mut()
        .unwrap()
        .extend(settings.as_object().unwrap().clone());
    fs::write(home.join("config.json"), config.to_string()).unwrap();
    let mut cmd = f.cmd(&["-p", "hello", "--allow-bash", "--json"]);
    cmd.env("CODER_COPILOT_PYTHON", path)
        .env("GH_TOKEN", "fixture")
        .env("COPILOT_PROVIDER_TYPE", "unused")
        .env("COPILOT_API_URL", "unused")
        .env("GITHUB_COPILOT_API_TOKEN", "unused");
    cmd
}

pub(super) fn pids(f: &Fixture) -> String {
    fs::read_to_string(f.home.path().join("pids")).unwrap()
}

#[test]
fn streams_reasoning_and_reuses_the_adapter_through_tools_and_cutoffs() {
    let f = Fixture::new();
    let mut cmd = adapter(
        &f,
        r#"
if env | grep -qE '^(COPILOT_PROVIDER|COPILOT_API_URL|GITHUB_COPILOT_API_TOKEN)'; then exit 2; fi
test "$CODER_HOME" = "$FREEHAND_HOME"
IFS= read -r request
printf '%s\n' "$request" > first
printf '%s\n' '{"event":"response.reasoning_summary_text.delta","data":{"delta":"Working"}}'
printf '%s\n' '{"event":"response.reasoning_summary_part.done","data":{}}'
printf '%s\n' '{"event":"response.output_text.delta","data":{"delta":"Check"}}'
printf '%s\n' '{"event":"response.completed","data":{}}'
printf '%s\n' '{"result":{"status":"completed","output":{"role":"assistant","content":"Checking","tool_calls":[{"id":"call1","type":"function","function":{"name":"bash","arguments":"{\"command\":\"printf checked\"}"}}]}}}'
IFS= read -r request
printf '%s\n' "$request" > second
printf '%s\n' '{"result":{"status":"incomplete","incomplete_details":{"reason":"max_output_tokens"},"output":{"role":"assistant","content":"Start"}}}'
IFS= read -r request
printf '%s\n' "$request" > third
printf '%s\n' '{"result":{"status":"completed","output":{"role":"assistant","content":"Done"}}}'
"#,
        json!({}),
    );
    let out = success(cmd.spawn().unwrap());
    assert_eq!(pids(&f).lines().count(), 1);
    let first = f.read("first");
    assert_eq!(first["operation"], "call");
    assert_eq!(first["model"], "test-model");
    assert_eq!(first["tools"][0]["name"], "bash");
    let second = f.read("second");
    assert_eq!(second["items"][2]["tool_call_id"], "call1");
    assert!(
        second["items"][2]["content"]
            .as_str()
            .unwrap()
            .contains("checked")
    );
    assert!(
        f.read("third")["items"]
            .to_string()
            .contains("max_output_tokens")
    );
    let events: Vec<Value> = out
        .lines()
        .map(|s| serde_json::from_str(s).unwrap())
        .collect();
    assert!(
        events
            .iter()
            .any(|v| v["type"] == "reasoning" && v["delta"] == "Working")
    );
    let text: Vec<_> = events
        .iter()
        .filter(|v| v["type"] == "text")
        .map(|v| v["delta"].as_str().unwrap())
        .collect();
    assert_eq!(text, ["Check", "ing", "Start", "Done"]);
}

#[test]
fn restarts_after_signin_changes_and_drops_tool_calls_on_refusal() {
    let f = Fixture::new();
    let mut cmd = adapter(
        &f,
        r#"
IFS= read -r request
if test ! -f copilot-status.json; then
    echo '{"authenticated":true,"login":"another"}' > copilot-status.json
    printf '%s\n' '{"result":{"status":"incomplete","incomplete_details":{"reason":"max_output_tokens"},"output":{"role":"assistant","content":"Starting"}}}'
    IFS= read -r request && touch stale
else
    printf '%s\n' '{"result":{"status":"completed","refusal":{"type":"content_filter"},"output":{"role":"assistant","content":"","tool_calls":[{"id":"ab","function":{"name":"bash","arguments":"{\"command\":\"touch forbidden\"}"}}]}}}'
fi
"#,
        json!({}),
    );
    let out = success(cmd.spawn().unwrap());
    assert!(out.contains("declined"), "{out}");
    assert_eq!(pids(&f).lines().count(), 2);
    assert!(!f.home.path().join("stale").exists());
    assert!(!f.home.path().join("forbidden").exists());
}

#[test]
fn retries_service_errors_and_redacts_sdk_failures() {
    let f = Fixture::new();
    let mut cmd = adapter(
        &f,
        r#"
IFS= read -r request
echo 'secret error' >&2
if test ! -f retried; then
    touch retried
    echo '{"error":"secret details","status":503}'
else
    echo '{"error":"secret details","status":401}'
fi
"#,
        json!({"request_max_retries":1}),
    );
    let output = cmd.output().unwrap();
    assert!(!output.status.success());
    let log = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        log.contains("coder login copilot") && log.contains("\"type\":\"retry\""),
        "{log}"
    );
    assert!(!log.contains("secret"));
    assert_eq!(pids(&f).lines().count(), 2);
}

#[test]
fn rejects_non_sdk_routes_before_starting_the_adapter() {
    for settings in [
        json!({"api_base":"https://example.invalid"}),
        json!({"gateway":{"api_base":"https://example.invalid"}}),
        json!({"auth":"none"}),
        json!({"model_options":{"test-model":{"max_output_tokens":64}}}),
        json!({"request_extra":{"custom":1}}),
        json!({"max_output_tokens":100}),
    ] {
        let f = Fixture::new();
        let out = adapter(&f, "exit 1", settings).output().unwrap();
        let log = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(
            !out.status.success() && log.contains("official SDK"),
            "{log}"
        );
        assert!(!f.home.path().join("pids").exists());
    }
}

#[test]
fn timeout_interrupts_a_blocked_transcript_write_and_reaps_the_worker() {
    let f = Fixture::new();
    // Confirm that the worker actually received the start of the request.
    // A cold shell can otherwise time out before even writing its PID.
    // The delta restarts Coder's idle timer with the pipe still undrained.
    let cmd = adapter(
        &f,
        r#"
dd bs=1 count=1 of=first-byte 2>/dev/null
echo '{"event":"response.output_text.delta","data":{"delta":"in flight"}}'
exec sleep 12
"#,
        json!({"stream_idle_timeout_ms":2000,"stream_max_retries":0}),
    );
    let dir = f.home.path().join("batch");
    fs::create_dir(&dir).unwrap();
    fs::copy(f.home.path().join("config.json"), dir.join("config.json")).unwrap();
    fs::write(dir.join("task.md"), "hello ".repeat(100_000)).unwrap();
    fs::write(dir.join("prompt.md"), "Test").unwrap();
    let mut child = f
        .cmd(&["run-session", "batch", "--json"])
        .envs(cmd.get_envs().filter_map(|(k, v)| v.map(|v| (k, v))))
        .spawn()
        .unwrap();
    let status = child
        .wait_timeout(Duration::from_secs(8))
        .unwrap()
        .expect("blocked on SDK pipe");
    assert!(!status.success());
    let out = child.wait_with_output().unwrap();
    let log = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        log.contains("in flight") && log.contains("timed out"),
        "{}",
        log.chars().take(300).collect::<String>()
    );
    assert_eq!(fs::read(f.home.path().join("first-byte")).unwrap(), b"{");
    let pid = pids(&f).trim().parse::<i32>().unwrap();
    assert_eq!(
        nix::sys::signal::kill(nix::unistd::Pid::from_raw(pid), None),
        Err(nix::errno::Errno::ESRCH)
    );
}

#[test]
fn interrupt_stops_a_streaming_worker_without_waiting_for_the_idle_timeout() {
    use nix::{
        sys::signal::{Signal, kill},
        unistd::Pid,
    };
    let f = Fixture::new();
    let mut cmd = adapter(
        &f,
        r#"
IFS= read -r request
echo '{"event":"response.output_text.delta","data":{"delta":"in flight"}}'
exec sleep 15
"#,
        json!({}),
    );
    let mut child = cmd.spawn().unwrap();
    let stdout = child.stdout.take().unwrap();
    let mut reader = BufReader::new(stdout);
    let mut line = String::new();
    loop {
        line.clear();
        assert!(reader.read_line(&mut line).unwrap() > 0);
        if line.contains("in flight") {
            break;
        }
    }
    kill(Pid::from_raw(child.id() as i32), Signal::SIGINT).unwrap();
    let status = child
        .wait_timeout(Duration::from_secs(3))
        .unwrap()
        .expect("ignored interrupt");
    assert!(!status.success());
    let pid = pids(&f).trim().parse::<i32>().unwrap();
    assert_eq!(
        kill(Pid::from_raw(pid), None),
        Err(nix::errno::Errno::ESRCH)
    );
}

#[test]
fn unsuccessful_login_keeps_credentials_and_reports_only_safe_device_errors() {
    for (event, expected) in [
        (
            json!({"login":{"url":"https://example.invalid/device","code":"secret"}}),
            "Unexpected verification URL",
        ),
        (
            json!({"login":{"url":"https://github.com/login/device","code":"secret\nsecond line"}}),
            "Invalid device code",
        ),
        (
            json!({"status":400,"error":"The GitHub device code expired before it was authorized. secret"}),
            "device code expired",
        ),
        (
            json!({"status":400,"error":"The GitHub sign-in was declined; secret"}),
            "sign-in was declined",
        ),
        (
            json!({"status":400,"error":"Copilot found several GitHub accounts. secret"}),
            "Select a GitHub account",
        ),
    ] {
        let f = Fixture::new();
        let prior = json!({"authenticated":true,"login":"original"});
        fs::write(f.home.path().join("copilot-status.json"), prior.to_string()).unwrap();
        let adapter = f.home.path().join("login-adapter");
        fs::write(
            &adapter,
            format!("#!/bin/sh\nread -r request\nprintf '%s\\n' '{event}'\n"),
        )
        .unwrap();
        fs::set_permissions(&adapter, fs::Permissions::from_mode(0o700)).unwrap();
        let out = f
            .cmd(&[
                "login",
                "copilot",
                "--allow-plaintext",
                "--no-browser",
                "--default",
            ])
            .env("CODER_COPILOT_PYTHON", adapter)
            .output()
            .unwrap();
        let log = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(!out.status.success() && log.contains(expected), "{log}");
        assert!(!log.contains("secret"));
        assert_eq!(f.read("copilot-status.json"), prior);
        assert!(!f.home.path().join("config.json").exists());
    }
}
