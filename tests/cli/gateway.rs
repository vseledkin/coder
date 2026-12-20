//! Exercise model switching, saved connection defaults and provider failures through the CLI.

// Rust guideline compliant 2026-08-12

use super::{Fixture, bash, body, header, reply, success, text};
use serde_json::{Value, json};
use std::{
    fs,
    io::Write,
    process::{Child, Stdio},
};

fn interactive(f: &Fixture, flags: &[&str], lines: &str) -> Child {
    let mut child = f
        .cmd(&["--plain", "--allow-bash"])
        .args(flags)
        .env("TEAM_KEY", "fake-key")
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    writeln!(child.stdin.take().unwrap(), "{lines}\n/quit").unwrap();
    child
}

#[test]
fn gateway_switches_preserve_calls_images_and_positions_across_resume() {
    let f = Fixture::new();
    let gateway = json!({"api_base":format!("{}/v1",f.base),"api_key_env":"TEAM_KEY",
        "anthropic_api_base":format!("{}/custom",f.base),"accounts":{"gw-":"alpha"}});
    let cfg = json!({"gateway":gateway,"model":"gw-gpt-6-astra","mid_turn_steering":false,"session_titles":"off"});
    fs::write(f.home.path().join("config.json"), cfg.to_string()).unwrap();
    let png = b"\x89PNG\r\n\x1a\n";
    fs::write(f.home.path().join("chart.png"), png).unwrap();
    let child = interactive(
        &f,
        &[],
        "first @chart.png\n/model gw-claude-opus-5-5\nsecond\n/model gw-gemini-3-pro\nthird",
    );
    let mut req = f.request("/v1/responses");
    assert_eq!(header(&req, "authorization"), Some("Bearer fake-key"));
    assert_eq!(body(&mut req)["model"], "gw/gpt-6-astra@alpha");
    let mut call = bash("printf result");
    call["output"][0]["call_id"] = json!(format!("bad|{}", "x".repeat(80)));
    call["output"].as_array_mut().unwrap().insert(
        0,
        json!({"type":"reasoning","encrypted_content":"private-reasoning"}),
    );
    reply(req, 200, call);
    reply(f.request("/v1/responses"), 200, text("done"));
    let mut req = f.request("/custom/v1/messages");
    assert_eq!(header(&req, "x-api-key"), Some("fake-key"));
    let b = body(&mut req);
    assert_eq!(b["model"], "gw/claude-opus-5-5@alpha");
    let messages = &b["messages"];
    assert!(!messages.to_string().contains("private-reasoning"));
    assert_eq!(
        messages[0]["content"][1]["source"]["media_type"],
        "image/png"
    );
    let id = messages[1]["content"][0]["id"].as_str().unwrap();
    assert!(id.len() <= 64 && !id.contains('|'));
    assert_eq!(messages[2]["content"][0]["tool_use_id"], id);
    reply(
        req,
        200,
        json!({"stop_reason":"end_turn","content":[{"type":"thinking","thinking":"hidden","signature":"sig"},{"type":"text","text":"from claude"}]}),
    );
    let mut req = f.request("/v1/chat/completions");
    let b = body(&mut req);
    assert_eq!(b["model"], "gw/gemini-3-pro@alpha");
    let serialized = b["messages"].to_string();
    for s in ["from claude", "tool_call_id", "image_url", "result"] {
        assert!(serialized.contains(s), "{serialized}");
    }
    assert!(!serialized.contains("hidden"));
    reply(
        req,
        200,
        json!({"choices":[{"message":{"role":"assistant","content":"from gemini"},"finish_reason":"stop"}]}),
    );
    success(child);
    assert_eq!(f.read("config.json")["model"], "gw-gemini-3-pro");
    let child = f
        .cmd(&["-c", "--model", "gw-gpt-6-astra", "-p", "fourth"])
        .env("TEAM_KEY", "fake-key")
        .spawn()
        .unwrap();
    let mut req = f.request("/v1/responses");
    let input = body(&mut req)["input"].to_string();
    for s in [
        "from gemini",
        "from claude",
        "function_call_output",
        "input_image",
    ] {
        assert!(input.contains(s), "{input}");
    }
    reply(req, 200, text("finished"));
    success(child);
    assert_eq!(f.read("config.json")["model"], "gw-gemini-3-pro");
    let dir = fs::read_dir(f.home.path().join("sessions"))
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    let read =
        |name: &str| serde_json::from_slice::<Value>(&fs::read(dir.join(name)).unwrap()).unwrap();
    let saved = read("config.json");
    assert_eq!(saved["provider"], "openai-responses");
    assert_eq!(saved["model"], "gw-gpt-6-astra");
    let items = read("transcript.json");
    let positions = read("messages.json");
    assert_eq!(positions.as_array().unwrap().len(), 4);
    for m in positions.as_array().unwrap() {
        let item = &items["items"][m["items"].as_u64().unwrap() as usize];
        assert_eq!(item["role"], "user");
        assert!(
            item["content"][0]["text"]
                .as_str()
                .unwrap()
                .contains(m["text"].as_str().unwrap())
        );
    }
}

#[test]
fn preferences_follow_the_active_profile_and_guard_against_stale_sessions() {
    let f = Fixture::new();
    let file = f.home.path().join("config.json");
    let mut cfg = json!({"api_base":f.base,"auth":"none","model":"old","reasoning_effort":"high"});
    cfg["connections"] = json!({"a":{"name":"A","config":cfg},"b":{"name":"B","config":cfg}});
    cfg["active_connection"] = json!("a");
    fs::write(&file, cfg.to_string()).unwrap();
    let child = interactive(&f, &[], "/model chosen\n/effort low\nfirst");
    reply(f.request("/responses"), 200, text("ok"));
    success(child);
    let mut saved = f.read("config.json");
    for v in [&saved, &saved["connections"]["a"]["config"]] {
        assert_eq!(v["model"], "chosen");
        assert_eq!(v["reasoning_effort"], "low");
    }
    saved["active_connection"] = json!("b");
    fs::write(&file, saved.to_string()).unwrap();
    success(interactive(&f, &["-c"], "/model other\n/effort high"));
    assert_eq!(f.read("config.json"), saved);
    saved["active_connection"] = json!("a");
    saved["api_base"] = json!(format!("{}/other", f.base));
    fs::write(&file, saved.to_string()).unwrap();
    success(interactive(&f, &["-c"], "/model elsewhere"));
    assert_eq!(f.read("config.json"), saved);
}

#[test]
fn quota_is_terminal_but_a_temporary_rate_limit_retries() {
    for (status, code) in [
        (429, "insufficient_quota"),
        (503, "quota_exceeded"),
        (200, "quota_exceeded"),
    ] {
        let f = Fixture::new();
        fs::write(
            f.home.path().join("config.json"),
            json!({"request_max_retries":1,"stream_max_retries":1}).to_string(),
        )
        .unwrap();
        let child = f.task(&[]);
        reply(
            f.request("/responses"),
            status,
            json!({"error":{"code":code,"message":"Monthly limit reached"}}),
        );
        if let Some(req) = f
            .server
            .recv_timeout(std::time::Duration::from_millis(600))
            .unwrap()
        {
            reply(req, 200, text("unwanted retry"));
            panic!("repeated a terminal quota error");
        }
        let out = child.wait_with_output().unwrap();
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && err.contains("no credit or quota"),
            "{err}"
        );
        if status != 200 {
            assert!(err.contains("Monthly limit reached"));
        }
    }
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        json!({"request_max_retries":1,"stream_max_retries":1}).to_string(),
    )
    .unwrap();
    let child = f.task(&[]);
    reply(
        f.request("/responses"),
        429,
        json!({"error":{"code":"rate_limit_exceeded"}}),
    );
    reply(f.request("/responses"), 200, text("recovered"));
    assert!(success(child).contains("recovered"));
}

#[test]
fn diagnostic_uses_service_detail_without_credentials_or_control_bytes() {
    let f = Fixture::new();
    for (code, error, expected) in [
        (
            401,
            json!({"error":{"code":"invalid_api_key","message":"Bad credential fake-token sk-private https://private.test?key=hidden\u{1b}[2J"}}),
            vec!["Bad credential", "$TEAM_KEY", "coder login"],
        ),
        (
            404,
            json!({"error":{"code":"model_not_found","message":"Unknown model foo"}}),
            vec!["Unknown model foo", "/model", "api_base"],
        ),
        (
            402,
            json!({"error":{"message":"Gateway: {\"error\":{\"message\":\"Monthly allowance exhausted\"}}\nFallback unavailable"}}),
            vec!["Monthly allowance exhausted", "no credit"],
        ),
        (
            403,
            json!([{"error":{"message":"Region unsupported"}}]),
            vec!["refused", "Region unsupported"],
        ),
        (
            400,
            json!({"error":{"message":"Invalid argument"}}),
            vec!["Invalid argument"],
        ),
    ] {
        let child = f
            .cmd(&[
                "--api-base",
                &f.base,
                "--api-key-env",
                "TEAM_KEY",
                "-p",
                "test",
            ])
            .env("TEAM_KEY", "fake-token")
            .spawn()
            .unwrap();
        reply(f.request("/responses"), code, error);
        let out = child.wait_with_output().unwrap();
        assert!(!out.status.success());
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            err.contains("127.0.0.1") && err.contains(&format!("HTTP {code}")),
            "{err}"
        );
        for word in expected {
            assert!(err.contains(word), "{err}");
        }
        for secret in [
            "fake-token",
            "sk-private",
            "hidden",
            "\u{1b}",
            "Fallback unavailable",
        ] {
            assert!(!err.contains(secret), "{err}");
        }
    }
}

#[test]
fn headless_startup_errors_always_emit_a_result() {
    let f = Fixture::new();
    for (task, expected) in [("hello", "OPENAI_API_KEY"), ("  ", "Provide a task")] {
        let out = f.cmd(&["-p", task, "--json"]).output().unwrap();
        assert_eq!(out.status.code(), Some(2));
        let event: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(event["type"], "result");
        assert_eq!(event["status"], "error");
        assert!(event["summary"].as_str().unwrap().contains(expected));
    }
}

#[test]
fn statistics_compare_local_tools_without_double_counting() {
    let f = Fixture::new();
    let home = f.home.path();
    let codex = home.join(".codex/sessions/2026/12");
    let claude = home.join(".claude/projects/example");
    fs::create_dir_all(&codex).unwrap();
    fs::create_dir_all(&claude).unwrap();
    let count = |n| {
        json!({"type":"event_msg","payload":{"type":"token_count","info":{"total_token_usage":{
            "input_tokens":n,"cached_input_tokens":20,"output_tokens":5
        }}}})
    };
    fs::write(
        codex.join("rollout-test.jsonl"),
        format!(
            "{}\n{}\nbroken line\n{}\n",
            json!({"type":"turn_context","payload":{"model":"codex-fixture"}}),
            count(60),
            count(100)
        ),
    )
    .unwrap();
    let line = json!({"type":"assistant","requestId":"request-1","message":{"id":"reply-1","model":"claude-fixture",
        "usage":{"input_tokens":25,"cache_read_input_tokens":50,"cache_creation_input_tokens":25,"output_tokens":12}}});
    fs::write(claude.join("trial.jsonl"), format!("{line}\n{line}\n")).unwrap();
    let out = success(
        f.cmd(&["stats", "--days", "0.5", "--by-model"])
            .spawn()
            .unwrap(),
    );
    assert!(
        out.contains("Codex · codex-fixture · 0.5 days · 2 calls · 100 input · 5 output"),
        "{out}"
    );
    assert!(
        out.contains("Claude Code · claude-fixture · 0.5 days · 1 call · 100 input · 12 output"),
        "{out}"
    );
    assert!(out.contains("20% cached") && out.contains("50% cached"));
}

// Keep every send on the original timeline, not one period after the last
// wakeup. Short sleeps leave room for a late wakeup before socket idle;
// overdue ticks still write and flush each event individually.
fn wait_for_heartbeat(start: std::time::Instant, period: std::time::Duration, tick: u32) {
    use std::time::Duration;
    let deadline = start + period * tick;
    while let Some(left) = deadline.checked_duration_since(std::time::Instant::now()) {
        let wait = left.min(Duration::from_millis(10));
        std::thread::sleep(wait);
    }
}

#[test]
fn retries_obey_http_dates_and_ignore_heartbeat_only_streams() {
    use std::time::{Duration, Instant};
    use tiny_http::{Header, Response};
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        json!({"stream_idle_timeout_ms":150,"stream_max_retries":2,"request_max_retries":0})
            .to_string(),
    )
    .unwrap();
    let child = f.task(&["--json"]);
    f.request("/responses")
        .respond(Response::empty(429).with_header(
            Header::from_bytes("Retry-After", "Thu, 01 Jan 1970 00:00:00 GMT").unwrap(),
        ))
        .unwrap();
    let req = f.request("/responses");
    let mut writer = req.into_writer();
    writer
        .write_all(
            b"HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nConnection: close\r\n\r\n",
        )
        .unwrap();
    let start = Instant::now();
    let mut pulses = 0;
    let heartbeat = b": comment\n\nevent: ping\ndata: {\"type\":\"ping\"}\n\ndata: {\"type\":\"keepalive\"}\n\n";
    loop {
        assert!(
            start.elapsed() < Duration::from_secs(3),
            "heartbeat stream never closed"
        );
        if writer
            .write_all(heartbeat)
            .and_then(|_| writer.flush())
            .is_err()
        {
            break;
        }
        pulses += 1;
        wait_for_heartbeat(start, Duration::from_millis(25), pulses);
    }
    let elapsed = start.elapsed();
    drop(writer);
    assert!(
        (10..100).contains(&pulses),
        "heartbeat count {pulses} in {elapsed:?}"
    );
    assert!(
        elapsed >= Duration::from_millis(4 * 150),
        "early close after {elapsed:?}"
    );
    reply(f.request("/responses"), 200, text("recovered"));
    let output = success(child);
    let retries: Vec<Value> = output
        .lines()
        .map(|s| serde_json::from_str::<Value>(s).unwrap())
        .filter(|v| v["type"] == "retry")
        .collect();
    assert_eq!(retries.len(), 2);
    assert_eq!(retries[0]["wait_s"], 0.0);
    assert_eq!(retries[1]["layer"], "stream");
    assert_eq!(retries[1]["attempt"], 2);
    assert!(output.contains("recovered"));
    let rows: Vec<_> = retries
        .iter()
        .map(|event| {
            vec![
                u64::from(event["layer"] == "stream"),
                event["attempt"].as_u64().unwrap(),
                u64::from(event["wait_s"].as_f64().unwrap() == 0.0),
            ]
        })
        .collect();
    super::design::observe("heartbeatRecovery.json", &rows);
}

#[test]
fn websocket_upgrade_refreshes_once_and_respects_backoff_before_http_fallback() {
    use tiny_http::{Header, Method, Response};
    let f = Fixture::new();
    f.seed(4_102_444_800);
    let task = f.home.path().join("task");
    fs::create_dir(&task).unwrap();
    fs::write(
        task.join("config.json"),
        json!({
            "api_base":f.base,"model":"fake","auth":"chatgpt","workdir":".",
            "mid_turn_steering":true,"prompt_cache_key":false,"stream":false,
            "service_tier":"priority","max_output_tokens":128
        })
        .to_string(),
    )
    .unwrap();
    let child = f
        .cmd(&["run-session", "task", "--json", "--message", "follow up"])
        .spawn()
        .unwrap();
    let upgrade = |token: &str| {
        let req = f.request("/responses");
        assert_eq!(req.method(), &Method::Get);
        assert_eq!(header(&req, "Authorization"), Some(token));
        assert_eq!(header(&req, "session_id"), None);
        req
    };
    reply(upgrade("Bearer old"), 401, json!({}));
    let mut refresh = f.request("/api/accounts/oauth/token");
    assert_eq!(super::form(&mut refresh)["grant_type"], "refresh_token");
    reply(
        refresh,
        200,
        json!({"access_token":"new","refresh_token":"rotated","expires_in":3600}),
    );
    for status in [429, 503] {
        upgrade("Bearer new")
            .respond(
                Response::empty(status)
                    .with_header(Header::from_bytes("Retry-After", "0.01").unwrap()),
            )
            .unwrap();
    }
    reply(upgrade("Bearer new"), 404, json!({}));
    let mut req = f.request("/responses");
    assert_eq!(req.method(), &Method::Post);
    assert_eq!(header(&req, "Authorization"), Some("Bearer new"));
    assert_eq!(header(&req, "session_id"), None);
    let sent = body(&mut req);
    assert!(sent.get("prompt_cache_key").is_none() && sent.get("max_output_tokens").is_none());
    assert_eq!(sent["service_tier"], "priority");
    assert_eq!(sent["stream"], true);
    assert_eq!(sent["input"][0]["content"][0]["text"], "follow up");
    reply(req, 200, text("finished"));
    let out = success(child);
    assert_eq!(out.matches("\"type\":\"transport_fallback\"").count(), 1);
    assert_eq!(out.matches("\"type\":\"retry\"").count(), 2);
    let meta = f.read("task/.state/meta.json");
    assert_eq!(meta["status"], "idle");
    assert_eq!(meta["throttle_waits"], 2);
    assert_eq!(meta["model_calls"], 1);
    assert!(!task.join("log/result.md").exists());
}

#[test]
fn websocket_exhaustion_starts_a_fresh_http_retry_budget() {
    use std::{
        net::TcpListener,
        time::{Duration, Instant},
    };
    use tokio_tungstenite::tungstenite::{Message, accept};
    use wait_timeout::ChildExt;
    let f = Fixture::new();
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    listener.set_nonblocking(true).unwrap();
    fs::write(
        f.home.path().join("config.json"),
        json!({"mid_turn_steering":true,"stream_max_retries":1,"stream_idle_timeout_ms":2000})
            .to_string(),
    )
    .unwrap();
    let pty = nix::pty::openpty(None, None).unwrap();
    let mut keys = fs::File::from(pty.master);
    let mut child = f
        .cmd(&[
            "--api-base",
            &format!("http://{}", listener.local_addr().unwrap()),
        ])
        .stdin(Stdio::from(pty.slave))
        .spawn()
        .unwrap();
    writeln!(keys, "ask once").unwrap();
    for _ in 0..2 {
        let start = Instant::now();
        let tcp = loop {
            if let Ok((tcp, _)) = listener.accept() {
                break tcp;
            }
            assert!(start.elapsed() < Duration::from_secs(4));
            std::thread::sleep(Duration::from_millis(10));
        };
        tcp.set_nonblocking(false).unwrap();
        tcp.set_read_timeout(Some(Duration::from_secs(4))).unwrap();
        let mut ws = accept(tcp).unwrap();
        let packet: Value = serde_json::from_str(ws.read().unwrap().to_text().unwrap()).unwrap();
        assert_eq!(packet["type"], "response.create");
        ws.send(Message::text(
            json!({"type":"response.created","response":{"id":"first"}}).to_string(),
        ))
        .unwrap();
        ws.close(None).unwrap();
    }
    listener.set_nonblocking(false).unwrap();
    let http = tiny_http::Server::from_listener(listener, None).unwrap();
    let receive = || {
        http.recv_timeout(Duration::from_secs(4))
            .unwrap()
            .expect("HTTP fallback")
    };
    let mut req = receive();
    assert_eq!(req.method(), &tiny_http::Method::Post);
    let before = body(&mut req);
    reply(req, 200, json!({"status":"in_progress"}));
    let mut req = receive();
    assert_eq!(body(&mut req), before);
    reply(req, 200, text("finally complete"));
    writeln!(keys, "/quit").unwrap();
    assert!(
        child
            .wait_timeout(Duration::from_secs(4))
            .unwrap()
            .unwrap()
            .success()
    );
    let output = child.wait_with_output().unwrap();
    assert!(String::from_utf8_lossy(&output.stdout).contains("finally complete"));
    assert_eq!(
        String::from_utf8_lossy(&output.stderr)
            .matches("WebSocket unavailable")
            .count(),
        1
    );
}

#[test]
fn default_home_is_shared_with_child_commands_even_if_freehand_exists() {
    let f = Fixture::new();
    let root = f.home.path();
    let legacy = root.join(".freehand");
    fs::create_dir(&legacy).unwrap();
    fs::write(legacy.join("config.json"), b"deliberately invalid").unwrap();
    let child = f
        .cmd(&["--allow-bash", "-p", "check home", "--api-base", &f.base])
        .env_remove("CODER_HOME")
        .spawn()
        .unwrap();
    reply(
        f.request("/responses"),
        200,
        bash(r#"printf '%s' "$CODER_HOME" > home.txt"#),
    );
    reply(f.request("/responses"), 200, text("ok"));
    success(child);
    let path = root.join(".coder").canonicalize().unwrap();
    assert_eq!(
        fs::read_to_string(root.join("home.txt")).unwrap(),
        path.to_str().unwrap()
    );
    assert!(path.join("sessions").is_dir());
    assert!(!legacy.join("sessions").exists());
}

#[test]
fn discovery_hides_untrusted_service_errors_and_keeps_manual_selection() {
    let f = Fixture::new();
    for (status, expected) in [
        (401, "Authentication failed"),
        (403, "Access denied"),
        (404, "manually"),
        (405, "manually"),
        (429, "Try again"),
        (500, "Try again"),
    ] {
        let child = f.cmd(&["--api-base", &f.base, "models"]).spawn().unwrap();
        reply(
            f.request("/models"),
            status,
            json!({"error":{"message":"fixture-private-response"}}),
        );
        let out = child.wait_with_output().unwrap();
        assert_eq!(out.status.code(), Some(1));
        assert!(out.stdout.is_empty());
        let message = String::from_utf8_lossy(&out.stderr);
        assert!(
            message.contains(expected) && message.contains(&status.to_string()),
            "{message}"
        );
        assert!(!message.contains("fixture-private-response"));
    }
}

#[test]
fn only_model_reply_data_extends_the_heartbeat_grace_period() {
    use std::time::Duration;
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        json!({"stream_idle_timeout_ms":200,"stream_max_retries":0}).to_string(),
    )
    .unwrap();
    let child = f.task(&[]);
    let mut w = f.request("/responses").into_writer();
    w.write_all(b"HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nConnection: close\r\n\r\n")
        .unwrap();
    let start = std::time::Instant::now();
    for group in 0..5 {
        for tick in 1..=4 {
            w.write_all(b": still here\n\n").unwrap();
            w.flush().unwrap_or_else(|e| {
                panic!(
                    "heartbeat {group}:{tick} failed after {:?}: {}",
                    start.elapsed(),
                    e.kind()
                )
            });
            wait_for_heartbeat(start, Duration::from_millis(55), group * 4 + tick);
        }
        w.write_all(b"data: {\"type\":\"response.output_text.delta\",\"delta\":\"a\"}\n\n")
            .unwrap();
    }
    assert!(start.elapsed() > Duration::from_millis(4 * 200));
    write!(
        w,
        "data: {}\n\n",
        json!({"type":"response.completed","response":text("aaaaa")})
    )
    .unwrap();
    w.flush().unwrap();
    drop(w);
    assert_eq!(success(child), "aaaaa\n");
}

#[test]
fn explicit_retry_after_has_no_artificial_two_minute_cutoff() {
    use tiny_http::{Header, Response};
    let f = Fixture::new();
    let child = f.task(&["--timeout-s", "1", "--json"]);
    f.request("/responses")
        .respond(
            Response::empty(429).with_header(Header::from_bytes("Retry-After", "600").unwrap()),
        )
        .unwrap();
    let out = child.wait_with_output().unwrap();
    let retry = String::from_utf8_lossy(&out.stdout);
    assert!(
        retry.contains("\"wait_s\":600.0") && retry.contains("time limit"),
        "{retry}"
    );
    assert!(!out.status.success());
    assert!(f.server.try_recv().unwrap().is_none());
}

#[test]
fn json_reports_one_failure_for_invalid_startup_and_untyped_stream_errors() {
    let f = Fixture::new();
    let invalid = f.cmd(&["--json", "-p", "hi", "--fork"]).output().unwrap();
    assert_eq!(invalid.status.code(), Some(2));
    let result: Value = serde_json::from_slice(&invalid.stdout).unwrap();
    assert_eq!(result["status"], "error");
    assert!(result["summary"].as_str().unwrap().contains("fork"));

    let child = f.task(&["--json"]);
    super::events(
        f.request("/responses"),
        json!({"error":{"code":"insufficient_quota"}}),
    );
    let out = child.wait_with_output().unwrap();
    assert!(!out.status.success());
    let events = String::from_utf8(out.stdout)
        .unwrap()
        .lines()
        .map(|s| serde_json::from_str::<Value>(s).unwrap())
        .collect::<Vec<_>>();
    assert!(!events.iter().any(|e| e["type"] == "retry"));
    assert_eq!(events.iter().filter(|e| e["type"] == "result").count(), 1);
    assert!(
        events.last().unwrap()["summary"]
            .as_str()
            .unwrap()
            .contains("quota")
    );
}

#[test]
fn steering_connects_through_a_proxy_without_forwarding_proxy_credentials() {
    use std::{
        io::Read,
        net::TcpListener,
        time::{Duration, Instant},
    };
    use tokio_tungstenite::tungstenite::{Message, accept};
    let f = Fixture::new();
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    listener.set_nonblocking(true).unwrap();
    fs::write(
        f.home.path().join("config.json"),
        json!({"mid_turn_steering":true}).to_string(),
    )
    .unwrap();
    let pty = nix::pty::openpty(None, None).unwrap();
    let mut keys = fs::File::from(pty.master);
    let child = f
        .cmd(&["--api-base", "http://example.invalid:9042/v1"])
        .env(
            "http_proxy",
            format!("http://user:p%40ss@{}", listener.local_addr().unwrap()),
        )
        .stdin(Stdio::from(pty.slave))
        .spawn()
        .unwrap();
    writeln!(keys, "hello").unwrap();
    let start = Instant::now();
    let mut tcp = loop {
        if let Ok((tcp, _)) = listener.accept() {
            break tcp;
        }
        assert!(start.elapsed() < Duration::from_secs(5));
        std::thread::sleep(Duration::from_millis(15));
    };
    tcp.set_nonblocking(false).unwrap();
    tcp.set_read_timeout(Some(Duration::from_secs(4))).unwrap();
    let mut header = Vec::new();
    while !header.ends_with(b"\r\n\r\n") {
        let mut byte = [0];
        tcp.read_exact(&mut byte).unwrap();
        header.push(byte[0]);
    }
    assert_eq!(
        String::from_utf8(header).unwrap(),
        "CONNECT example.invalid:9042 HTTP/1.1\r\nHost: example.invalid:9042\r\nProxy-Authorization: Basic dXNlcjpwQHNz\r\n\r\n"
    );
    tcp.write_all(b"HTTP/1.1 200 OK\r\n\r\n").unwrap();
    let mut buf = [0u8; 2048];
    let count = tcp.peek(&mut buf).unwrap();
    assert!(
        !String::from_utf8_lossy(&buf[..count])
            .to_ascii_lowercase()
            .contains("proxy-authorization")
    );
    let mut socket = accept(tcp).unwrap();
    assert!(
        socket
            .read()
            .unwrap()
            .to_text()
            .unwrap()
            .contains("response.create")
    );
    socket
        .send(Message::text(
            json!({"type":"response.completed","response":text("tunnel ok")}).to_string(),
        ))
        .unwrap();
    writeln!(keys, "/quit").unwrap();
    assert!(success(child).contains("tunnel ok"));
}

#[test]
fn model_discovery_preserves_synced_efforts_and_pricing() {
    let f = Fixture::new();
    let original = json!({"efforts":{"team":{"demo":"low high"}},"models":{"other":{"context_window":8192},"demo":{"pricing":{"input":0.1}}}});
    fs::write(f.home.path().join("models.json"), original.to_string()).unwrap();
    let child = f.cmd(&["--api-base", &f.base, "models"]).spawn().unwrap();
    reply(
        f.request("/models"),
        200,
        json!({"models":[],"data":[
            {"id":"demo","name":"\u{1b}[32mDemo","top_provider":{"context_length":65000}},
            {"id":"extra","max_input_tokens":9200,"visibility":"hidden"}
        ]}),
    );
    assert_eq!(success(child), "demo  (Demo)\n");
    let saved = f.read("models.json");
    assert_eq!(saved["efforts"], original["efforts"]);
    assert_eq!(saved["models"]["other"], original["models"]["other"]);
    assert_eq!(
        saved["models"]["demo"]["pricing"],
        original["models"]["demo"]["pricing"]
    );
    assert_eq!(saved["models"]["demo"]["context_window"], 65000);
    assert_eq!(saved["models"]["extra"]["context_window"], 9200);
}

#[test]
fn plan_check_replays_only_encrypted_reasoning_and_assistant_content() {
    let f = Fixture::new();
    f.seed(4102444800);
    let child = f
        .cmd(&["--auth", "chatgpt", "check", "--api-base", &f.base])
        .spawn()
        .unwrap();
    reply(f.request("/models"), 200, json!({"data":[{"id":"demo"}]}));
    super::events(
        f.request("/responses"),
        json!({"type":"response.completed","response":bash("echo freehand-check && cat check_token.txt")}),
    );
    let mut next = f.request("/responses");
    assert!(
        body(&mut next)["input"]
            .as_array()
            .unwrap()
            .iter()
            .any(|i| i["role"] == "developer")
    );
    reply(next, 200, text("ok"));
    let mut req = f.request("/responses");
    let first = body(&mut req);
    assert_eq!(first["reasoning"]["effort"], "high");
    assert!(first.get("tools").is_none());
    let mut answer = text("17:45");
    answer["output"].as_array_mut().unwrap().insert(
        0,
        json!({"type":"reasoning","id":"r","status":"completed","encrypted_content":"opaque"}),
    );
    reply(req, 200, answer);
    let mut req = f.request("/responses");
    let second = body(&mut req);
    assert_eq!(
        second["input"][1],
        json!({"type":"reasoning","id":"r","encrypted_content":"opaque"})
    );
    assert_eq!(second["input"][2]["role"], "assistant");
    assert_eq!(second["input"][3]["role"], "user");
    reply(req, 200, text("18:50"));
    assert!(success(child).contains("Encrypted reasoning"));
}

#[test]
fn retries_keep_only_the_successful_reasoning_summary_in_replay() {
    let f = Fixture::new();
    let child = f.task(&["--json"]);
    for (summary, last) in [
        (
            "abandoned",
            json!({"type":"error","error":{"message":"image service temporarily unavailable","retry_after_ms":0}}),
        ),
        (
            "accepted",
            json!({"type":"response.completed","response":text("ok")}),
        ),
    ] {
        let payload = [
            json!({"type":"response.reasoning_summary_text.delta","delta":summary}),
            json!({"type":"response.reasoning_summary_part.done"}),
            last,
        ]
        .map(|event| format!("data: {event}\n\n"))
        .join("");
        f.request("/responses")
            .respond(tiny_http::Response::from_string(payload).with_header(
                tiny_http::Header::from_bytes("Content-Type", "text/event-stream").unwrap(),
            ))
            .unwrap();
    }
    let events = success(child);
    assert_eq!(events.matches("accepted").count(), 1);
    let id = fs::read_dir(f.home.path().join("sessions"))
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .file_name();
    let journal = fs::read_to_string(
        f.home
            .path()
            .join("sessions")
            .join(&id)
            .join("log/journal.jsonl"),
    )
    .unwrap();
    let trace =
        fs::read_to_string(f.home.path().join("trace").join(&id).join("requests.jsonl")).unwrap();
    for log in [journal, trace] {
        assert!(!log.contains("abandoned"));
        assert_eq!(log.matches("accepted").count(), 1);
    }
}

#[test]
fn invalid_image_data_is_terminal_when_there_are_no_images_to_remove() {
    let f = Fixture::new();
    let child = f.task(&["--json"]);
    super::events(
        f.request("/responses"),
        json!({"type":"error","error":{"code":"unknown_error","message":"The image data you provided does not represent a valid image."}}),
    );
    let out = child.wait_with_output().unwrap();
    assert!(!out.status.success());
    assert!(!String::from_utf8_lossy(&out.stdout).contains("retry"));
    assert!(String::from_utf8_lossy(&out.stderr).contains("rejected image data"));
}

#[test]
fn model_discovery_keeps_gateway_credentials_and_inference_routes_separate() {
    let mut rows = Vec::new();
    let services = [
        ("anthropic", "gw-claude-opus-5-5"),
        ("openai-chat", "gw-gemini-3-pro"),
        ("openai-responses", "gw-gpt-6-astra"),
    ];
    for gateway in [false, true] {
        for (index, (provider, model)) in services.iter().enumerate() {
            for (mode, key) in [(0, None), (1, Some("TEAM_KEY")), (2, Some("TEAM_KEY"))] {
                let f = Fixture::new();
                let config = if gateway {
                    json!({"model":model,"gateway":{
                        "api_base":format!("{}/shared/v1/",f.base),
                        "anthropic_api_base":format!("{}/claude",f.base),
                        "api_key_env":key
                    }})
                } else {
                    json!({"provider":provider,"model":model,"api_base":format!("{}/direct",f.base),
                        "api_key_env":key})
                };
                fs::write(f.home.path().join("config.json"), config.to_string()).unwrap();
                let args: &[&str] = if mode == 2 {
                    &["--auth", "none", "models"]
                } else {
                    &["models"]
                };
                let child = f
                    .cmd(args)
                    .env("TEAM_KEY", "team-fixture")
                    .env("OPENAI_API_KEY", "unrelated")
                    .env("ANTHROPIC_API_KEY", "unrelated")
                    .spawn()
                    .unwrap();
                let messages = !gateway && *provider == "anthropic";
                let request = f.request(if gateway {
                    "/shared/v1/models"
                } else if messages {
                    "/direct/v1/models?limit=1000"
                } else {
                    "/direct/models"
                });
                let bearer = header(&request, "authorization");
                let api_key = header(&request, "x-api-key");
                assert_eq!(
                    bearer,
                    (mode == 1 && !messages).then_some("Bearer team-fixture")
                );
                assert_eq!(api_key, (mode == 1 && messages).then_some("team-fixture"));
                assert_eq!(header(&request, "anthropic-version").is_some(), messages);
                rows.push(vec![
                    u64::from(gateway),
                    index as u64,
                    mode,
                    u64::from(request.url().starts_with("/shared/")),
                    u64::from(bearer.is_some()),
                    u64::from(api_key.is_some()),
                    u64::from(header(&request, "anthropic-version").is_some()),
                ]);
                reply(
                    request,
                    200,
                    json!({"data":[{"id":"gw-gemini-3-pro"},{"id":"gw-claude-opus-5-5"}]}),
                );
                assert_eq!(success(child), "gw-gemini-3-pro\ngw-claude-opus-5-5\n");
                assert_eq!(f.read("config.json"), config);
            }
        }
    }
    super::design::observe("discovery.json", &rows);
}

#[test]
fn request_batches_and_stream_retries_share_the_wait_limit() {
    use std::time::{Duration, Instant};

    let mut rows = Vec::new();
    // The provider returns a transient error until the last scripted call.
    // Include an exact 0.1 + 0.2 second boundary and a one millisecond overrun.
    for (index, (status, requests, streams, budget, delays, expected)) in [
        (503, " 0 ", 0, None, &[10][..], 1),
        (503, "1", 1, Some("0"), &[10], 1),
        (503, "1", 1, Some(" 0.01 "), &[10, 10, 10], 2),
        (503, "1", 1, Some("0.02"), &[10, 10, 10], 3),
        (503, "1", 1, None, &[10, 10, 10], 4),
        (503, "1", 1, None, &[10, 10, 10, 10], 4),
        (429, "2", 1, None, &[10], 2),
        (429, "2", 1, None, &[10, 10], 2),
        (429, "2", 1, Some("0.001"), &[10], 1),
        (503, "2", 1, Some("0.30"), &[100, 200], 3),
        (503, "2", 1, Some("0.299"), &[100, 200], 2),
    ]
    .into_iter()
    .enumerate()
    {
        let f = Fixture::new();
        let cfg = json!({"request_max_retries":requests,"stream_max_retries":streams.to_string(),
            "retry_budget_s":budget,"unbounded_connection_retries":false});
        fs::write(f.home.path().join("config.json"), cfg.to_string()).unwrap();
        let mut child = f.task(&["--json"]);
        let start = Instant::now();
        let mut calls = 0;
        while child.try_wait().unwrap().is_none() {
            assert!(start.elapsed() < Duration::from_secs(8), "case {index}");
            let Some(request) = f.server.recv_timeout(Duration::from_millis(20)).unwrap() else {
                continue;
            };
            calls += 1;
            if let Some(&millis) = delays.get(calls - 1) {
                request
                    .respond(
                        tiny_http::Response::from_string(r#"{"error":{"message":"busy"}}"#)
                            .with_status_code(status)
                            .with_header(
                                tiny_http::Header::from_bytes(
                                    "Retry-After",
                                    (f64::from(millis) / 1000.).to_string(),
                                )
                                .unwrap(),
                            ),
                    )
                    .unwrap();
            } else {
                reply(request, 200, text("ok"));
            }
        }
        let out = child.wait_with_output().unwrap();
        assert_eq!(calls, expected, "case {index}: {out:?}");
        assert_eq!(out.status.success(), calls > delays.len(), "{out:?}");
        let events = String::from_utf8(out.stdout).unwrap();
        let retries = events
            .lines()
            .map(|s| serde_json::from_str::<Value>(s).unwrap())
            .filter(|e| e["type"] == "retry")
            .collect::<Vec<_>>();
        assert_eq!(retries.len() + 1, calls);
        let mut row = vec![index as u64, calls as u64, out.status.success().into()];
        for (event, &delay) in retries.iter().zip(delays) {
            assert_eq!(event["wait_s"], f64::from(delay) / 1000.);
            assert_eq!(event["status"], status);
            row.extend([
                match event["layer"].as_str() {
                    Some("request") => 1,
                    Some("stream") => 2,
                    _ => panic!("{event}"),
                },
                event["attempt"].as_u64().unwrap(),
            ]);
        }
        rows.push(row);
    }
    super::design::observe("retryLayers.json", &rows);
}

#[test]
fn resumed_retry_defaults_ignore_new_home_preferences() {
    let f = Fixture::new();
    let start = f.task(&[]);
    reply(f.request("/responses"), 200, text("first"));
    success(start);
    let saved = super::runtime::session(&f).join("config.json");
    let cfg: Value = serde_json::from_slice(&fs::read(&saved).unwrap()).unwrap();
    assert_eq!(cfg.get("retry_budget_s"), Some(&Value::Null));
    fs::write(
        f.home.path().join("config.json"),
        r#"{"request_max_retries":0,"stream_max_retries":0,"retry_budget_s":0}"#,
    )
    .unwrap();
    let child = f.cmd(&["-c", "-p", "resume", "--json"]).spawn().unwrap();
    reply(
        f.request("/responses"),
        503,
        json!({"error":{"message":"busy"}}),
    );
    reply(f.request("/responses"), 200, text("recovered"));
    let log = success(child);
    assert!(
        log.contains("recovered") && log.contains("\"max_retries\":4"),
        "{log}"
    );
    let fresh = f.task(&[]);
    reply(
        f.request("/responses"),
        503,
        json!({"error":{"message":"busy"}}),
    );
    assert!(!fresh.wait_with_output().unwrap().status.success());
    assert!(f.server.try_recv().unwrap().is_none());
}

#[test]
fn invalid_retry_limits_fail_before_inference() {
    for (key, value) in [
        ("request_max_retries", json!(true)),
        ("stream_max_retries", json!("many")),
        ("retry_budget_s", json!("NaN")),
        ("retry_budget_s", json!(-1)),
        ("stream_idle_timeout_ms", json!([])),
        ("unbounded_connection_retries", json!("false")),
    ] {
        let f = Fixture::new();
        fs::write(
            f.home.path().join("config.json"),
            json!({key:value}).to_string(),
        )
        .unwrap();
        let child = f.task(&["--json"]);
        if let Some(req) = f
            .server
            .recv_timeout(std::time::Duration::from_millis(250))
            .unwrap()
        {
            reply(req, 200, text("unexpected"));
            panic!("invalid {key} reached provider");
        }
        let out = child.wait_with_output().unwrap();
        assert!(!out.status.success());
        let events = String::from_utf8(out.stdout).unwrap();
        let last: Value = serde_json::from_str(events.lines().last().unwrap()).unwrap();
        assert_eq!(last["status"], "error");
        assert!(last.to_string().contains(key), "{last}");
    }
}

#[test]
fn reply_error_envelopes_preserve_terminal_codes_and_wait_advice() {
    use std::time::{Duration, Instant};
    use tiny_http::{Header, Response};

    let mut rows = vec![];
    for stream in [false, true] {
        let cases = [
            (
                json!({"type":"error","code":"quota_exceeded","error":{"message":"hidden"}}),
                Some("0"),
                None,
            ),
            (
                json!({"type":"error","code":"invalid_api_key","error":{"message":"hidden"}}),
                Some("0"),
                None,
            ),
            (
                json!({"type":"error","error":{"code":"server_overloaded","retry_after_ms":" 10 "}}),
                None,
                Some(10),
            ),
            (
                json!({"type":"error","error":{"code":"policy_capacity_unavailable"}}),
                Some("0.02"),
                Some(20),
            ),
            (
                json!({"type":"error","error":{"code":"server_overloaded"}}),
                None,
                None,
            ),
            (
                json!({"type":"error","error":{"code":"server_overloaded","retry_after_ms":"NaN"}}),
                None,
                None,
            ),
            (
                json!({"type":"error","error":{"code":"server_overloaded","retry_after_ms":"100"}}),
                None,
                None,
            ),
            (
                json!({"type":"response.failed","response":{"error":{"code":"quota_exceeded"}}}),
                Some("0"),
                None,
            ),
            (
                json!({"type":"response.failed","response":{"error":{"code":"server_overloaded","retry_after_ms":25}}}),
                None,
                Some(25),
            ),
            (
                json!({"type":"error","error":{"code":"server_overloaded","retry_after_ms":0}}),
                None,
                Some(0),
            ),
            (
                json!({"type":"error","error":{"code":"server_overloaded","retry_after_ms":"30"}}),
                Some("0.01"),
                Some(30),
            ),
            (
                json!({"type":"error","code":"server_overloaded","retry_after_ms":15,"error":{"message":"hidden"}}),
                None,
                Some(15),
            ),
        ];
        for (n, (mut event, header, expected_ms)) in cases.into_iter().enumerate() {
            let f = Fixture::new();
            fs::write(f.home.path().join("config.json"), json!({
                "stream":stream,"stream_max_retries":1,"retry_budget_s":0.05,"request_max_retries":0
            }).to_string()).unwrap();
            let mut child = f.task(&["--json"]);
            let mut first = f.request("/responses");
            let original = body(&mut first);
            event["request_id"] = json!("not-for-diagnostics");
            let payload = if stream {
                format!("data: {event}\n\n")
            } else {
                event.to_string()
            };
            let mime = if stream {
                "text/event-stream"
            } else {
                "application/json"
            };
            let mut response = Response::from_string(payload)
                .with_header(Header::from_bytes("Content-Type", mime).unwrap());
            if let Some(h) = header {
                response.add_header(Header::from_bytes("Retry-After", h).unwrap());
            }
            first.respond(response).unwrap();
            let mut calls = 1;
            let start = Instant::now();
            while child.try_wait().unwrap().is_none() {
                assert!(start.elapsed() < Duration::from_secs(6));
                if let Some(mut req) = f.server.recv_timeout(Duration::from_millis(15)).unwrap() {
                    calls += 1;
                    assert_eq!(body(&mut req), original);
                    reply(req, 200, text("recovered"));
                }
            }
            let out = child.wait_with_output().unwrap();
            let stdout = String::from_utf8(out.stdout).unwrap();
            let stderr = String::from_utf8(out.stderr).unwrap();
            assert!(
                !stdout.contains("not-for-diagnostics") && !stderr.contains("not-for-diagnostics")
            );
            let events = stdout
                .lines()
                .map(|s| serde_json::from_str::<Value>(s).unwrap())
                .collect::<Vec<_>>();
            let mut row = vec![
                u64::from(stream),
                n as u64,
                calls,
                u64::from(out.status.success()),
            ];
            for retry in events.iter().filter(|e| e["type"] == "retry") {
                assert_eq!(retry["layer"], "stream");
                row.push((retry["wait_s"].as_f64().unwrap() * 1000.).round() as u64);
            }
            let mut expected = vec![
                u64::from(stream),
                n as u64,
                1 + u64::from(expected_ms.is_some()),
                u64::from(expected_ms.is_some()),
            ];
            expected.extend(expected_ms);
            assert_eq!(row, expected, "{event} {stderr}");
            rows.push(row);
        }
    }
    super::design::observe("replyFaults.json", &rows);
}
