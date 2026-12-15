//! Check MCP transports using real child processes and a local HTTP server.

// Rust guideline compliant 2026-08-12

use super::{Fixture, body, header, reply, success};
use serde_json::{Value, json};
use std::{fs, io::Write, time::Duration};
use wait_timeout::ChildExt;

#[test]
fn stdio_uses_the_registered_directory_and_skips_startup_diagnostics() {
    let f = Fixture::new();
    let dir = f.home.path().join("worker");
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("marker"), "test").unwrap();
    let worker = r#"test -f marker || exit 2
printf '%s\n' 'starting' '' 'null' '[]' '"ready"' '42' 'true' '{"id":1,"log":"not a response"}'
read -r request
echo '{"jsonrpc":"2.0","id":1,"result":{}}'
read -r ready
read -r request
case "$request" in
  *tools/call*) printf '{"id":2,"error":{"message":"Denied %s"}}\n' "$PRIVATE" ; exit ;;
esac
echo '{"jsonrpc":"2.0","id":2,"result":{"tools":[null,{},{"name":"found"}]}}'"#;
    let cfg = json!({"mcp_servers":{"test":{
        "command":"/bin/sh","args":["-c",worker],"cwd":dir,
        "env":{"PRIVATE":"${TEST_VALUE}"}
    }}});
    fs::write(f.home.path().join("config.json"), cfg.to_string()).unwrap();
    let out = success(f.cmd(&["mcp", "tools", "test", "--json"]).spawn().unwrap());
    assert_eq!(
        serde_json::from_str::<Value>(&out).unwrap(),
        json!([{"name":"found"}])
    );
    let failed = f
        .cmd(&["mcp", "call", "test", "found"])
        .env("TEST_VALUE", "fixture-private")
        .output()
        .unwrap();
    assert_eq!(failed.status.code(), Some(1));
    let message = String::from_utf8(failed.stderr).unwrap();
    assert!(message.contains("Denied") && !message.contains("fixture-private"));
}

#[test]
fn tools_pagination_rejects_cycles_and_partial_lists_but_allows_the_last_page() {
    let f = Fixture::new();
    let worker = r#"read -r init
echo '{"jsonrpc":"2.0","id":1,"result":{}}'
read -r ready
id=1
for page do
    IFS= read -r request || exit 1
    printf '%s\n' "$request" >> requests
    id=$((id+1))
    printf '{"jsonrpc":"2.0","id":%d,"result":%s}\n' "$id" "$page"
done"#;
    let page = |n: u64, next: Value| json!({"tools":[{"name":format!("t{n}")}],"nextCursor":next});
    let first = page(1, json!("中 /+?="));
    let mut cases = vec![
        vec![json!({"tools":[]})],
        vec![first.clone(), json!({"tools":[]})],
        vec![first.clone(), page(2, json!(""))],
        vec![json!({"tools":[],"nextCursor":"x"}), page(2, Value::Null)],
    ];
    let mut rejected = vec![
        vec![first.clone(), page(2, json!("b")), first.clone()],
        vec![page(1, json!(123))],
        vec![first.clone(), page(2, json!(false))],
        vec![first.clone(), page(2, json!(0))],
        vec![json!({})],
        vec![first.clone(), json!({})],
        vec![first.clone(), json!({"tools":null})],
        vec![first.clone(), json!({"tools":"partial"})],
        vec![first.clone(), Value::Null],
    ];
    let full = || {
        (1..50)
            .map(|n| page(n, json!(n.to_string())))
            .collect::<Vec<_>>()
    };
    let mut complete = full();
    complete.push(page(50, Value::Null));
    cases.push(complete);
    for last in [page(50, json!("50")), page(50, json!("1")), json!({})] {
        let mut pages = full();
        pages.push(last);
        // A 51st page must never be requested, even when it would terminate.
        pages.push(page(51, Value::Null));
        rejected.push(pages);
    }

    let valid = cases.len();
    cases.extend(rejected);
    let mut rows = vec![];
    let trace = f.home.path().join("requests");
    for (case, pages) in cases.into_iter().enumerate() {
        fs::write(&trace, "").unwrap();
        let mut args = vec!["-c".to_owned(), worker.into(), "pages".into()];
        args.extend(pages.iter().map(Value::to_string));
        let cfg = json!({"mcp_servers":{"pages":{"command":"/bin/sh","args":args}}});
        fs::write(f.home.path().join("config.json"), cfg.to_string()).unwrap();
        let out = f
            .cmd(&["mcp", "tools", "pages", "--json"])
            .output()
            .unwrap();
        let requests = fs::read_to_string(&trace).unwrap();
        for (i, line) in requests.lines().enumerate() {
            let msg: Value = serde_json::from_str(line).unwrap();
            assert_eq!(msg["method"], "tools/list");
            if i == 0 {
                assert!(msg.get("params").is_none());
            } else {
                assert_eq!(msg["params"], json!({"cursor":pages[i-1]["nextCursor"]}));
            }
        }
        let count = requests.lines().count();
        assert!((1..=50).contains(&count));
        assert_eq!(out.status.success(), case < valid, "case {case}: {out:?}");
        let mut row = vec![case as u64, count as u64];
        if out.status.success() {
            let tools: Vec<Value> = serde_json::from_slice(&out.stdout).unwrap();
            let expected: Vec<_> = pages
                .iter()
                .flat_map(|p| p["tools"].as_array().unwrap())
                .collect();
            assert_eq!(tools.iter().collect::<Vec<_>>(), expected);
            row.push(0);
            for tool in tools {
                let name = tool["name"].as_str().unwrap();
                row.push(name.strip_prefix('t').unwrap().parse().unwrap());
            }
        } else {
            assert_eq!(out.status.code(), Some(1));
            assert!(out.stdout.is_empty());
            let error = String::from_utf8_lossy(&out.stderr);
            row.push(if error.contains("expected a tools array") {
                1
            } else if error.contains("Invalid tools/list cursor") {
                2
            } else if error.contains("Repeated tools/list cursor") {
                3
            } else if error.contains("50 pages") {
                4
            } else {
                panic!("case {case}: {error}");
            });
        }
        rows.push(row);
    }
    super::design::observe("toolPages.json", &rows);
}

#[test]
fn streaming_http_finishes_on_the_matching_result_or_error_without_waiting_for_eof() {
    let f = Fixture::new();
    success(
        f.cmd(&["mcp", "add", "remote", "--url", &f.base])
            .spawn()
            .unwrap(),
    );
    for (ending, failed) in [("\n", false), ("\r\n", true), ("\r", false)] {
        let mut child = f
            .cmd(&["mcp", "call", "remote", "run", "--timeout", "5"])
            .spawn()
            .unwrap();
        reply(
            f.request("/"),
            200,
            json!({"jsonrpc":"2.0","id":1,"result":{"protocolVersion":"2025-06-18"}}),
        );
        reply(f.request("/"), 202, json!({}));
        let mut socket = f.request("/").into_writer();
        let result = if failed {
            json!({"id":2,"error":{"message":"tool failed"}})
        } else {
            json!({"id":2,"result":{"content":[{"type":"text","text":"ok"}]}})
        };
        // Deliberately leave the response body open until the CLI exits.
        let events = format!(": ready\n\ndata: starting\n\ndata: {{\"id\":2,\"log\":\"skip\"}}\n\ndata: {{\"id\":99,\"result\":{{}}}}\n\ndata: {result}\n\n").replace('\n',ending);
        write!(socket, "HTTP/1.1 200 OK\r\nContent-Type: text/event-stream; charset=utf-8\r\nContent-Length: 65536\r\n\r\n{events}").unwrap();
        socket.flush().unwrap();
        let status = child
            .wait_timeout(Duration::from_secs(2))
            .unwrap()
            .expect("client waited for EOF");
        let out = child.wait_with_output().unwrap();
        assert_eq!(status.success(), !failed);
        if failed {
            assert!(String::from_utf8_lossy(&out.stderr).contains("tool failed"));
        } else {
            assert_eq!(out.stdout, b"ok\n");
        }
    }
}

#[test]
fn editor_binding_history_never_falls_back_to_a_global_server() {
    let f = Fixture::new();
    let dir = f.home.path().join("editor");
    fs::create_dir_all(dir.join(".state")).unwrap();
    let marker = dir.join(".state/acp-mcp.json");
    fs::write(
        f.home.path().join("config.json"),
        json!({"mcp_servers":{"host":{
            "command":"/bin/sh","args":["-c","touch global-ran; exit 1"]
        }}})
        .to_string(),
    )
    .unwrap();
    let info = dir.join("session.json");
    let command = || {
        f.cmd(&["mcp", "tools", "host"])
            .env("CODER_SESSION", &dir)
            .output()
            .unwrap()
    };
    for (metadata, binding, error) in [
        (
            json!({}),
            Some(json!({"names":[],"removed":["host"],"socket":""})),
            "no longer",
        ),
        (
            json!({"acp_mcp_names":["host"]}),
            Some(json!({"names":[],"socket":""})),
            "no longer",
        ),
        (json!({"acp_mcp_names":["host"]}), None, "reconnect"),
        (
            json!({}),
            Some(json!({"names":"secret","socket":""})),
            "unreadable",
        ),
        (
            json!({}),
            Some(json!({"names":[],"removed":["secret name"],"socket":""})),
            "unreadable",
        ),
        (
            json!({"acp_mcp_names":7}),
            Some(json!({"names":[],"socket":""})),
            "unreadable",
        ),
        (json!({}), Some(Value::Null), "unreadable"),
    ] {
        fs::write(&info, metadata.to_string()).unwrap();
        if let Some(binding) = binding {
            fs::write(&marker, binding.to_string()).unwrap();
        } else {
            fs::remove_file(&marker).unwrap();
        }
        let out = command();
        assert!(!f.home.path().join("global-ran").exists(), "{metadata}");
        assert_eq!(out.status.code(), Some(1));
        let text = String::from_utf8(out.stderr).unwrap();
        assert!(text.contains(error) && !text.contains("secret"), "{text}");
    }
}

fn initialize_http(f: &Fixture, session: &str) {
    use tiny_http::{Header, Response};
    let mut req = f.request("/mcp");
    assert_eq!(body(&mut req)["method"], "initialize");
    req.respond(
        Response::from_string(
            r#"{"jsonrpc":"2.0","id":1,"result":{"protocolVersion":"2025-03-26"}}"#,
        )
        .with_header(Header::from_bytes("Mcp-Session-Id", session).unwrap()),
    )
    .unwrap();
    let mut ready = f.request("/mcp");
    assert_eq!(body(&mut ready)["method"], "notifications/initialized");
    assert_eq!(header(&ready, "Mcp-Session-Id"), Some(session));
    assert_eq!(header(&ready, "Mcp-Protocol-Version"), Some("2025-03-26"));
    ready
        .respond(
            Response::empty(202).with_header(Header::from_bytes("Mcp-Session-Id", "").unwrap()),
        )
        .unwrap();
}

#[test]
fn http_errors_redact_server_credentials_and_preserve_session_headers() {
    use tiny_http::{Header, Response};
    let f = Fixture::new();
    let cfg = json!({"mcp_servers":{"remote":{
        "url":format!("{}/mcp",f.base),
        "headers":{"X-Private":"${TEST_VALUE}","Authorization":"Bearer test-access"}
    }}});
    fs::write(f.home.path().join("config.json"), cfg.to_string()).unwrap();
    let child = f
        .cmd(&["mcp", "call", "remote", "echo", "--timeout", "3"])
        .env("TEST_VALUE", "synthetic-only")
        .spawn()
        .unwrap();
    initialize_http(&f, "active-session");
    let req = f.request("/mcp");
    assert_eq!(header(&req, "X-Private"), Some("synthetic-only"));
    assert_eq!(header(&req, "Mcp-Session-Id"), Some("active-session"));
    let event =
        json!({"id":2,"error":{"message":"Rejected synthetic-only test-access active-session"}});
    req.respond(
        Response::from_string(format!("\u{feff}data: {event}\n\n"))
            .with_header(Header::from_bytes("Content-Type", "text/event-stream").unwrap()),
    )
    .unwrap();
    let out = child.wait_with_output().unwrap();
    assert_eq!(out.status.code(), Some(1));
    assert!(out.stdout.is_empty());
    let message = String::from_utf8(out.stderr).unwrap();
    assert!(message.contains("Rejected"), "{message}");
    for secret in ["synthetic-only", "test-access", "active-session"] {
        assert!(!message.contains(secret));
    }
}

#[test]
fn editor_http_reuses_a_valid_session_after_a_tool_error_and_reopens_after_expiry() {
    use std::process::{Child, Stdio};
    use std::time::Instant;
    // The broker is normally owned by ACP and stays alive across invocations.
    struct Broker(Child);
    impl Drop for Broker {
        fn drop(&mut self) {
            let _ = self.0.kill();
            let _ = self.0.wait();
        }
    }
    let f = Fixture::new();
    let socket = f.home.path().join("broker");
    let dir = f.home.path().join("editor");
    fs::create_dir_all(dir.join(".state")).unwrap();
    fs::write(
        dir.join(".state/acp-mcp.json"),
        json!({"names":["host"],"socket":socket}).to_string(),
    )
    .unwrap();
    let cfg = json!({"socket":socket,"mcp_servers":{"host":{"url":format!("{}/mcp",f.base),"_literal":true}}});
    let mut broker = Broker(
        f.cmd(&["mcp", "_editor"])
            .stdin(Stdio::piped())
            .spawn()
            .unwrap(),
    );
    writeln!(broker.0.stdin.take().unwrap(), "{cfg}").unwrap();
    let start = Instant::now();
    while !socket.exists() {
        assert!(start.elapsed() < Duration::from_secs(4) && broker.0.try_wait().unwrap().is_none());
        std::thread::sleep(Duration::from_millis(10));
    }
    let call = || {
        f.cmd(&["mcp", "call", "host", "echo", "--timeout", "3"])
            .env("CODER_SESSION", &dir)
            .spawn()
            .unwrap()
    };
    let request = |session: &str, id| {
        let mut req = f.request("/mcp");
        assert_eq!(header(&req, "Mcp-Session-Id"), Some(session));
        let packet = body(&mut req);
        assert_eq!(packet["method"], "tools/call");
        assert_eq!(packet["id"], id);
        req
    };
    let failed = |child: Child| {
        let out = child.wait_with_output().unwrap();
        assert_eq!(out.status.code(), Some(1));
        assert!(out.stdout.is_empty());
        assert!(!String::from_utf8_lossy(&out.stderr).contains("sensitive"));
    };
    let child = call();
    initialize_http(&f, "original");
    reply(
        request("original", 2),
        200,
        json!({"id":2,"error":{"code":-32602,"message":"sensitive"}}),
    );
    failed(child);
    let child = call();
    reply(
        request("original", 3),
        404,
        json!({"error":"sensitive expired session"}),
    );
    failed(child);
    assert!(f.server.try_recv().unwrap().is_none());
    let child = call();
    initialize_http(&f, "fresh");
    reply(
        request("fresh", 2),
        200,
        json!({"id":2,"result":{"content":[{"type":"text","text":"ok"}]}}),
    );
    assert_eq!(success(child), "ok\n");
}

#[test]
fn blocked_stdio_write_times_out_and_retires_the_partial_worker() {
    for persistent in [false, true] {
        let f = Fixture {
            home: tempfile::tempdir_in("/tmp").unwrap(),
            ..Fixture::new()
        };
        let root = f.home.path();
        // The first server keeps stdin open without reading another byte.
        // No next call can safely append to the partial JSON frame.
        let script = r#"echo $$ >> starts
read -r init
echo '{"jsonrpc":"2.0","id":1,"result":{}}'
read -r ready
if [ ! -e first ]; then
    : > first
    exec sleep 5
fi
head -n 1 >> calls || exit 1
echo '{"jsonrpc":"2.0","id":2,"result":{"content":[{"type":"text","text":"restored"}]}}'
read -r again"#;
        let settings = json!({"mcp_servers":{"stall":{"command":"/bin/sh","args":["-c",script],"persistent":persistent}}});
        fs::write(root.join("config.json"), settings.to_string()).unwrap();
        let input = root.join("arguments");
        let payload = json!({"data":"x".repeat(2_000_000)});
        fs::write(&input, payload.to_string()).unwrap();
        let mut child = f
            .cmd(&["mcp", "call", "stall", "echo", "-", "--timeout", "0.5"])
            .stdin(fs::File::open(&input).unwrap())
            .spawn()
            .unwrap();
        if child
            .wait_timeout(Duration::from_secs(3))
            .unwrap()
            .is_none()
        {
            let _ = child.kill();
            let _ = child.wait();
            panic!("MCP input blocked beyond the request deadline");
        }
        let out = child.wait_with_output().unwrap();
        assert_eq!(out.status.code(), Some(1));
        assert!(out.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&out.stderr)
                .contains("no answer from the server in 0.5 seconds"),
            "{out:?}"
        );
        // A fresh, responsive worker must receive the entire large frame.
        fs::write(
            &input,
            json!({"data":payload["data"], "retry":true}).to_string(),
        )
        .unwrap();
        assert_eq!(
            success(
                f.cmd(&["mcp", "call", "stall", "echo", "-", "--timeout", "3"])
                    .stdin(fs::File::open(input).unwrap())
                    .spawn()
                    .unwrap()
            ),
            "restored\n"
        );
        success(f.cmd(&["mcp", "remove", "stall"]).spawn().unwrap());
        assert_eq!(
            fs::read_to_string(root.join("starts"))
                .unwrap()
                .lines()
                .count(),
            2
        );
        let calls = fs::read_to_string(root.join("calls")).unwrap();
        let req: Value = serde_json::from_str(&calls).unwrap();
        assert_eq!(req["params"]["arguments"]["retry"], true);
        assert!(req["params"]["arguments"]["data"] == payload["data"]);
    }
}

#[test]
fn persistent_servers_with_colliding_names_keep_separate_state() {
    let f = Fixture {
        home: tempfile::tempdir_in("/tmp").unwrap(),
        ..Fixture::new()
    };
    let root = f.home.path();
    let worker = r#"echo $$ >> starts
read -r init
echo '{"jsonrpc":"2.0","id":1,"result":{}}'
read -r ready
id=1
while read -r request; do
    id=$((id+1))
    printf '{"jsonrpc":"2.0","id":%d,"result":{"content":[{"type":"text","text":"%d/%d"}]}}\n' "$id" "$$" "$((id-1))"
done"#;
    let spec = json!({"command":"/bin/sh","args":["-c",worker],"persistent":true});
    let names = [
        "persistent-server-000001",
        "persistent-server-000002",
        "Counter",
        "counter",
    ];
    let mut cfg = json!({"mcp_servers":{}});
    for name in names {
        cfg["mcp_servers"][name] = spec.clone();
    }
    fs::write(root.join("config.json"), cfg.to_string()).unwrap();
    let call = |name: &str| {
        success(
            f.cmd(&["mcp", "call", name, "count", "--timeout", "3"])
                .spawn()
                .unwrap(),
        )
    };
    let first = names.map(call);
    let second = names.map(call);
    for name in names {
        success(f.cmd(&["mcp", "remove", name]).spawn().unwrap());
    }
    assert_eq!(
        fs::read_to_string(root.join("starts"))
            .unwrap()
            .lines()
            .count(),
        names.len()
    );
    for (before, after) in first.iter().zip(second) {
        let pid = before.strip_suffix("/1\n").unwrap();
        assert_eq!(after, format!("{pid}/2\n"));
    }
}

#[test]
fn persistent_initialize_uses_the_callers_deadline_and_allows_immediate_restart() {
    let f = Fixture {
        home: tempfile::tempdir_in("/tmp").unwrap(),
        ..Fixture::new()
    };
    let worker = r#"echo $$ >> starts
read -r init
if [ ! -e first ]; then
    : > first
    exec sleep 5
fi
echo '{"jsonrpc":"2.0","id":1,"result":{}}'
read -r ready
read -r request
echo '{"jsonrpc":"2.0","id":2,"result":{"tools":[{"name":"ready"}]}}'
read -r again"#;
    let cfg = json!({"mcp_servers":{"slow":{"command":"/bin/sh","args":["-c",worker],"persistent":true}}});
    fs::write(f.home.path().join("config.json"), cfg.to_string()).unwrap();
    let invoke = |seconds: &str| {
        f.cmd(&["mcp", "tools", "slow", "--timeout", seconds, "--json"])
            .output()
            .unwrap()
    };
    let blocked = invoke("0.4");
    let retry = invoke("1");
    success(f.cmd(&["mcp", "remove", "slow"]).spawn().unwrap());
    assert_eq!(blocked.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&blocked.stderr)
            .contains("no answer from the server in 0.4 seconds"),
        "{blocked:?}"
    );
    assert!(retry.status.success(), "{retry:?}");
    assert_eq!(
        serde_json::from_slice::<Value>(&retry.stdout).unwrap(),
        json!([{"name":"ready"}])
    );
    assert_eq!(
        fs::read_to_string(f.home.path().join("starts"))
            .unwrap()
            .lines()
            .count(),
        2
    );
}
