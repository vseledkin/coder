//! Check MCP transports using real child processes and a local HTTP server.

// Rust guideline compliant 2026-08-12

use super::{Fixture, reply, success};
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
echo '{"jsonrpc":"2.0","id":2,"result":{"tools":[null,{},{"name":"found"}]}}'"#;
    let cfg = json!({"mcp_servers":{"test":{"command":"/bin/sh","args":["-c",worker],"cwd":dir}}});
    fs::write(f.home.path().join("config.json"), cfg.to_string()).unwrap();
    let out = success(f.cmd(&["mcp", "tools", "test", "--json"]).spawn().unwrap());
    assert_eq!(
        serde_json::from_str::<Value>(&out).unwrap(),
        json!([{"name":"found"}])
    );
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
    for failed in [false, true] {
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
        write!(socket, "HTTP/1.1 200 OK\r\nContent-Type: text/event-stream; charset=utf-8\r\nContent-Length: 65536\r\n\r\ndata: starting\n\ndata: {{\"id\":2,\"log\":\"skip\"}}\n\ndata: {{\"id\":99,\"result\":{{}}}}\n\ndata: {result}\n\n").unwrap();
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
