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
while read -r request; do
    id=$((id+1))
    next=' ,"nextCursor":"page'"$id"'"'
    case "$MODE" in
        cycle) next=',"nextCursor":"same"';;
        invalid) next=',"nextCursor":123';;
        valid) if test "$id" = 51; then next=; fi;;
    esac
    echo '{"jsonrpc":"2.0","id":'"$id"',"result":{"tools":[{"name":"tool'"$id"'"}]'"$next"'}}'
done"#;
    success(
        f.cmd(&["mcp", "add", "pages", "--", "/bin/sh", "-c", worker])
            .spawn()
            .unwrap(),
    );
    let list = |mode: &str| {
        f.cmd(&["mcp", "tools", "pages", "--json"])
            .env("MODE", mode)
            .output()
            .unwrap()
    };
    for (mode, expected) in [
        ("cycle", "cursor"),
        ("invalid", "cursor"),
        ("endless", "50 pages"),
    ] {
        let out = list(mode);
        assert_eq!(out.status.code(), Some(1));
        assert!(out.stdout.is_empty());
        assert!(String::from_utf8_lossy(&out.stderr).contains(expected));
    }
    let out = list("valid");
    assert!(out.status.success());
    let tools: Vec<Value> = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(tools.len(), 50);
    assert_eq!(tools[49]["name"], "tool51");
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
