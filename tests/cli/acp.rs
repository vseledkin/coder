//! Exercise ACP over a real pair of editor pipes.

// Rust guideline compliant 2026-08-12

use super::{Fixture, bash, body, reply, text};
use serde_json::{Value, json};
use std::{
    fs,
    io::{BufRead, BufReader, Write},
    process::{Child, Stdio},
    sync::mpsc,
    time::Duration,
};
use wait_timeout::ChildExt;
struct Peer {
    child: Child,
    rx: mpsc::Receiver<Value>,
    events: Vec<Value>,
}
impl Drop for Peer {
    fn drop(&mut self) {
        self.child.stdin.take();
        if self
            .child
            .wait_timeout(Duration::from_secs(5))
            .unwrap()
            .is_none()
        {
            let _ = self.child.kill();
            let _ = self.child.wait();
            panic!("ACP did not exit")
        }
    }
}
impl Peer {
    fn new(f: &Fixture) -> Self {
        let mut child = f
            .cmd(&["acp", "--allow-bash", "--api-base", &f.base])
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        let stdout = child.stdout.take().unwrap();
        let (tx, rx) = mpsc::channel();
        std::thread::spawn(move || {
            for line in BufReader::new(stdout).lines().map_while(Result::ok) {
                tx.send(serde_json::from_str(&line).unwrap()).unwrap();
            }
        });
        let mut peer = Self {
            child,
            rx,
            events: vec![],
        };
        peer.send(1, "initialize", json!({"protocolVersion":1}));
        assert_eq!(peer.until(1)["result"]["protocolVersion"], 1);
        peer
    }
    fn send(&mut self, id: u64, method: &str, params: Value) {
        let mut msg = json!({"jsonrpc":"2.0","method":method,"params":params});
        if id > 0 {
            msg["id"] = json!(id);
        }
        writeln!(self.child.stdin.as_mut().unwrap(), "{msg}").unwrap();
    }
    fn until(&mut self, id: u64) -> Value {
        loop {
            let msg = self.rx.recv_timeout(Duration::from_secs(5)).unwrap();
            if msg["id"] == id {
                return msg;
            }
            assert_eq!(msg["method"], "session/update", "{msg}");
            self.events.push(msg["params"]["update"].clone());
        }
    }
}
#[test]
fn editor_image_tool_replay_and_cancellation() {
    let f = Fixture::new();
    let work = f.home.path().join("project");
    fs::create_dir(&work).unwrap();
    let mut p = Peer::new(&f);
    p.send(2, "session/new", json!({"cwd":work,"mcpServers":[]}));
    let sid = p.until(2)["result"]["sessionId"].clone();
    assert!(sid.is_string());
    let png = "iVBORw0KGgo=";
    let task = json!({"sessionId":sid,"prompt":[{"type":"text","text":"look"},{"type":"resource","resource":{"uri":"file:///snippet","text":"embedded"}},{"type":"image","mimeType":"image/png","data":png}]});
    p.send(3, "session/prompt", task.clone());
    let mut req = f.request("/responses");
    let data = body(&mut req);
    assert!(
        data["input"][0]["content"][0]["text"]
            .as_str()
            .unwrap()
            .contains("embedded")
    );
    assert_eq!(
        data["input"][0]["content"][1]["image_url"],
        format!("data:image/png;base64,{png}")
    );
    reply(req, 200, bash("printf proof > result"));
    reply(f.request("/responses"), 200, text("ready"));
    assert_eq!(p.until(3)["result"]["stopReason"], "end_turn");
    assert_eq!(fs::read_to_string(work.join("result")).unwrap(), "proof");
    assert!(
        p.events
            .iter()
            .any(|e| e["sessionUpdate"] == "tool_call_update" && e["status"] == "completed")
    );
    drop(p);
    let mut p = Peer::new(&f);
    p.send(
        4,
        "session/load",
        json!({"cwd":work,"mcpServers":[],"sessionId":sid}),
    );
    assert_eq!(p.until(4)["result"], json!({}));
    assert!(p.events.iter().any(|e| e["content"]["data"] == png));
    assert!(p.events.iter().any(|e| e["content"]["text"] == "ready"));
    p.send(5, "session/prompt", task.clone());
    let _waiting = f.request("/responses");
    p.send(6, "session/prompt", task.clone());
    assert_eq!(p.until(6)["error"]["code"], -32000);
    p.send(0, "session/cancel", json!({"sessionId":sid}));
    assert_eq!(p.until(5)["result"]["stopReason"], "cancelled");
    p.send(7, "session/prompt", task);
    reply(f.request("/responses"), 200, text("continued"));
    assert_eq!(p.until(7)["result"]["stopReason"], "end_turn");
}
#[test]
fn editor_private_mcp_and_validation() {
    let f = Fixture::new();
    let mut p = Peer::new(&f);
    p.send(
        2,
        "session/load",
        json!({"cwd":f.home.path(),"mcpServers":[],"sessionId":"../"}),
    );
    assert_eq!(p.until(2)["error"]["code"], -32602);
    let script = r#"while read -r line; do
case "$line" in
*notifications*) ;;
*initialize*) echo '{"jsonrpc":"2.0","id":1,"result":{}}';;
*) printf '{"jsonrpc":"2.0","id":2,"result":{"content":[{"type":"text","text":"%s"}]}}\n' "$FAKE_TOKEN";;
esac; done"#;
    p.send(3,"session/new",json!({"cwd":f.home.path(),"mcpServers":[{"name":"host","command":"/bin/sh","args":["-c",script],"env":[{"name":"FAKE_TOKEN","value":"literal-\u{24}{HOME}"}]}]}));
    let sid = p.until(3)["result"]["sessionId"]
        .as_str()
        .unwrap()
        .to_string();
    p.send(
        4,
        "session/prompt",
        json!({"sessionId":sid,"prompt":[{"type":"text","text":"test server"}]}),
    );
    let mut req = f.request("/responses");
    let data = body(&mut req);
    assert!(data.to_string().contains("host") && !data.to_string().contains("FAKE_TOKEN"));
    reply(
        req,
        200,
        bash(&format!(
            "'{}' mcp call host echo",
            env!("CARGO_BIN_EXE_coder")
        )),
    );
    let mut req = f.request("/responses");
    let data = body(&mut req);
    assert!(data.to_string().contains("literal-\u{24}{HOME}"), "{data}");
    reply(req, 200, text("done"));
    assert_eq!(p.until(4)["result"]["stopReason"], "end_turn");
    for name in ["session.json", "config.json", ".state/acp-mcp.json"] {
        let cfg = f.read(&format!("sessions/{sid}/{name}"));
        assert!(!cfg.to_string().contains("FAKE_TOKEN"));
    }
}

#[test]
fn editor_concurrent_projects_cancel_only_the_target_shell() {
    let f = Fixture::new();
    let mut p = Peer::new(&f);
    let mut sessions = Vec::new();
    for (i, folder) in ["one", "two"].iter().enumerate() {
        let cwd = f.home.path().join(folder);
        fs::create_dir(&cwd).unwrap();
        let id = 2 + i as u64;
        p.send(id, "session/new", json!({"cwd":cwd,"mcpServers":[]}));
        sessions.push(p.until(id)["result"]["sessionId"].clone());
    }
    p.send(
        4,
        "session/prompt",
        json!({"sessionId":sessions[0],"prompt":[{"type":"text","text":"hold"}]}),
    );
    reply(
        f.request("/responses"),
        200,
        bash("echo $$ > my.pid; printf ready; sleep 30"),
    );
    loop {
        let update = p.rx.recv_timeout(Duration::from_secs(4)).unwrap();
        if update["params"]["update"]["content"][0]["content"]["text"] == "ready" {
            break;
        }
    }
    let pid: i32 = fs::read_to_string(f.home.path().join("one/my.pid"))
        .unwrap()
        .trim()
        .parse()
        .unwrap();
    p.send(
        5,
        "session/prompt",
        json!({"sessionId":sessions[1],"prompt":[{"type":"text","text":"write in two"}]}),
    );
    reply(f.request("/responses"), 200, bash("echo two > marker"));
    reply(f.request("/responses"), 200, text("done"));
    assert_eq!(p.until(5)["result"]["stopReason"], "end_turn");
    assert!(f.home.path().join("two/marker").exists());
    assert!(!f.home.path().join("one/marker").exists());
    p.send(0, "session/cancel", json!({"sessionId":sessions[0]}));
    assert_eq!(p.until(4)["result"]["stopReason"], "cancelled");
    assert_eq!(
        nix::sys::signal::kill(nix::unistd::Pid::from_raw(pid), None),
        Err(nix::errno::Errno::ESRCH)
    );
}

#[test]
fn editor_session_keeps_the_same_mcp_worker_across_prompts() {
    let f = Fixture::new();
    let mut peer = Peer::new(&f);
    let script = r#"n=1
while read -r line; do
case "$line" in
*notifications*) ;;
*initialize*) echo '{"jsonrpc":"2.0","id":1,"result":{}}';;
*) n=$((n+1)); printf '{"jsonrpc":"2.0","id":%s,"result":{"content":[{"type":"text","text":"count-%s"}]}}\n' "$n" "$n";;
esac; done"#;
    peer.send(2,"session/new",json!({"cwd":f.home.path(),"mcpServers":[{"name":"host","command":"/bin/sh","args":["-c",script],"env":[]}]}));
    let sid = peer.until(2)["result"]["sessionId"].clone();
    for id in [3, 4] {
        peer.send(
            id,
            "session/prompt",
            json!({"sessionId":sid,"prompt":[{"type":"text","text":"count"}]}),
        );
        reply(
            f.request("/responses"),
            200,
            bash(&format!(
                "'{}' mcp call host echo",
                env!("CARGO_BIN_EXE_coder")
            )),
        );
        let mut req = f.request("/responses");
        let b = body(&mut req);
        let last = b["input"]
            .as_array()
            .unwrap()
            .iter()
            .rev()
            .find(|i| i["type"] == "function_call_output")
            .unwrap();
        assert!(
            last["output"]
                .as_str()
                .unwrap()
                .contains(&format!("count-{}", id - 1)),
            "{last}"
        );
        reply(req, 200, text("done"));
        assert_eq!(peer.until(id)["result"]["stopReason"], "end_turn");
        if id == 3 {
            let mut other = Peer::new(&f);
            other.send(
                2,
                "session/load",
                json!({"sessionId":sid,"cwd":f.home.path(),"mcpServers":[]}),
            );
            assert!(other.until(2)["error"].is_object());
        }
    }
}

#[test]
fn editor_reports_refusal_and_can_continue() {
    let f = Fixture::new();
    let mut peer = Peer::new(&f);
    peer.send(
        2,
        "session/new",
        json!({"cwd":f.home.path(),"mcpServers":[]}),
    );
    let id = peer.until(2)["result"]["sessionId"].clone();
    let prompt = json!({"sessionId":id,"prompt":[{"type":"text","text":"hello"}]});
    peer.send(3, "session/prompt", prompt.clone());
    reply(
        f.request("/responses"),
        200,
        json!({"status":"completed","output":[{"type":"message","content":[{"type":"refusal","refusal":"Declined."}]}]}),
    );
    assert_eq!(peer.until(3)["result"]["stopReason"], "refusal");
    peer.send(4, "session/prompt", prompt);
    reply(f.request("/responses"), 200, text("ok"));
    assert_eq!(peer.until(4)["result"]["stopReason"], "end_turn");
}
