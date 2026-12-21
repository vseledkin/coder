//! Exercise the archive with real local ACP processes and synthetic responses.

// Rust guideline compliant 2026-08-12

use super::*;
use serde_json::Value;
use std::{
    io::{BufRead, BufReader},
    process::{Child, ChildStdin},
    sync::mpsc::{self, Receiver},
    time::Duration,
};
use tiny_http::{Header, Response, Server};

struct Peer {
    child: Child,
    input: ChildStdin,
    rx: Receiver<String>,
}
impl Drop for Peer {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
impl Peer {
    fn start(a: &Archive, base: &str, policy: &str) -> Result<Self> {
        let mut child = Command::new(&a.coder)
            .env_clear()
            .env("PATH", "/usr/bin:/bin")
            .env("HOME", &a.home)
            .env("CODER_HOME", &a.home)
            .current_dir(&a.home)
            .args([
                "--context-policy",
                policy,
                "--max-turns",
                "3",
                "acp",
                "--allow-bash",
                "--model",
                MODEL,
                "--effort",
                EFFORT,
                "--api-base",
                base,
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()?;
        let input = child.stdin.take().context("ACP input")?;
        let out = child.stdout.take().context("ACP output")?;
        let (tx, rx) = mpsc::channel();
        std::thread::spawn(move || {
            for line in BufReader::new(out).lines().map_while(Result::ok) {
                if tx.send(line).is_err() {
                    break;
                }
            }
        });
        Ok(Self { child, input, rx })
    }
    fn send(&mut self, id: u64, method: &str, params: Value) -> Result<()> {
        writeln!(
            self.input,
            "{}",
            json!({"jsonrpc":"2.0","id":id,"method":method,"params":params})
        )?;
        Ok(())
    }
    fn until(&self, id: u64) -> Result<Value> {
        loop {
            let event: Value =
                serde_json::from_str(&self.rx.recv_timeout(Duration::from_secs(10))?)?;
            if event["id"] == id {
                ensure!(event["error"].is_null(), "ACP call failed");
                return Ok(event["result"].clone());
            }
        }
    }
}

fn capture(a: &Archive, policy: &str, grade: Grade) -> Result<()> {
    let server = Server::http("127.0.0.1:0").map_err(|_| anyhow::anyhow!("Fixture listener"))?;
    let mut peer = Peer::start(a, &format!("http://{}", server.server_addr()), policy)?;
    peer.send(1, "initialize", json!({"protocolVersion":1}))?;
    peer.until(1)?;
    peer.send(2, "session/new", json!({"cwd":a.home,"mcpServers":[]}))?;
    let session = peer.until(2)?;
    let sid = session["sessionId"]
        .as_str()
        .context("Missing synthetic session")?;
    a.begin(policy, sid, Some("a".repeat(64)))?;
    assert!(a.begin(policy, sid, Some("a".repeat(64))).is_err());
    peer.send(
        3,
        "session/prompt",
        json!({"sessionId":sid,"prompt":[{"type":"text","text":"Check the example"}]}),
    )?;
    for (n,output) in [json!({"type":"function_call","name":"bash","call_id":"test-1","arguments":json!({"command":"echo sample","description":"Print the synthetic test value"}).to_string()}),json!({"type":"message","role":"assistant","content":[{"type":"output_text","text":"Checked"}]})].into_iter().enumerate(){
        let req=server.recv_timeout(Duration::from_secs(10))?.context("Missing local provider call")?;
        let body=json!({"status":"completed","output":[output],"usage":{"input_tokens":2000,"input_tokens_details":{"cached_tokens":n*1024},"output_tokens":20}});
        req.respond(Response::from_string(body.to_string()).with_header(Header::from_bytes("Content-Type","application/json").expect("Static header")))?;
    }
    ensure!(
        peer.until(3)?["stopReason"] == "end_turn",
        "Unexpected ACP stop"
    );
    drop(peer);
    a.seal(policy, grade)?;
    assert!(a.seal(policy, grade).is_err());
    fs::remove_dir_all(a.home.join("sessions").join(sid))?;
    fs::remove_dir_all(a.home.join("trace").join(sid))?;
    let (_, saved, e) = a.check(policy)?;
    assert!(saved == grade && e.recorded() && e.accounted());
    assert_eq!(e.requests.len(), 2);
    assert_eq!(e.tools.len(), 1);
    Ok(())
}

#[test]
#[ignore = "requires the local Coder binary; exercised by the conformance gate"]
fn independent_acp_archive() -> Result<()> {
    let home = tempfile::tempdir()?;
    let coder =
        std::env::var_os("CODER_TRAJECTORY_BINARY").context("Set CODER_TRAJECTORY_BINARY")?;
    let a = Archive::new(home.path(), "fixture".into(), Path::new(&coder))?;
    assert!(!a.report()?);
    for policy in POLICIES {
        capture(
            &a,
            policy,
            if policy == "core" {
                Grade::Failed
            } else {
                Grade::Passed
            },
        )?;
    }
    assert!(a.report()?);
    let rows = observe::compare(std::slice::from_ref(&a))?;
    assert_eq!(rows.len(), 4);
    assert_eq!(rows[0]["attempts"][0]["usage"]["cached_reads"], 1024);
    assert_eq!(rows[0]["attempts"][0]["usage"]["input"], 4000);
    assert!(rows[1]["logged_usd_per_success"].is_null());
    assert!(rows[1]["logged_usd"].as_f64().is_some_and(|v| v > 0.));
    assert!(
        observe::compare(&[
            Archive::new(home.path(), "fixture".into(), Path::new(&coder))?,
            Archive::new(home.path(), "fixture".into(), Path::new(&coder))?
        ])
        .is_err()
    );
    let journal = a.root.join("full/evidence/sessions/run/log/journal.jsonl");
    assert_eq!(journal.metadata()?.mode() & 0o777, 0o600);
    fs::write(&journal, b"{}\n")?;
    assert!(a.check("full").is_err());
    assert!(!a.report()?);
    Ok(())
}

#[test]
fn partial_evidence_is_retained_and_links_are_rejected() -> Result<()> {
    let home = tempfile::tempdir()?;
    let source = home.path().join("sessions/stopped");
    fs::create_dir_all(source.join("log/outputs"))?;
    fs::write(
        source.join("log/journal.jsonl"),
        b"{\"type\":\"model_call\"}\n",
    )?;
    let binary = std::env::current_exe()?;
    let a = Archive::new(home.path(), "partial".into(), &binary)?;
    a.begin("full", "stopped", None)?;
    a.seal("full", Grade::Interrupted)?;
    let archived = a.root.join("full/evidence/sessions/run/log/journal.jsonl");
    assert_eq!(
        fs::read(archived)?,
        fs::read(source.join("log/journal.jsonl"))?
    );
    assert!(a.seal("full", Grade::Passed).is_err());
    assert!(a.begin("../bad", "stopped", None).is_err());
    assert!(a.begin("core", "../stopped", None).is_err());
    a.begin("core", "stopped", None)?;
    std::os::unix::fs::symlink(
        source.join("log/journal.jsonl"),
        source.join("log/outputs/linked.txt"),
    )?;
    assert!(a.seal("core", Grade::Failed).is_err());
    assert!(a.root.join("core/plan.json").exists());
    assert!(!a.root.join("core/evidence").exists());
    Ok(())
}
