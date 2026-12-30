//! Exchange ACP frames with a single bounded Coder process.

// Rust guideline compliant 2026-08-12

use super::{Command, Context, Result, Stdio, Write, ensure, json};
use serde_json::Value;
use std::{
    io::{BufRead, BufReader},
    process::{Child, ChildStdin},
    sync::{
        atomic::{AtomicBool, Ordering},
        mpsc::{self, Receiver},
    },
    time::{Duration, Instant},
};

pub(super) struct Peer {
    child: Child,
    input: ChildStdin,
    rx: Receiver<String>,
    deadline: Instant,
}
impl Drop for Peer {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
impl Peer {
    pub(super) fn spawn(command: &mut Command, timeout: Duration) -> Result<Self> {
        let mut child = command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()?;
        let input = child.stdin.take().context("ACP input")?;
        let out = child.stdout.take().context("ACP output")?;
        let (tx, rx) = mpsc::sync_channel(32);
        std::thread::spawn(move || {
            for line in BufReader::new(out).lines().map_while(Result::ok) {
                if tx.send(line).is_err() {
                    break;
                }
            }
        });
        Ok(Self {
            child,
            input,
            rx,
            deadline: Instant::now() + timeout,
        })
    }
    /// Keep one deadline across all prompts, even when the ACP clock resets.
    pub(super) fn constrain(&mut self, deadline: Instant) {
        self.deadline = self.deadline.min(deadline);
    }
    pub(super) fn send(&mut self, id: u64, method: &str, params: Value) -> Result<()> {
        writeln!(
            self.input,
            "{}",
            json!({"jsonrpc":"2.0","id":id,"method":method,"params":params})
        )?;
        Ok(())
    }
    pub(super) fn until(&self, id: u64, stop: &AtomicBool) -> Result<Value> {
        loop {
            ensure!(
                !stop.load(Ordering::Relaxed) && Instant::now() < self.deadline,
                "Stopped"
            );
            let line = match self.rx.recv_timeout(Duration::from_millis(200)) {
                Err(mpsc::RecvTimeoutError::Timeout) => continue,
                other => other?,
            };
            let event: Value = serde_json::from_str(&line)?;
            if event["id"] == id && event.get("method").is_none() {
                ensure!(event["error"].is_null(), "ACP call failed");
                return Ok(event["result"].clone());
            }
        }
    }
}
