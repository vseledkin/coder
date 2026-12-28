//! Bounded stdio transport for one official Antigravity ACP process.

// Rust guideline compliant 2026-08-12

use crate::control::Control;
use anyhow::{Context, Result, bail, ensure};
use nix::{
    sys::signal::{Signal, killpg},
    unistd::Pid,
};
use serde_json::Value;
use std::{
    io::{BufRead, BufReader, Read, Write},
    os::unix::process::CommandExt,
    path::Path,
    process::{Child, Stdio},
    sync::mpsc::{self, Receiver, SyncSender},
    thread,
    time::{Duration, Instant},
};
use wait_timeout::ChildExt;

const FRAME: u64 = 16 * 1024 * 1024;
const CLOSED: &str =
    "Antigravity disconnected or sent an invalid ACP message. Reconnect with /model.";

pub(super) struct Wire {
    child: Child,
    tx: Option<SyncSender<Vec<u8>>>,
    rx: Receiver<Value>,
}

impl Wire {
    pub(super) fn open(cwd: &Path) -> Result<Self> {
        let mut child = super::command()?
            .current_dir(cwd)
            .process_group(0)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .context(super::INSTALL)?;
        let mut input = child.stdin.take().expect("piped ACP input");
        let mut reader = BufReader::new(child.stdout.take().expect("piped ACP output"));
        let (tx, requests) = mpsc::sync_channel::<Vec<u8>>(8);
        let (events, rx) = mpsc::sync_channel(8);
        let wire = Self {
            child,
            tx: Some(tx),
            rx,
        };
        // Never block the UI thread on a stalled pipe, including cancellation.
        thread::Builder::new().spawn(move || {
            for bytes in requests {
                if input.write_all(&bytes).and_then(|_| input.flush()).is_err() {
                    break;
                }
            }
        })?;
        thread::Builder::new().spawn(move || {
            loop {
                let mut bytes = Vec::new();
                if reader
                    .by_ref()
                    .take(FRAME + 1)
                    .read_until(b'\n', &mut bytes)
                    .is_err()
                    || bytes.last() != Some(&b'\n')
                    || bytes.len() as u64 > FRAME
                {
                    break;
                }
                let Ok(message) = serde_json::from_slice::<Value>(&bytes) else {
                    break;
                };
                if message["jsonrpc"] != "2.0" || events.send(message).is_err() {
                    break;
                }
            }
        })?;
        Ok(wire)
    }

    pub(super) fn send(&self, message: Value) -> Result<()> {
        let mut bytes = serde_json::to_vec(&message)?;
        bytes.push(b'\n');
        ensure!(
            bytes.len() as u64 <= FRAME,
            "Antigravity input is too large"
        );
        ensure!(
            self.tx.as_ref().context(CLOSED)?.try_send(bytes).is_ok(),
            "{CLOSED}"
        );
        Ok(())
    }

    pub(super) fn pending(&self) -> Result<Option<Value>> {
        match self.rx.try_recv() {
            Ok(message) => Ok(Some(message)),
            Err(mpsc::TryRecvError::Empty) => Ok(None),
            Err(mpsc::TryRecvError::Disconnected) => bail!(CLOSED),
        }
    }

    pub(super) fn next(&self, control: Option<&Control>, deadline: Instant) -> Result<Value> {
        loop {
            if let Some(c) = control {
                c.check()?;
            }
            ensure!(Instant::now() < deadline, "Antigravity timed out");
            match self.rx.recv_timeout(Duration::from_millis(50)) {
                Ok(message) => return Ok(message),
                Err(mpsc::RecvTimeoutError::Timeout) => (),
                Err(_) => bail!(CLOSED),
            }
        }
    }
}

impl Drop for Wire {
    fn drop(&mut self) {
        self.tx.take();
        if !matches!(
            self.child.wait_timeout(Duration::from_millis(300)),
            Ok(Some(_))
        ) {
            let _ = killpg(Pid::from_raw(self.child.id() as i32), Signal::SIGKILL);
            let _ = self.child.kill();
            let _ = self.child.wait();
        }
    }
}
