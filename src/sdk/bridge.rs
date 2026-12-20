//! Run a cancellable Copilot SDK subprocess for one Coder session.

// Rust guideline compliant 2026-08-12

use super::INSTALL;
use crate::{
    auth::{Store, field},
    control::Control,
    stream::Decoder,
    transport::Submission,
};
use anyhow::{Context, Result, bail, ensure};
use nix::{
    sys::signal::{Signal, killpg},
    unistd::Pid,
};
use serde_json::Value;
use std::{
    cell::RefCell,
    env, fs,
    io::{BufRead, BufReader, Write},
    os::unix::{fs::MetadataExt, process::CommandExt},
    process::{Child, Command, Stdio},
    sync::{
        Arc, Mutex,
        mpsc::{self, Receiver, RecvTimeoutError, Sender},
    },
    thread,
    time::{Duration, Instant},
};

const IDLE: Duration = Duration::from_secs(60);
const POLL: Duration = Duration::from_millis(50);

#[derive(Debug)]
pub(crate) struct Failure {
    pub status: u16,
    message: &'static str,
}

impl std::fmt::Display for Failure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.message)
    }
}
impl std::error::Error for Failure {}

impl Failure {
    fn new(status: u16) -> Self {
        // Adapter errors may contain secrets. Only publish fixed diagnostics.
        let message = match status {
            401 => "GitHub Copilot sign-in was not accepted. Run coder login copilot.",
            403 => {
                "GitHub Copilot denied this request. Check model access and organization policies."
            }
            408 => "Copilot timed out. Retry or check your connection.",
            429 => "GitHub Copilot rate limit reached.",
            500..=599 => "The Copilot service is temporarily unavailable.",
            _ => {
                "Copilot SDK request failed. Check the installation, model, subscription and organization policies."
            }
        };
        Self { status, message }
    }
}

/// The session owns the worker. A transport borrows it across tool calls and follow-ups.
#[derive(Clone, Default)]
pub(crate) struct Bridge(Arc<Mutex<Option<Adapter>>>);

impl Bridge {
    pub(crate) fn call(
        &self,
        store: &Store,
        body: &Value,
        control: Option<&Control>,
        summary: Option<&RefCell<Submission>>,
    ) -> Result<Value> {
        if let Some(c) = control {
            c.check()?;
        }
        let mut slot = self
            .0
            .lock()
            .map_err(|_| anyhow::anyhow!("Copilot adapter unavailable"))?;
        if let Some(adapter) = slot.as_mut()
            && (adapter.identity != identity(store) || adapter.child.try_wait()?.is_some())
        {
            *slot = None;
        }
        if slot.is_none() {
            *slot = Some(Adapter::start(store, Some(self.idle_timer(IDLE)))?);
        }
        let adapter = slot.as_ref().context(INSTALL)?;
        let result = adapter.request(body, control, summary, false);
        if result.is_err()
            || !adapter
                .idle
                .as_ref()
                .is_some_and(|timer| timer.send(()).is_ok())
        {
            *slot = None;
        }
        result
    }

    fn idle_timer(&self, timeout: Duration) -> Sender<()> {
        let (reset, timer) = mpsc::channel();
        let slot = Arc::downgrade(&self.0);
        thread::spawn(move || {
            loop {
                match timer.recv_timeout(timeout) {
                    Ok(()) => continue,
                    Err(RecvTimeoutError::Disconnected) => break,
                    Err(RecvTimeoutError::Timeout) => {}
                }
                let Some(slot) = slot.upgrade() else { break };
                let Ok(mut guard) = slot.lock() else { break };
                // A request holds the lock until it resets the timer or drops this
                // sender. A disconnected timer must never evict a newer worker.
                match timer.try_recv() {
                    Ok(()) => continue,
                    Err(mpsc::TryRecvError::Disconnected) => break,
                    Err(mpsc::TryRecvError::Empty) => {
                        *guard = None;
                        break;
                    }
                }
            }
        });
        reset
    }
}

pub(super) fn invoke(store: &Store, request: &Value, browser: bool) -> Result<Value> {
    Adapter::start(store, None)?.request(request, None, None, browser)
}

// An atomic replacement or an in-place change invalidates the SDK's saved sign-in.
type Identity = Option<(u64, i64, i64)>;
fn identity(store: &Store) -> Identity {
    fs::metadata(store.0.join("copilot-status.json"))
        .ok()
        .map(|m| (m.ino(), m.mtime(), m.mtime_nsec()))
}

struct Adapter {
    child: Child,
    identity: Identity,
    requests: Sender<Vec<u8>>,
    events: Receiver<Result<Value>>,
    idle: Option<Sender<()>>,
}

impl Drop for Adapter {
    fn drop(&mut self) {
        if matches!(self.child.try_wait(), Ok(None)) {
            if self.idle.is_some() {
                let _ = killpg(Pid::from_raw(self.child.id() as i32), Signal::SIGKILL);
            }
            let _ = self.child.kill();
        }
        let _ = self.child.wait();
    }
}

impl Adapter {
    fn start(store: &Store, idle: Option<Sender<()>>) -> Result<Self> {
        let mut command =
            Command::new(crate::app_env("COPILOT_PYTHON").unwrap_or_else(|| "python3".into()));
        for (key, _) in env::vars_os() {
            let name = key.to_string_lossy();
            if name.starts_with("COPILOT_PROVIDER")
                || matches!(&*name, "GITHUB_COPILOT_API_TOKEN" | "COPILOT_API_URL")
            {
                command.env_remove(key);
            }
        }
        // Interactive device sign-in stays in the foreground process group so
        // Ctrl-C also reaches the SDK when the login command is interrupted.
        if idle.is_some() {
            command.process_group(0);
        }
        let identity = identity(store);
        // Keep the Python adapter's SDK state in the same store as its status file.
        let bridge = r#"
import os
from pathlib import Path
from freehand import copilot_bridge
from freehand.runtime import auth

auth.home = lambda: Path(os.environ["CODER_HOME"])
copilot_bridge.main()
"#;
        let child = command
            .env("CODER_HOME", &store.0)
            .args(["-I", "-u", "-c", bridge])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .context(INSTALL)?;
        // Bound queued deltas when an editor consumes streamed output slowly.
        let (send, events) = mpsc::sync_channel(64);
        let (requests, writes) = mpsc::channel::<Vec<u8>>();
        let mut adapter = Self {
            child,
            identity,
            requests,
            events,
            idle,
        };
        let mut stdin = adapter.child.stdin.take().context(INSTALL)?;
        let stdout = adapter.child.stdout.take().context(INSTALL)?;
        // Keep cancellation live even when the transcript exceeds pipe capacity.
        let failed = send.clone();
        thread::spawn(move || {
            for data in writes {
                if stdin.write_all(&data).is_err() {
                    let _ = failed.send(Err(anyhow::anyhow!(
                        "Could not send the request to the Copilot adapter."
                    )));
                    break;
                }
            }
        });
        thread::spawn(move || {
            for line in BufReader::new(stdout).lines().map_while(Result::ok) {
                let event = serde_json::from_str(&line).context("Invalid Copilot adapter response");
                if send.send(event).is_err() {
                    return;
                }
            }
            let _ = send.send(Err(anyhow::anyhow!("Copilot adapter stopped. {INSTALL}")));
        });
        Ok(adapter)
    }

    fn request(
        &self,
        request: &Value,
        control: Option<&Control>,
        summary: Option<&RefCell<Submission>>,
        browser: bool,
    ) -> Result<Value> {
        let mut data = serde_json::to_vec(request)?;
        data.push(b'\n');
        self.requests
            .send(data)
            .map_err(|_| anyhow::anyhow!(INSTALL))?;
        if let Some(state) = summary {
            state.replace(Submission::Uncertain);
        }
        let call = request["operation"] == "call";
        let timeout = if request["operation"] == "login" {
            Duration::from_secs(600)
        } else {
            control.map_or(Duration::from_secs(300), |c| c.idle)
        };
        let mut decoder = Decoder::default();
        let mut deadline = Instant::now() + timeout;
        loop {
            if let Some(c) = control {
                c.check()?;
            }
            let remaining = deadline.saturating_duration_since(Instant::now());
            if remaining.is_zero() {
                return Err(Failure::new(408).into());
            }
            let mut event = match self.events.recv_timeout(remaining.min(POLL)) {
                Ok(event) => event?,
                Err(RecvTimeoutError::Timeout) => continue,
                Err(RecvTimeoutError::Disconnected) => bail!(INSTALL),
            };
            ensure!(event.is_object(), "Invalid Copilot adapter response");
            if event.get("error").is_some() {
                let status = event["status"]
                    .as_u64()
                    .and_then(|s| u16::try_from(s).ok())
                    .unwrap_or(0);
                if let Some(state) = summary {
                    // The Python bridge maps unclassified SDK exceptions to
                    // 400. Unlike an HTTP response, that is not a rejection.
                    let explicit = (status != 400).then_some(status);
                    state.borrow_mut().failure(explicit, &event);
                }
                if event.get("status").is_none() {
                    bail!(INSTALL);
                }
                if request["operation"] == "login"
                    && let Some(reason) = field(&event, "error")
                {
                    if reason.contains("device code expired") {
                        bail!("The GitHub device code expired. Run coder login copilot again.");
                    }
                    if reason.contains("sign-in was declined") {
                        bail!("GitHub sign-in was declined. Nothing was saved.");
                    }
                    if reason.contains("several GitHub accounts") {
                        bail!("Select a GitHub account using a supported environment token.");
                    }
                }
                return Err(Failure::new(status).into());
            }
            if event.get("result").is_some() {
                ensure!(
                    event["result"].is_object(),
                    "Invalid Copilot adapter result"
                );
                if call && summary.is_none() {
                    decoder.finish_summaries(control);
                }
                return Ok(event["result"].take());
            }
            if call {
                deadline = Instant::now() + timeout;
                if summary.is_none()
                    && let Some(
                        kind @ ("response.output_text.delta"
                        | "response.reasoning_summary_text.delta"
                        | "response.reasoning_summary_part.done"),
                    ) = field(&event, "event")
                {
                    decoder.push(kind, &event["data"], control)?;
                }
            } else if request["operation"] == "login"
                && let Some(login) = event.get("login")
            {
                let url = field(login, "url").context("Missing verification URL")?;
                ensure!(
                    url.trim_end_matches('/') == "https://github.com/login/device",
                    "Unexpected verification URL"
                );
                let code = field(login, "code").context("Missing device code")?;
                ensure!(!code.chars().any(char::is_control), "Invalid device code");
                println!("Open {url} and enter code {code}.");
                if browser {
                    let _ = webbrowser::open(url);
                }
            }
        }
    }
}
