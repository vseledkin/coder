//! Scope literal MCP credentials to an editor turn and private broker process.

// Rust guideline compliant 2026-08-12

mod binding;
pub(crate) use binding::{Binding, UNREADABLE, bind, reserve};

use super::{Rpc, TIMEOUT};
use crate::{auth::field, session::Session};
use anyhow::{Context, Result, ensure};
use nix::{
    sys::signal::{Signal, killpg},
    unistd::Pid,
};
use reqwest::{
    Url,
    blocking::Client,
    header::{HeaderName, HeaderValue},
};
use serde_json::{Value, json};
use std::{
    collections::HashMap,
    fs,
    io::{BufRead, BufReader, Read, Write},
    os::unix::{
        fs::PermissionsExt,
        net::{UnixListener, UnixStream},
        process::CommandExt,
    },
    process::{Child, Command, Stdio},
    sync::{
        Mutex,
        atomic::{AtomicUsize, Ordering},
    },
    time::{Duration, Instant},
};

fn valid_name(name: &str) -> bool {
    (1..=128).contains(&name.len())
        && name.as_bytes()[0].is_ascii_alphanumeric()
        && name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"_.-".contains(&b))
}

pub(crate) fn validate(raw: &Value, settings: &Value) -> Result<Value> {
    let list = raw.as_array().context("Expected mcpServers")?;
    ensure!(list.len() <= 64, "Too many servers");
    let mut servers = json!({});
    for item in list {
        let name = field(item, "name").context("Missing name")?;
        ensure!(
            valid_name(name)
                && servers.get(name).is_none()
                && settings["mcp_servers"].get(name).is_none(),
            "Invalid or duplicate name"
        );
        let http = match item.get("type").map(Value::as_str) {
            None | Some(Some("stdio")) => false,
            Some(Some("http")) => true,
            _ => anyhow::bail!("Unsupported MCP transport"),
        };
        let mut pairs = json!({});
        for pair in item[if http { "headers" } else { "env" }]
            .as_array()
            .context("Missing pairs")?
        {
            let key = field(pair, "name").context("Missing key")?;
            let value = pair["value"].as_str().context("Missing value")?;
            ensure!(
                !key.contains(['=', '\0']) && !value.contains('\0') && pairs.get(key).is_none(),
                "Invalid name or value"
            );
            if http {
                HeaderName::from_bytes(key.as_bytes())?;
                HeaderValue::from_str(value)?;
            }
            pairs[key] = json!(value);
        }
        servers[name] = if http {
            let url = Url::parse(field(item, "url").context("Missing URL")?)?;
            ensure!(
                matches!(url.scheme(), "http" | "https")
                    && url.host().is_some()
                    && url.fragment().is_none()
                    && url.username().is_empty()
                    && url.password().is_none()
                    && url.port() != Some(0),
                "Invalid URL"
            );
            json!({"url":url.as_str(),"headers":pairs,"_literal":true})
        } else {
            let cmd = field(item, "command").context("Missing command")?;
            ensure!(
                !cmd.contains('\0')
                    && item["args"].as_array().is_some_and(|args| args
                        .iter()
                        .all(|a| a.as_str().is_some_and(|v| !v.contains('\0')))),
                "Invalid command"
            );
            json!({"command":cmd,"args":item["args"],"env":pairs,"_literal":true})
        }
    }
    Ok(servers)
}

pub(crate) struct Broker {
    child: Child,
    _temp: tempfile::TempDir,
}
impl Drop for Broker {
    fn drop(&mut self) {
        let _ = killpg(Pid::from_raw(self.child.id() as i32), Signal::SIGKILL);
        let _ = self.child.wait();
    }
}
impl Broker {
    pub(crate) fn start(
        session: &Session,
        servers: &Value,
        cfg: &mut Value,
    ) -> Result<(Option<Self>, Binding)> {
        let names = servers.as_object().context("Invalid servers")?;
        if names.is_empty() || !session.record.agent {
            let marker = binding::publish(
                &session.dir,
                &session.record.info,
                cfg,
                Default::default(),
                String::new(),
            )?;
            return Ok((None, marker));
        }
        let temp = tempfile::Builder::new()
            .prefix("coder-acp-")
            .tempdir_in("/tmp")?;
        fs::set_permissions(temp.path(), fs::Permissions::from_mode(0o700))?;
        let socket = temp.path().join("rpc");
        let child = Command::new(std::env::current_exe()?)
            .args(["mcp", "_editor"])
            .current_dir(&session.record.cwd)
            .env(
                "CODER_HOME",
                session
                    .dir
                    .0
                    .parent()
                    .and_then(std::path::Path::parent)
                    .context("Missing home")?,
            )
            .stdin(Stdio::piped())
            .stderr(Stdio::null())
            .stdout(Stdio::null())
            .process_group(0)
            .spawn()?;
        let mut broker = Self { child, _temp: temp };
        let packet = json!({"socket":socket,"mcp_servers":servers});
        writeln!(
            broker.child.stdin.take().context("Missing pipe")?,
            "{packet}"
        )?;
        let started = Instant::now();
        while !socket.exists() {
            ensure!(
                started.elapsed() < Duration::from_secs(5) && broker.child.try_wait()?.is_none(),
                "Broker unavailable"
            );
            std::thread::sleep(Duration::from_millis(10));
        }
        let marker = binding::publish(
            &session.dir,
            &session.record.info,
            cfg,
            names.keys().cloned().collect(),
            socket.to_string_lossy().into_owned(),
        )?;
        Ok((Some(broker), marker))
    }
}
// One initialized worker per editor-supplied name. Never queue an operation
// behind a busy worker, since its caller may have already timed out by then.
type Workers<'a> = HashMap<&'a str, Mutex<Option<Rpc<'a>>>>;

fn request<'a>(
    socket: &UnixStream,
    cfg: &'a Value,
    client: &'a Client,
    workers: &Workers<'a>,
) -> Result<Value> {
    const MAX_BYTES: u64 = 16 * 1024 * 1024;
    let mut bytes = Vec::new();
    BufReader::new(socket)
        .take(MAX_BYTES + 1)
        .read_until(b'\n', &mut bytes)?;
    ensure!(
        bytes.len() as u64 <= MAX_BYTES,
        "Editor MCP request too large"
    );
    let mut req: Value = serde_json::from_slice(&bytes)?;
    let name = field(&req, "name").context("Missing server")?;
    let worker = workers.get(name).context("Unknown server")?;
    let mut active = worker
        .try_lock()
        .map_err(|_| anyhow::anyhow!("Server busy"))?;
    let timeout = super::parse_timeout(&req["timeout"].to_string())
        .map_err(anyhow::Error::msg)?
        .min(TIMEOUT);
    let method = field(&req, "method").context("Missing operation")?;
    ensure!(
        method == "tools"
            || (method == "call" && field(&req, "tool").is_some() && req["arguments"].is_object()),
        "Invalid operation"
    );
    let mut rpc = match active.take() {
        Some(rpc) => rpc,
        None => Rpc::open(cfg, client, name, timeout)?,
    };
    rpc.timeout = timeout;
    let result = if method == "tools" {
        rpc.tools().map(Value::Array)
    } else {
        let args = json!({"name":req["tool"],"arguments":req["arguments"].take()});
        rpc.request("tools/call", args)
    };
    // A tool error does not invalidate the negotiated HTTP session. Drop a
    // failed transport and reopen on the next request, never replay a call.
    if result.is_ok() || result.as_ref().is_err_and(|e| e.is::<super::ReplyError>()) {
        *active = Some(rpc);
    }
    result
}

pub(super) fn serve(client: &Client) -> Result<()> {
    const CAPACITY: usize = 32;
    let cfg: Value = serde_json::from_reader(std::io::stdin().lock())?;
    let listener = UnixListener::bind(field(&cfg, "socket").context("Missing socket")?)?;
    let workers: Workers<'_> = super::servers(&cfg)
        .into_keys()
        .map(|name| (name, Mutex::new(None)))
        .collect();
    let active = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for stream in listener.incoming() {
            let mut socket = stream?;
            socket.set_read_timeout(Some(Duration::from_secs(5)))?;
            socket.set_write_timeout(Some(Duration::from_secs(5)))?;
            if active.fetch_add(1, Ordering::Relaxed) >= CAPACITY {
                active.fetch_sub(1, Ordering::Relaxed);
                continue;
            }
            let (cfg, workers, active) = (&cfg, &workers, &active);
            scope.spawn(move || {
                let reply = match request(&socket, cfg, client, workers) {
                    Ok(value) => json!({"result":value}),
                    // A server error can contain private headers and environment values.
                    Err(_) => json!({"error":"Session MCP request failed."}),
                };
                let _ = writeln!(socket, "{reply}");
                active.fetch_sub(1, Ordering::Relaxed);
            });
        }
        Ok(())
    })
}
