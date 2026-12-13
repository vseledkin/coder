//! Reuse an initialized MCP stdio process across CLI invocations via a private Unix socket.

// Rust guideline compliant 2026-08-12

use super::{Rpc, TIMEOUT, expand};
use crate::{auth::Store, config};
use anyhow::{Context, Result, bail, ensure};
use reqwest::blocking::Client;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    env, fs,
    io::{BufRead, BufReader, ErrorKind, Write},
    os::unix::{
        fs::PermissionsExt,
        net::{UnixListener, UnixStream},
        process::CommandExt,
    },
    process::{Command, Stdio},
    time::{Duration, Instant},
};

pub(super) struct Proxy(BufReader<UnixStream>);

fn read_line(socket: &mut BufReader<UnixStream>) -> Result<Value> {
    let mut line = String::new();
    ensure!(
        socket.read_line(&mut line)? != 0,
        "Persistent MCP connection closed"
    );
    Ok(serde_json::from_str(&line)?)
}

impl Proxy {
    pub(super) fn request(
        &mut self,
        method: &str,
        params: Value,
        timeout: Duration,
    ) -> Result<Value> {
        let req = json!({"method":method,"params":params,"timeout":timeout.as_secs_f64()});
        writeln!(self.0.get_mut(), "{req}")?;
        let result = read_line(&mut self.0)?;
        if let Some(message) = result["error"].as_str() {
            bail!("{message}");
        }
        result
            .get("result")
            .cloned()
            .context("Missing persistent MCP result")
    }
}

fn key(name: &str, spec: &Value) -> String {
    let mut digest = Sha256::new()
        .chain_update(name)
        .chain_update(spec.to_string());
    for value in spec["env"]
        .as_object()
        .into_iter()
        .flat_map(|m| m.values())
        .filter_map(Value::as_str)
    {
        digest.update(expand(value));
        digest.update([0]);
    }
    use base64::{Engine, engine::general_purpose::URL_SAFE_NO_PAD};
    format!("mcp-{}", URL_SAFE_NO_PAD.encode(digest.finalize()))
}

pub(super) fn connect(name: &str, spec: &Value, timeout: Duration) -> Result<Proxy> {
    let store = Store::new()?;
    let key = key(name, spec);
    let _guard = store.lock(&format!("{key}.lock"))?;
    let address = store.0.join(format!("{key}.socket"));
    let open = || -> std::io::Result<Proxy> {
        let path = fs::read_to_string(&address)?;
        let socket = UnixStream::connect(path.trim_end())?;
        socket.set_read_timeout(Some(timeout))?;
        socket.set_write_timeout(Some(timeout))?;
        Ok(Proxy(BufReader::new(socket)))
    };
    if let Ok(conn) = open() {
        return Ok(conn);
    }
    let mut daemon = Command::new(env::current_exe()?)
        .args(["mcp", "_daemon", name, &key])
        .env("CODER_HOME", &store.0)
        .process_group(0)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()?;
    let start = Instant::now();
    loop {
        if let Ok(conn) = open() {
            return Ok(conn);
        }
        ensure!(
            daemon.try_wait()?.is_none(),
            "Persistent MCP process failed to start"
        );
        if start.elapsed() >= timeout {
            let _ = daemon.kill();
            let _ = daemon.wait();
            bail!("Persistent MCP startup timed out");
        }
        std::thread::sleep(Duration::from_millis(25));
    }
}

pub(super) fn editor(address: &str, name: &str, timeout: Duration) -> Result<Proxy> {
    let mut socket = UnixStream::connect(address).context("Please reconnect the ACP client")?;
    socket.set_read_timeout(Some(timeout))?;
    socket.set_write_timeout(Some(timeout))?;
    writeln!(socket, "{name}")?;
    Ok(Proxy(BufReader::new(socket)))
}

pub(super) fn handle(mut stream: UnixStream, rpc: &mut Rpc<'_>) -> Result<()> {
    stream.set_read_timeout(Some(Duration::from_secs(5)))?;
    stream.set_write_timeout(Some(Duration::from_secs(5)))?;
    let mut reader = BufReader::new(stream.try_clone()?);
    while let Ok(mut req) = read_line(&mut reader) {
        let method = req["method"].as_str().context("Missing method")?;
        ensure!(
            matches!(method, "tools/list" | "tools/call"),
            "Unsupported method"
        );
        rpc.timeout =
            super::parse_timeout(&req["timeout"].to_string()).map_err(anyhow::Error::msg)?;
        let method = method.to_owned();
        let result = match rpc.request(&method, req["params"].take()) {
            Ok(value) => json!({"result":value}),
            Err(_) if rpc.spec["_literal"] == true => json!({"error":"Editor MCP request failed"}),
            Err(error) => json!({"error":error.to_string()}),
        };
        writeln!(stream, "{result}")?;
    }
    Ok(())
}

pub(super) fn serve(
    store: &Store,
    client: &Client,
    cfg: &Value,
    name: &str,
    id: &str,
) -> Result<()> {
    let spec = &cfg["mcp_servers"][name];
    ensure!(
        spec["persistent"] == true && spec["command"].is_string() && key(name, spec) == id,
        "Invalid persistent server"
    );
    let mut local = cfg.clone();
    local["mcp_servers"][name]["persistent"] = json!(false);
    // A short, private directory fits macOS's Unix socket path limit even with a long home.
    let dir = tempfile::Builder::new()
        .prefix("coder-")
        .tempdir_in("/tmp")?;
    fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700))?;
    let path = dir.path().join("rpc");
    let listener = UnixListener::bind(&path)?;
    fs::set_permissions(&path, fs::Permissions::from_mode(0o600))?;
    listener.set_nonblocking(true)?;
    let address = format!("{id}.socket");
    store.write(&address, path.as_os_str().as_encoded_bytes())?;
    let result = (|| -> Result<()> {
        let mut rpc = Rpc::open(&local, client, name, TIMEOUT)?;
        let mut last = Instant::now();
        let mut checked = last;
        while last.elapsed() < Duration::from_secs(300) {
            if checked.elapsed() > Duration::from_millis(400) {
                if config::settings(store)?["mcp_servers"][name] != *spec
                    || rpc
                        .process
                        .as_mut()
                        .context("Missing MCP process")?
                        .child
                        .try_wait()?
                        .is_some()
                {
                    break;
                }
                checked = Instant::now();
            }
            match listener.accept() {
                Ok((socket, _)) => {
                    let _ = handle(socket, &mut rpc);
                    last = Instant::now();
                }
                Err(e) if e.kind() == ErrorKind::WouldBlock => {
                    std::thread::sleep(Duration::from_millis(40))
                }
                Err(e) => return Err(e.into()),
            }
        }
        Ok(())
    })();
    let _ = fs::remove_file(store.0.join(address));
    result
}
