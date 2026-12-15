//! Reuse an initialized MCP stdio process across CLI invocations via a private Unix socket.

// Rust guideline compliant 2026-08-12

mod framing;

use self::framing::exchange;
use super::{Rpc, TIMEOUT, expand};
use crate::{
    auth::{Store, field},
    config,
};
use anyhow::{Context, Result, bail, ensure};
use reqwest::blocking::Client;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    env, fs,
    io::{BufRead, BufReader, ErrorKind, Write},
    os::unix::{
        fs::{DirBuilderExt, FileTypeExt, MetadataExt, PermissionsExt},
        net::{UnixListener, UnixStream},
        process::CommandExt,
    },
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::{Duration, Instant},
};

pub(super) enum Proxy {
    Editor { path: PathBuf, name: String },
    Server(PathBuf),
}

fn read_line(socket: &mut impl BufRead) -> Result<Value> {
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
        let seconds = timeout.as_secs_f64();
        let response = match self {
            Self::Editor { path, name } => {
                // The editor broker resolves pagination and keeps the server process alive.
                let req = match method {
                    "tools/list" => json!({"name":name, "method":"tools", "timeout":seconds}),
                    "tools/call" => json!({"name":name,"method":"call","tool":params["name"],
                        "arguments":params["arguments"],"timeout":seconds}),
                    _ => bail!("Unsupported editor MCP operation"),
                };
                let stream =
                    UnixStream::connect(path).context("Please reconnect the ACP client")?;
                let mut response = exchange(stream, &req, timeout + Duration::from_secs(2))?;
                ensure!(
                    response.get("error").is_none(),
                    "Session MCP request failed. Reconnect the ACP client."
                );
                if method == "tools/list" {
                    ensure!(response["result"].is_array(), "Missing editor tool list");
                    return Ok(json!({"tools":response["result"].take()}));
                }
                response
            }
            Self::Server(path) => {
                // The persistent protocol uses one connection per operation,
                // and the server collects all pages before returning "tools".
                let req = match method {
                    "tools/list" => json!({"op":"tools","timeout":seconds}),
                    "tools/call" => json!({"op":"call","tool":params["name"],
                        "arguments":params["arguments"],"timeout":seconds}),
                    _ => bail!("Unsupported persistent MCP operation"),
                };
                let stream = UnixStream::connect(path)?;
                let response = exchange(stream, &req, timeout)?;
                if method == "tools/list" && response["tools"].is_array() {
                    return Ok(response);
                }
                response
            }
        };
        if let Some(message) = response["error"].as_str() {
            bail!("{}", crate::terminal::clean(message));
        }
        response
            .get("result")
            .cloned()
            .context("Missing persistent MCP result")
    }
}

fn signature(spec: &Value) -> Result<String> {
    // The shared socket name hashes Python's sorted, ASCII-escaped JSON.
    let vars = spec["env"]
        .as_object()
        .into_iter()
        .flatten()
        .map(|(k, v)| (k, expand(v.as_str().unwrap_or_default())))
        .collect::<std::collections::BTreeMap<_, _>>();
    let mut fields = json!({"args":spec["args"].as_array().cloned().unwrap_or_default(),
        "command":spec["command"],"cwd":spec["cwd"],"env":vars});
    fields.sort_all_objects();
    let bytes = crate::trace::wire::bytes(&fields)?;
    Ok(crate::session::hex(&Sha256::digest(bytes))[..12].to_string())
}

fn endpoint(store: &Store, name: &str, sig: &str) -> Result<PathBuf> {
    let short: String = name
        .chars()
        .take(20)
        .map(|c| {
            if c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '-') {
                c
            } else {
                '_'
            }
        })
        .collect();
    let file = format!("{short}-{sig}.sock");
    let mut dir = store.0.join("mcp");
    // Leave room for sockaddr_un's terminator, including on macOS. Long
    // homes stay isolated even when they have identical server definitions.
    if dir.join(&file).as_os_str().len() > 96 {
        let digest = crate::session::hex(&Sha256::digest(store.0.as_os_str().as_encoded_bytes()));
        dir = PathBuf::from(format!("/tmp/coder-mcp-{}", &digest[..24]));
    }
    match fs::DirBuilder::new().mode(0o700).create(&dir) {
        Ok(()) => {}
        Err(e) if e.kind() == ErrorKind::AlreadyExists => {}
        Err(e) => return Err(e.into()),
    }
    let meta = fs::symlink_metadata(&dir)?;
    ensure!(
        meta.is_dir()
            && meta.uid() == nix::unistd::Uid::effective().as_raw()
            && meta.mode() & 0o077 == 0,
        "MCP socket directory must be private: {}",
        dir.display()
    );
    // Keep the shared socket spelling for lossless names. Distinct server
    // registrations can otherwise share mutable state when names are cut at
    // 20 characters, sanitized, or folded by a case-insensitive filesystem.
    let case_alias = name.bytes().any(|b| b.is_ascii_uppercase())
        && dir.file_name().is_some_and(|leaf| {
            dir.with_file_name(leaf.to_ascii_uppercase())
                .symlink_metadata()
                .is_ok_and(|other| (other.dev(), other.ino()) == (meta.dev(), meta.ino()))
        });
    if short != name || case_alias {
        let digest = Sha256::new()
            .chain_update(sig)
            .chain_update(name)
            .finalize();
        let key = crate::session::hex(&digest);
        return Ok(dir.join(format!("{short}-{}.sock", &key[..12])));
    }
    Ok(dir.join(file))
}

fn identity(path: &Path) -> Result<Option<(u64, u64)>> {
    match fs::symlink_metadata(path) {
        Ok(meta) => {
            ensure!(
                meta.file_type().is_socket()
                    && meta.uid() == nix::unistd::Uid::effective().as_raw(),
                "Refusing to replace a non-MCP socket path"
            );
            Ok(Some((meta.dev(), meta.ino())))
        }
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e.into()),
    }
}

struct Bound {
    listener: UnixListener,
    path: PathBuf,
    original: (u64, u64),
}

impl Bound {
    fn bind(path: PathBuf) -> Result<Self> {
        let listener = UnixListener::bind(&path)?;
        let original = identity(&path)?.context("Missing MCP socket")?;
        let bound = Self {
            listener,
            path,
            original,
        };
        fs::set_permissions(&bound.path, fs::Permissions::from_mode(0o600))?;
        bound.listener.set_nonblocking(true)?;
        Ok(bound)
    }

    fn release(&self) {
        if matches!(identity(&self.path),Ok(Some(id)) if id == self.original) {
            let _ = fs::remove_file(&self.path);
        }
    }
}

impl Drop for Bound {
    fn drop(&mut self) {
        self.release();
        if let Some(dir) = self.path.parent()
            && dir.parent() == Some(Path::new("/tmp"))
            && dir
                .file_name()
                .is_some_and(|s| s.as_encoded_bytes().starts_with(b"coder-mcp-"))
        {
            // Only remove an empty private fallback directory.
            let _ = fs::remove_dir(dir);
        }
    }
}

pub(super) fn connect(name: &str, spec: &Value, timeout: Duration) -> Result<Proxy> {
    let store = Store::new()?;
    let sig = signature(spec)?;
    let path = endpoint(&store, name, &sig)?;
    let lock = path
        .file_stem()
        .and_then(|s| s.to_str())
        .context("Invalid MCP socket name")?;
    let _guard = store.lock(&format!("mcp-{lock}.lock"))?;
    let ping = json!({"op":"ping", "timeout":timeout.as_secs_f64()});
    if let Some(original) = identity(&path)? {
        match UnixStream::connect(&path) {
            Ok(stream) => match exchange(stream, &ping, timeout) {
                Ok(reply) if reply["ok"] == true => return Ok(Proxy::Server(path)),
                Ok(reply) => ensure!(
                    reply["error"] == "the server stopped",
                    "Invalid persistent MCP health reply"
                ),
                // An idle worker can retire between connect and ping. Restart
                // only if its socket is gone. Never replay a dispatched call.
                Err(_) if identity(&path)?.is_none() => {}
                Err(error) => return Err(error),
            },
            Err(e) if matches!(e.kind(), ErrorKind::ConnectionRefused | ErrorKind::NotFound) => {}
            Err(e) => return Err(e.into()),
        }
        if identity(&path)? == Some(original) {
            fs::remove_file(&path)?;
        }
    }
    let mut daemon = Command::new(env::current_exe()?)
        .args(["mcp", "_daemon", name, &sig])
        .env("CODER_HOME", &store.0)
        .process_group(0)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()?;
    let start = Instant::now();
    loop {
        if identity(&path)?.is_some()
            && let Ok(stream) = UnixStream::connect(&path)
        {
            let reply = exchange(stream, &ping, timeout)?;
            if let Some(message) = reply["error"].as_str() {
                bail!("{}", crate::terminal::clean(message));
            }
            ensure!(reply["ok"] == true, "Persistent MCP server failed to start");
            return Ok(Proxy::Server(path));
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

fn live(rpc: &mut Rpc<'_>) -> Result<bool> {
    match rpc.process.as_mut() {
        Some(process) => process.alive(),
        None => Ok(false),
    }
}

fn request_timeout(req: &Value) -> Duration {
    req["timeout"]
        .as_f64()
        .and_then(|t| super::parse_timeout(&t.to_string()).ok())
        .unwrap_or(TIMEOUT)
}

fn dispatch(req: &mut Value, rpc: &mut Rpc<'_>) -> Result<Value> {
    rpc.timeout = request_timeout(req);
    match req["op"].as_str() {
        Some("ping") => {
            ensure!(live(rpc)?, "the server stopped");
            Ok(json!({"ok":true}))
        }
        Some("stop") => Ok(json!({"ok":true})),
        Some("tools") => Ok(json!({"tools":rpc.tools()?})),
        Some("call") => {
            let args = json!({"name":req["tool"],"arguments":req["arguments"].take()});
            Ok(json!({"result":rpc.request("tools/call",args)?}))
        }
        _ => bail!("Unknown persistent MCP operation"),
    }
}

pub(super) fn serve(
    store: &Store,
    client: &Client,
    cfg: &Value,
    name: &str,
    expected: Option<&str>,
) -> Result<()> {
    let spec = &cfg["mcp_servers"][name];
    let sig = signature(spec)?;
    ensure!(
        spec["persistent"] == true
            && field(spec, "command").is_some()
            && field(spec, "url").is_none()
            && expected.is_none_or(|s| s == sig),
        "Invalid persistent server"
    );
    let mut local = cfg.clone();
    local["mcp_servers"][name]["persistent"] = json!(false);
    let socket = Bound::bind(endpoint(store, name, &sig)?)?;
    let mut rpc = None;
    let mut last = Instant::now();
    let mut checked = last;
    // Retire idle workers after five minutes, and changed registrations promptly.
    while last.elapsed() < Duration::from_secs(300)
        && rpc.as_mut().map(live).transpose()? != Some(false)
    {
        if checked.elapsed() > Duration::from_millis(400) {
            if config::settings(store)?["mcp_servers"][name] != *spec {
                break;
            }
            checked = Instant::now();
        }
        match socket.listener.accept() {
            Ok((mut stream, _)) => {
                // Accepted sockets can inherit the listener's nonblocking mode
                // on macOS. Wait for the request line within the socket timeout.
                stream.set_nonblocking(false)?;
                stream.set_read_timeout(Some(Duration::from_secs(5)))?;
                stream.set_write_timeout(Some(Duration::from_secs(5)))?;
                let Ok(mut req) = read_line(&mut BufReader::new(&stream)) else {
                    continue;
                };
                // Initialize on the first ping so its timeout also governs
                // the handshake. A failed handshake retires the socket before
                // reporting the error, allowing an immediate fresh attempt.
                let result = match &mut rpc {
                    Some(worker) => dispatch(&mut req, worker),
                    None if req["op"] == "stop" => Ok(json!({"ok":true})),
                    None => Rpc::open(&local, client, name, request_timeout(&req))
                        .and_then(|worker| dispatch(&mut req, rpc.insert(worker))),
                }
                .unwrap_or_else(|e| json!({"error":e.to_string()}));
                let done = req["op"] == "stop" || rpc.as_mut().map(live).transpose()? != Some(true);
                if done {
                    socket.release();
                }
                let _ = writeln!(stream, "{result}");
                if done {
                    break;
                }
                last = Instant::now();
            }
            Err(e) if e.kind() == ErrorKind::WouldBlock => {
                std::thread::sleep(Duration::from_millis(40))
            }
            Err(e) => return Err(e.into()),
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn queued_reply_survives_peer_close_before_read() {
        use std::io::{self, Read};

        // Finish the peer's entire operation before the final write returns.
        // This forces the race without a sleep or a scheduler assumption.
        struct FastPeer<'a> {
            client: UnixStream,
            peer: Option<UnixStream>,
            reply: &'a [u8],
        }
        impl Write for FastPeer<'_> {
            fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
                self.client.write_all(buf)?;
                if buf.contains(&b'\n') {
                    let mut peer = self.peer.take().unwrap();
                    let mut line = String::new();
                    BufReader::new(&peer).read_line(&mut line)?;
                    assert_eq!(line, "{\"op\":\"ping\"}\n");
                    peer.write_all(self.reply)?;
                }
                Ok(buf.len())
            }
            fn flush(&mut self) -> io::Result<()> {
                self.client.flush()
            }
        }
        impl Read for FastPeer<'_> {
            fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
                assert!(self.peer.is_none());
                self.client.read(buf)
            }
        }

        let mut rows = vec![];
        for (i, reply) in [
            b"{\"ok\":true}\n".as_slice(),
            b"{\"error\":\"stopped\"}\n",
            b"",
            b"{\"ok\":",
        ]
        .into_iter()
        .enumerate()
        {
            let (client, peer) = UnixStream::pair().unwrap();
            let stream = FastPeer {
                client,
                peer: Some(peer),
                reply,
            };
            let result = framing::transfer(stream, &json!({"op":"ping"}));
            assert_eq!(result.is_ok(), i < 2, "{result:?}");
            let value = result.unwrap_or_default();
            rows.push([
                i,
                usize::from(value["ok"] == true),
                usize::from(value["error"] == "stopped"),
            ]);
        }
        crate::receipts::observe("earlyReply.json", &rows);
    }

    #[test]
    fn long_unicode_homes_have_distinct_short_endpoints_and_keep_replacement_files() {
        let root = tempfile::tempdir().unwrap();
        let mut sockets = Vec::new();
        for prefix in ["a", "b"] {
            let home = Store(root.path().join(format!("{prefix}{}", "用".repeat(32))));
            let path = endpoint(&home, "server", "123456789abc").unwrap();
            assert!(path.as_os_str().len() <= 96);
            let bound = Bound::bind(path.clone()).unwrap();
            assert_eq!(fs::metadata(&path).unwrap().mode() & 0o777, 0o600);
            sockets.push(bound);
        }
        assert_ne!(sockets[0].path, sockets[1].path);
        let first = sockets.remove(0);
        let replacement = first.path.clone();
        fs::remove_file(&replacement).unwrap();
        fs::write(&replacement, b"new owner").unwrap();
        drop(first);
        assert_eq!(fs::read(&replacement).unwrap(), b"new owner");
        fs::remove_file(&replacement).unwrap();
        fs::remove_dir(replacement.parent().unwrap()).unwrap();
        let second = sockets.pop().unwrap();
        let path = second.path.clone();
        drop(second);
        assert!(!path.exists());
    }
}
