//! User-configured MCP tools exposed through the Coder CLI and Bash.

// Rust guideline compliant 2026-08-12

use crate::{
    auth::{Store, field},
    config,
};
use anyhow::{Context, Result, bail, ensure};
use clap::{Args, Subcommand};
use reqwest::blocking::Client;
use serde_json::{Value, json};
pub(crate) mod editor;
mod input;
mod outcome;
mod pagination;
mod persistent;
use std::{
    collections::BTreeMap,
    env,
    io::{BufRead, BufReader, Write},
    process::{Child, Command, ExitCode, Stdio},
    sync::mpsc,
    time::{Duration, Instant},
};
use wait_timeout::ChildExt;

const PROTOCOL: &str = "2025-06-18";
const TIMEOUT: Duration = Duration::from_secs(120);

#[derive(Args)]
pub struct Options {
    #[command(subcommand)]
    action: Option<Action>,
}
#[derive(Subcommand)]
enum Action {
    #[command(name = "_editor", hide = true)]
    Editor,
    List,
    Add {
        server: String,
        #[arg(long)]
        url: Option<String>,
        #[arg(long)]
        header: Vec<String>,
        #[arg(long)]
        env: Vec<String>,
        /// Reuse a stdio server until it has been idle for five minutes
        #[arg(long)]
        persistent: bool,
        #[arg(last = true)]
        command: Vec<String>,
    },
    Remove {
        server: String,
    },
    #[command(name = "_daemon", hide = true)]
    Daemon {
        server: String,
        key: Option<String>,
    },
    Tools {
        server: String,
        tool: Option<String>,
        #[arg(long,default_value="120",value_parser=parse_timeout)]
        timeout: Duration,
        #[arg(long)]
        json: bool,
    },
    Call {
        server: String,
        tool: String,
        #[arg(default_value = "{}")]
        arguments: String,
        #[arg(long,default_value="120",value_parser=parse_timeout)]
        timeout: Duration,
        #[arg(long)]
        json: bool,
    },
}

fn parse_timeout(raw: &str) -> Result<Duration, String> {
    raw.parse::<f64>()
        .ok()
        .filter(|n| (0.001..=86400.0).contains(n))
        .map(Duration::from_secs_f64)
        .ok_or_else(|| "Expected 0.001 through 86400 seconds".into())
}

fn pairs(items: Vec<String>) -> Result<BTreeMap<String, String>> {
    items
        .into_iter()
        .map(|item| {
            let (name, value) = item.split_once('=').context("Expected NAME=VALUE")?;
            ensure!(!name.is_empty(), "Empty setting name");
            Ok((name.to_owned(), value.to_owned()))
        })
        .collect()
}

fn expand(text: &str) -> String {
    let vars = regex::Regex::new(r"\$\{([A-Za-z_][A-Za-z0-9_]*)\}")
        .expect("valid environment variable pattern");
    vars.replace_all(text, |caps: &regex::Captures<'_>| {
        env::var(&caps[1]).unwrap_or_default()
    })
    .into_owned()
}

pub(crate) fn servers(settings: &Value) -> BTreeMap<&str, &Value> {
    settings["mcp_servers"]
        .as_object()
        .into_iter()
        .flatten()
        .filter(|(_, v)| v["command"].is_string() || v["url"].is_string())
        .map(|(k, v)| (k.as_str(), v))
        .collect()
}

pub fn context(settings: &Value) -> Result<String> {
    let servers = servers(settings);
    if servers.is_empty() {
        return Ok(String::new());
    }
    let exe = env::current_exe()?
        .to_string_lossy()
        .replace('\'', "'\"'\"'");
    let names = servers
        .keys()
        .map(|name| format!("- {name}"))
        .collect::<Vec<_>>()
        .join("\n");
    Ok(format!(
        "<mcp_servers>\nAvailable servers:\n{names}\nUse '{exe}' mcp tools SERVER [TOOL] to inspect tools, and '{exe}' mcp call SERVER TOOL 'JSON' from Bash to run one.\n</mcp_servers>\n"
    ))
}

pub fn list(settings: &Value) {
    let names = servers(settings);
    if names.is_empty() {
        ui_println!("No MCP servers configured.");
    }
    for (name, spec) in names {
        ui_println!("{name}  {}", describe(spec));
    }
}

pub(crate) fn describe(spec: &Value) -> String {
    let label = if spec.get("_editor").is_some() {
        "ACP session server".into()
    } else if let Some(url) = field(spec, "url") {
        // Queries and user information can contain a credential.
        reqwest::Url::parse(url)
            .map(|mut u| {
                let _ = u.set_username("");
                let _ = u.set_password(None);
                u.set_query(None);
                u.set_fragment(None);
                u.to_string()
            })
            .unwrap_or_else(|_| "HTTP".into())
    } else {
        let mut label = field(spec, "command").unwrap_or_default().to_owned();
        for arg in spec["args"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(Value::as_str)
        {
            if !arg.starts_with(['/', '.']) || arg.contains(['=', '\n']) {
                label.push_str(" …");
                break;
            }
            label.push(' ');
            label.push_str(arg);
        }
        label
    };
    let tag = if spec["persistent"] == true {
        " (persistent)"
    } else {
        ""
    };
    format!("{}{tag}", crate::terminal::clean(&label))
}

fn update(store: &Store, name: String, spec: Option<Value>) -> Result<()> {
    ensure!(
        name.bytes()
            .next()
            .is_some_and(|b| b.is_ascii_alphanumeric())
            && name
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'-' | b'_' | b'.')),
        "Invalid server name"
    );
    let _guard = store.lock("config.lock")?;
    let mut settings = config::settings_for_update(store)?;
    if settings["mcp_servers"].is_null() {
        settings["mcp_servers"] = json!({});
    }
    let map = settings["mcp_servers"]
        .as_object_mut()
        .context("Invalid mcp_servers")?;
    if let Some(value) = spec {
        map.insert(name, value);
    } else {
        map.remove(&name).context("Unknown MCP server")?;
    }
    store.write("config.json", &serde_json::to_vec_pretty(&settings)?)
}

pub fn command(store: &Store, client: &Client, options: Options) -> Result<ExitCode> {
    let server = match &options.action {
        Some(Action::Tools { server, .. } | Action::Call { server, .. }) => Some(server.clone()),
        _ => None,
    };
    let add = matches!(options.action, Some(Action::Add { .. }));
    match execute(store, client, options) {
        Ok(()) => Ok(ExitCode::SUCCESS),
        Err(e) if add || e.is::<InvalidArguments>() => {
            ui_eprintln!("{e}");
            Ok(ExitCode::from(2))
        }
        Err(e) if let Some(server) = server => {
            ui_eprintln!("{server}: {e}");
            Ok(ExitCode::FAILURE)
        }
        Err(e) => Err(e),
    }
}

#[derive(Debug)]
struct InvalidArguments(String);
impl std::fmt::Display for InvalidArguments {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for InvalidArguments {}

// A matching JSON-RPC error completes a request on a healthy transport.
#[derive(Debug)]
struct ReplyError(String);

impl std::fmt::Display for ReplyError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for ReplyError {}

fn execute(store: &Store, client: &Client, options: Options) -> Result<()> {
    let mut cfg = config::settings(store)?;
    let action = options.action.unwrap_or(Action::List);
    if matches!(
        action,
        Action::List | Action::Tools { .. } | Action::Call { .. }
    ) {
        editor::bind(&mut cfg)?;
    }
    match action {
        Action::Editor => return editor::serve(client),
        Action::List => list(&cfg),
        Action::Daemon { server, key } => {
            return persistent::serve(store, client, &cfg, &server, key.as_deref());
        }
        Action::Add {
            server,
            url,
            env,
            header,
            command,
            persistent,
        } => {
            let spec = if let Some(url) = url {
                ensure!(
                    command.is_empty() && env.is_empty() && !persistent,
                    "Use --url and --header for HTTP servers"
                );
                ensure!(
                    matches!(reqwest::Url::parse(&url)?.scheme(), "http" | "https"),
                    "Expected HTTP(S) URL"
                );
                json!({"url":url,"headers":pairs(header)?})
            } else {
                ensure!(
                    !command.is_empty() && header.is_empty(),
                    "Use -- COMMAND [ARGS...] for stdio servers"
                );
                let mut spec = json!({"command":command[0],"args":command[1..],"env":pairs(env)?});
                if persistent {
                    spec["persistent"] = json!(true);
                }
                spec
            };
            update(store, server.clone(), Some(spec))?;
            ui_println!("Added {server}.");
        }
        Action::Remove { server } => {
            update(store, server.clone(), None)?;
            ui_println!("Removed {server}.");
        }
        Action::Tools {
            server,
            tool,
            json,
            timeout,
        } => tools(&cfg, client, &server, tool.as_deref(), json, timeout)?,
        Action::Call {
            server,
            tool,
            arguments,
            timeout,
            json,
        } => {
            let args = if arguments == "-" {
                std::io::read_to_string(std::io::stdin().lock())?
            } else {
                arguments
            };
            let args: Value = serde_json::from_str(if args.is_empty() { "{}" } else { &args })
                .map_err(|e| InvalidArguments(format!("Invalid JSON tool arguments ({e})")))?;
            if !args.is_object() {
                return Err(InvalidArguments("Tool arguments must be a JSON object".into()).into());
            }
            let mut rpc = Rpc::open(&cfg, client, &server, timeout)?;
            let result = rpc.request("tools/call", json!({"name":tool,"arguments":args}))?;
            let failed = outcome::failed(&result)?;
            if json {
                ui_println!("{result}");
            } else {
                show_result(&result)?;
            }
            ensure!(!failed, "MCP tool returned an error");
        }
    }
    Ok(())
}

fn save_media(
    folder: &mut Option<std::path::PathBuf>,
    kind: &str,
    mime: &str,
    part: &Value,
    number: usize,
) -> Result<std::path::PathBuf> {
    use base64::{Engine, engine::general_purpose::STANDARD};
    use std::{fs::Permissions, os::unix::fs::PermissionsExt};

    let bytes = STANDARD.decode(field(part, "data").context("missing media data")?)?;
    let ext = mime
        .split_once('/')
        .map_or(mime, |(_, s)| s)
        .split(['+', ';'])
        .next()
        .map(str::trim)
        .filter(|v| (1..=10).contains(&v.len()) && v.bytes().all(|c| c.is_ascii_alphanumeric()))
        .unwrap_or("bin")
        .to_ascii_lowercase();
    // Keep only completed files, so the caller can open them after the tool exits.
    let mut file = tempfile::Builder::new().tempfile_in(match folder {
        Some(path) => path,
        None => folder.insert(
            tempfile::Builder::new()
                .prefix("coder-mcp-")
                .permissions(Permissions::from_mode(0o700))
                .tempdir()?
                .keep(),
        ),
    })?;
    file.write_all(&bytes)?;
    let path = file.path().with_file_name(format!("{kind}-{number}.{ext}"));
    file.persist_noclobber(&path)?;
    Ok(path)
}

fn show_result(result: &Value) -> Result<()> {
    let mut folder = None;
    let mut count = 0;
    for part in result["content"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|p| p.is_object())
    {
        count += 1;
        match field(part, "type") {
            Some(kind @ ("image" | "audio")) => {
                let mime = field(part, "mimeType")
                    .filter(|s| s.len() <= 128 && !s.chars().any(char::is_control))
                    .unwrap_or("application/octet-stream");
                match save_media(&mut folder, kind, mime, part, count) {
                    Ok(path) => ui_println!("[{kind} ({mime}) saved to {}]", path.display()),
                    Err(e) => ui_println!("[{kind} ({mime}) could not be saved: {e}]"),
                }
            }
            Some("resource" | "resource_link") => {
                let res = part.get("resource").unwrap_or(part);
                if let Some(text) = res["text"].as_str() {
                    ui_println!("{text}");
                } else {
                    ui_println!("[resource {}]", field(res, "uri").unwrap_or("unknown"));
                }
            }
            _ => {
                if let Some(text) = part["text"].as_str() {
                    ui_println!("{text}");
                } else {
                    ui_println!("{part}");
                }
            }
        }
    }
    if count == 0 && !result["structuredContent"].is_null() {
        ui_println!(
            "{}",
            serde_json::to_string_pretty(&result["structuredContent"])?
        );
    }
    Ok(())
}

pub fn tools(
    cfg: &Value,
    client: &Client,
    name: &str,
    tool: Option<&str>,
    json: bool,
    timeout: Duration,
) -> Result<()> {
    let mut rpc = Rpc::open(cfg, client, name, timeout)?;
    let found = rpc.tools()?;
    if json {
        ui_println!("{}", json!(found));
    } else if let Some(tool) = tool {
        let value = found.iter().find(|v| v["name"] == tool).with_context(|| {
            let names = found
                .iter()
                .filter_map(|v| field(v, "name"))
                .collect::<Vec<_>>()
                .join(", ");
            format!("{name} has no tool '{tool}', it has: {names}.")
        })?;
        let schema = value
            .get("inputSchema")
            .cloned()
            .unwrap_or_else(|| json!({}));
        let mut buf = Vec::new();
        let formatter = serde_json::ser::PrettyFormatter::with_indent(b" ");
        serde::Serialize::serialize(
            &schema,
            &mut serde_json::Serializer::with_formatter(&mut buf, formatter),
        )?;
        ui_println!(
            "{tool}\n{}\n\nInput schema:\n{}",
            field(value, "description").unwrap_or_default().trim(),
            String::from_utf8(buf)?
        );
    } else {
        if found.is_empty() {
            ui_println!("{name} offers no tools.");
        }
        for v in found {
            let first = field(&v, "description")
                .and_then(|s| s.trim().lines().next())
                .unwrap_or_default();
            ui_println!(
                "{}  {}",
                field(&v, "name").unwrap_or_default(),
                first.chars().take(160).collect::<String>()
            );
        }
    }
    Ok(())
}

struct Process {
    child: Child,
    shutdown_grace: Duration,
    rx: mpsc::Receiver<Value>,
    output_closed: std::sync::Arc<std::sync::atomic::AtomicBool>,
    errors: mpsc::Receiver<String>,
}
impl Process {
    fn alive(&mut self) -> Result<bool> {
        Ok(!self
            .output_closed
            .load(std::sync::atomic::Ordering::Acquire)
            && self.child.try_wait()?.is_none())
    }
}

impl Drop for Process {
    fn drop(&mut self) {
        self.child.stdin.take();
        // EOF lets a responsive worker flush state. A stalled request or
        // a partial write must release the worker immediately.
        if !self.shutdown_grace.is_zero()
            && matches!(self.child.wait_timeout(self.shutdown_grace), Ok(Some(_)))
        {
            return;
        }
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

struct Rpc<'a> {
    client: &'a Client,
    spec: &'a Value,
    process: Option<Process>,
    version: Option<String>,
    session: Option<String>,
    id: u64,
    timeout: Duration,
    proxy: Option<persistent::Proxy>,
}

impl<'a> Rpc<'a> {
    fn open(cfg: &'a Value, client: &'a Client, name: &str, timeout: Duration) -> Result<Self> {
        let spec = servers(cfg)
            .get(name)
            .copied()
            .ok_or_else(|| InvalidArguments(format!("No MCP server is called '{name}'.")))?;
        let mut rpc = Self {
            client,
            spec,
            process: None,
            version: None,
            session: None,
            id: 0,
            timeout,
            proxy: None,
        };
        ensure!(
            spec["_removed"] != true,
            "This MCP server is no longer supplied by the ACP client."
        );
        if let Some(address) = field(spec, "_editor") {
            rpc.proxy = Some(persistent::Proxy::Editor {
                path: address.into(),
                name: name.to_owned(),
            });
            return Ok(rpc);
        }
        // Older registrations can retain stale stdio fields after switching
        // to HTTP. Use the URL shown by the server listing in that case.
        let command = field(spec, "command").filter(|_| field(spec, "url").is_none());
        if spec["persistent"] == true && command.is_some() {
            rpc.proxy = Some(persistent::connect(name, spec, timeout)?);
            return Ok(rpc);
        }
        if let Some(cmd) = command {
            let mut command = Command::new(cmd);
            if let Some(cwd) = field(spec, "cwd") {
                command.current_dir(cwd);
            }
            for arg in spec["args"].as_array().into_iter().flatten() {
                command.arg(arg.as_str().context("Invalid MCP argument")?);
            }
            for (k, v) in spec["env"].as_object().into_iter().flatten() {
                let value = v.as_str().context("Invalid MCP variable")?;
                command.env(
                    k,
                    if spec["_literal"] == true {
                        value.to_owned()
                    } else {
                        expand(value)
                    },
                );
            }
            let mut child = command
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .with_context(|| format!("could not start {cmd}"))?;
            let stderr = child.stderr.take().context("No server diagnostics")?;
            let (errors_tx, errors) = mpsc::channel();
            // Drain concurrently and retain a bounded tail, even if the server never prints a newline.
            std::thread::spawn(move || {
                use std::io::Read;
                let mut tail = Vec::new();
                let mut buf = [0; 2048];
                let mut stderr = stderr;
                while let Ok(n) = stderr.read(&mut buf) {
                    if n == 0 {
                        break;
                    }
                    tail.extend_from_slice(&buf[..n]);
                    tail.drain(..tail.len().saturating_sub(2048));
                }
                let _ = errors_tx.send(String::from_utf8_lossy(&tail).into_owned());
            });
            let output = child.stdout.take().context("No server output")?;
            let (tx, rx) = mpsc::sync_channel(16);
            let output_closed = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
            let closed = output_closed.clone();
            std::thread::spawn(move || {
                // Some servers print a banner or JSON diagnostics before JSON-RPC.
                // Only objects are messages. In particular, null is not EOF.
                for raw in BufReader::new(output).split(b'\n').map_while(Result::ok) {
                    if let Ok(message @ Value::Object(_)) = serde_json::from_slice(&raw)
                        && tx.send(message).is_err()
                    {
                        break;
                    }
                }
                closed.store(true, std::sync::atomic::Ordering::Release);
            });
            rpc.process = Some(Process {
                child,
                shutdown_grace: Duration::ZERO,
                rx,
                errors,
                output_closed,
            });
        }
        let hello = rpc.request(
            "initialize",
            json!({
                "protocolVersion":PROTOCOL,
                "capabilities":{},
                "clientInfo":{"name":"coder","version":env!("CARGO_PKG_VERSION")}
            }),
        )?;
        rpc.version = Some(field(&hello, "protocolVersion").unwrap_or(PROTOCOL).into());
        rpc.send(
            &json!({"jsonrpc":"2.0","method":"notifications/initialized"}),
            Instant::now() + timeout,
        )?;
        Ok(rpc)
    }

    fn send(
        &mut self,
        packet: &Value,
        deadline: Instant,
    ) -> Result<Option<reqwest::blocking::Response>> {
        if let Some(process) = &mut self.process {
            let stdin = process
                .child
                .stdin
                .as_mut()
                .context("Server closed input")?;
            if let Err(error) = input::send(stdin, packet, deadline) {
                // A partial frame would corrupt the next request on a reused worker.
                process.shutdown_grace = Duration::ZERO;
                self.process.take();
                if error.kind() == std::io::ErrorKind::TimedOut {
                    bail!(
                        "no answer from the server in {} seconds",
                        self.timeout.as_secs_f64()
                    );
                }
                bail!("the server stopped before replying");
            }
            return Ok(None);
        }
        let mut request = self
            .client
            .post(field(self.spec, "url").context("Missing MCP URL")?)
            .timeout(deadline.saturating_duration_since(Instant::now()))
            .header("Accept", "application/json, text/event-stream")
            .json(packet);
        for (k, v) in self.spec["headers"].as_object().into_iter().flatten() {
            if (self.session.is_some() && k.eq_ignore_ascii_case("mcp-session-id"))
                || (self.version.is_some() && k.eq_ignore_ascii_case("mcp-protocol-version"))
            {
                continue;
            }
            let value = v.as_str().context("Invalid header")?;
            request = request.header(
                k,
                if self.spec["_literal"] == true {
                    value.to_owned()
                } else {
                    expand(value)
                },
            );
        }
        if let Some(id) = &self.session {
            request = request.header("Mcp-Session-Id", id);
        }
        if let Some(version) = &self.version {
            request = request.header("MCP-Protocol-Version", version);
        }
        let response = request.send().map_err(|e| e.without_url())?;
        ensure!(
            response.status().is_success(),
            "the server answered HTTP {}",
            response.status()
        );
        if let Some(id) = response.headers().get("mcp-session-id")
            && !id.to_str()?.trim().is_empty()
        {
            self.session = Some(id.to_str()?.to_owned());
        }
        Ok(Some(response))
    }

    fn diagnostic(&self, message: &str) -> String {
        let mut reason = crate::terminal::clean(message);
        let mut redact = |value: &str| {
            if !value.is_empty() {
                reason = reason.replace(value, "[redacted]");
            }
        };
        if let Some(id) = &self.session {
            redact(id);
        }
        // Servers can echo literal or expanded credentials in JSON-RPC
        // errors as well as in their process diagnostics.
        for section in ["headers", "env"] {
            for (name, raw) in self.spec[section].as_object().into_iter().flatten() {
                if let Some(raw) = raw.as_str() {
                    let value = if self.spec["_literal"] == true {
                        raw.to_owned()
                    } else {
                        expand(raw)
                    };
                    redact(&value);
                    if name.eq_ignore_ascii_case("authorization")
                        && let Some((_, credential)) = value.split_once(' ')
                    {
                        redact(credential.trim());
                    }
                }
            }
        }
        for (key, value) in std::env::vars_os() {
            let key = key.to_string_lossy().to_ascii_uppercase();
            if ["KEY", "SECRET", "TOKEN", "PASSWORD"]
                .iter()
                .any(|s| key.contains(s))
                && let Some(value) = value.to_str()
            {
                redact(value);
            }
        }
        crate::transport::safe_message(&reason, None)
    }

    fn take(&mut self, message: Value, deadline: Instant) -> Result<Option<Value>> {
        if message.is_array() {
            for m in message.as_array().context("Invalid batch")? {
                if let Some(v) = self.take(m.clone(), deadline)? {
                    return Ok(Some(v));
                }
            }
        } else if let Some(method) = field(&message, "method") {
            if let Some(id) = message.get("id") {
                let mut answer = json!({"jsonrpc":"2.0","id":id});
                if method == "ping" {
                    answer["result"] = json!({});
                } else {
                    answer["error"] = json!({"code":-32601,"message":"Unsupported method"});
                }
                self.send(&answer, deadline)?;
            }
        } else if message["id"] == self.id
            && (message.get("result").is_some() || !message["error"].is_null())
        {
            if let Some(process) = &mut self.process {
                process.shutdown_grace = self.timeout.min(Duration::from_secs(3));
            }
            if let Some(error) = message.get("error").filter(|e| !e.is_null()) {
                let message = field(error, "message")
                    .or_else(|| error.as_str())
                    .unwrap_or("unknown error");
                return Err(ReplyError(self.diagnostic(message)).into());
            }
            return Ok(Some(message["result"].clone()));
        }
        Ok(None)
    }

    fn stream(
        &mut self,
        response: reqwest::blocking::Response,
        deadline: Instant,
    ) -> Result<Option<Value>> {
        use std::io::Read;
        let mut line = Vec::new();
        let mut data = Vec::new();
        let mut first = true;
        let mut cr = false;
        // Dispatch on CR, LF or CRLF without waiting for another byte after
        // a bare CR. A final unterminated event is also accepted at EOF.
        for byte in BufReader::new(response)
            .bytes()
            .chain([Ok(b'\n'), Ok(b'\n')])
        {
            let byte = byte?;
            let after_cr = std::mem::replace(&mut cr, byte == b'\r');
            if after_cr && byte == b'\n' {
                continue;
            }
            if !matches!(byte, b'\r' | b'\n') {
                line.push(byte);
                continue;
            }
            let field = if first {
                first = false;
                line.strip_prefix(b"\xef\xbb\xbf").unwrap_or(&line)
            } else {
                &line
            };
            if let Some(part) = field.strip_prefix(b"data:") {
                data.extend_from_slice(part.strip_prefix(b" ").unwrap_or(part));
                data.push(b'\n');
            } else if field.is_empty() && !data.is_empty() {
                if let Ok(message) = serde_json::from_slice(&data)
                    && let Some(value) = self.take(message, deadline)?
                {
                    return Ok(Some(value));
                }
                data.clear();
            }
            line.clear();
        }
        Ok(None)
    }

    fn request(&mut self, method: &str, params: Value) -> Result<Value> {
        if let Some(proxy) = &mut self.proxy {
            return proxy.request(method, params, self.timeout);
        }
        self.id += 1;
        let mut req = json!({"jsonrpc":"2.0","id":self.id,"method":method});
        if !params.is_null() {
            req["params"] = params;
        }
        let deadline = Instant::now() + self.timeout;
        if let Some(process) = &mut self.process {
            process.shutdown_grace = Duration::ZERO;
        }
        if let Some(response) = self.send(&req, deadline)? {
            let stream = response
                .headers()
                .get("content-type")
                .and_then(|v| v.to_str().ok())
                .is_some_and(|s| {
                    s.split(';')
                        .next()
                        .is_some_and(|kind| kind.trim().eq_ignore_ascii_case("text/event-stream"))
                });
            return if stream {
                self.stream(response, deadline)?
            } else {
                self.take(response.json().map_err(|e| e.without_url())?, deadline)?
            }
            .context("No matching MCP response");
        }
        loop {
            let process = self.process.as_ref().context("No MCP process")?;
            ensure!(
                Instant::now() < deadline,
                "no answer from the server in {} seconds",
                self.timeout.as_secs_f64()
            );
            let line = match process
                .rx
                .recv_timeout(deadline.saturating_duration_since(Instant::now()))
            {
                Ok(line) => line,
                Err(mpsc::RecvTimeoutError::Timeout) => bail!(
                    "no answer from the server in {} seconds",
                    self.timeout.as_secs_f64()
                ),
                Err(mpsc::RecvTimeoutError::Disconnected) => {
                    let mut process = self.process.take().context("Missing MCP process")?;
                    let reason = match process.errors.recv_timeout(Duration::from_millis(100)) {
                        Ok(stderr) => stderr,
                        Err(_) if process.child.try_wait()?.is_none() => {
                            bail!("the server closed its output before replying");
                        }
                        Err(_) => String::new(),
                    };
                    let reason = self.diagnostic(&reason);
                    if reason.is_empty() {
                        bail!("the server stopped before replying");
                    }
                    bail!("the server stopped before replying: {reason}");
                }
            };
            if let Some(value) = self.take(line, deadline)? {
                return Ok(value);
            }
        }
    }
}
