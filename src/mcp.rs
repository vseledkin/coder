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
mod persistent;
use std::{
    collections::{BTreeMap, HashSet},
    env,
    io::{BufRead, BufReader, Write},
    process::{Child, Command, Stdio},
    sync::mpsc,
    time::{Duration, Instant},
};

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
        key: String,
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

fn servers(settings: &Value) -> BTreeMap<&str, &Value> {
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
        ui_println!(
            "{name}  {}",
            if spec["url"].is_string() {
                "HTTP"
            } else if spec["persistent"] == true {
                "stdio (persistent)"
            } else {
                "stdio"
            }
        );
    }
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
    let mut settings = config::settings(store)?;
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

pub fn command(store: &Store, client: &Client, options: Options) -> Result<()> {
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
            return persistent::serve(store, client, &cfg, &server, &key);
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
            let args: Value = if arguments == "-" {
                serde_json::from_reader(std::io::stdin().lock())?
            } else {
                serde_json::from_str(&arguments)?
            };
            ensure!(args.is_object(), "Tool arguments must be a JSON object");
            let mut rpc = Rpc::open(&cfg, client, &server, timeout)?;
            let result = rpc.request("tools/call", json!({"name":tool,"arguments":args}))?;
            if json {
                ui_println!("{result}");
            } else {
                for part in result["content"].as_array().into_iter().flatten() {
                    if let Some(text) = field(part, "text") {
                        ui_println!("{text}");
                    } else {
                        ui_println!("{part}");
                    }
                }
                if let Some(obj) = result.get("structuredContent") {
                    ui_println!("{obj}");
                }
            }
            ensure!(result["isError"] != true, "MCP tool returned an error");
        }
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
    let mut found = Vec::new();
    let mut cursors = HashSet::new();
    let mut params = json!({});
    loop {
        let result = rpc.request("tools/list", params)?;
        found.extend(
            result["tools"]
                .as_array()
                .context("Invalid tools list")?
                .iter()
                .cloned(),
        );
        let Some(next) = field(&result, "nextCursor") else {
            break;
        };
        ensure!(
            cursors.len() < 49 && cursors.insert(next.to_owned()),
            "Invalid tools pagination"
        );
        params = json!({"cursor":next});
    }
    if let Some(tool) = tool {
        let value = found
            .iter()
            .find(|v| v["name"] == tool)
            .context("Unknown tool")?;
        ui_println!("{}", serde_json::to_string_pretty(value)?);
    } else if json {
        ui_println!("{}", json!(found));
    } else {
        for v in found {
            ui_println!(
                "{}  {}",
                field(&v, "name").unwrap_or_default(),
                field(&v, "description").unwrap_or_default()
            );
        }
    }
    Ok(())
}

struct Process {
    child: Child,
    rx: mpsc::Receiver<String>,
}
impl Drop for Process {
    fn drop(&mut self) {
        self.child.stdin.take();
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
            .context("Unknown MCP server")?;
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
        if let Some(address) = field(spec, "_editor") {
            rpc.proxy = Some(persistent::editor(address, name, timeout)?);
            return Ok(rpc);
        }
        if spec["persistent"] == true && spec["command"].is_string() {
            rpc.proxy = Some(persistent::connect(name, spec, timeout)?);
            return Ok(rpc);
        }
        if let Some(cmd) = field(spec, "command") {
            let mut command = Command::new(cmd);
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
                .stderr(Stdio::null())
                .spawn()?;
            let output = child.stdout.take().context("No server output")?;
            let (tx, rx) = mpsc::sync_channel(16);
            std::thread::spawn(move || {
                for line in BufReader::new(output).lines().map_while(Result::ok) {
                    if tx.send(line).is_err() {
                        break;
                    }
                }
            });
            rpc.process = Some(Process { child, rx });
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
        rpc.send(&json!({"jsonrpc":"2.0","method":"notifications/initialized"}))?;
        Ok(rpc)
    }

    fn send(&mut self, packet: &Value) -> Result<Option<reqwest::blocking::Response>> {
        if let Some(process) = &mut self.process {
            let stdin = process
                .child
                .stdin
                .as_mut()
                .context("Server closed input")?;
            writeln!(stdin, "{packet}")?;
            stdin.flush()?;
            return Ok(None);
        }
        let mut request = self
            .client
            .post(field(self.spec, "url").context("Missing MCP URL")?)
            .timeout(self.timeout)
            .header("Accept", "application/json, text/event-stream")
            .json(packet);
        for (k, v) in self.spec["headers"].as_object().into_iter().flatten() {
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
            "MCP returned HTTP {}",
            response.status()
        );
        if let Some(id) = response.headers().get("mcp-session-id") {
            self.session = Some(id.to_str()?.to_owned());
        }
        Ok(Some(response))
    }

    fn take(&mut self, message: Value) -> Result<Option<Value>> {
        if message.is_array() {
            for m in message.as_array().context("Invalid batch")? {
                if let Some(v) = self.take(m.clone())? {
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
                self.send(&answer)?;
            }
        } else if message["id"] == self.id {
            if let Some(error) = message.get("error") {
                bail!(
                    "MCP failed: {}",
                    field(error, "message").unwrap_or("unknown error")
                );
            }
            return Ok(Some(message["result"].clone()));
        }
        Ok(None)
    }

    fn request(&mut self, method: &str, params: Value) -> Result<Value> {
        if let Some(proxy) = &mut self.proxy {
            return proxy.request(method, params, self.timeout);
        }
        self.id += 1;
        let req = json!({"jsonrpc":"2.0","id":self.id,"method":method,"params":params});
        if let Some(response) = self.send(&req)? {
            if response
                .headers()
                .get("content-type")
                .and_then(|v| v.to_str().ok())
                .is_some_and(|s| s.starts_with("text/event-stream"))
            {
                let mut data = String::new();
                for line in BufReader::new(response)
                    .lines()
                    .chain(std::iter::once(Ok(String::new())))
                {
                    let line = line?;
                    if let Some(part) = line.strip_prefix("data:") {
                        data.push_str(part);
                        data.push('\n');
                    }
                    if line.is_empty() && !data.is_empty() {
                        if let Some(value) = self.take(serde_json::from_str(&data)?)? {
                            return Ok(value);
                        }
                        data.clear();
                    }
                }
            } else if let Some(value) = self.take(response.json()?)? {
                return Ok(value);
            }
            bail!("No matching MCP response");
        }
        let deadline = Instant::now() + self.timeout;
        loop {
            let line = self
                .process
                .as_ref()
                .context("No MCP process")?
                .rx
                .recv_timeout(deadline.saturating_duration_since(Instant::now()))
                .context("MCP server stopped or timed out")?;
            if let Some(value) = self.take(serde_json::from_str(&line)?)? {
                return Ok(value);
            }
        }
    }
}
