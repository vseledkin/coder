//! Google owns authentication, tools, compaction and the entire agent conversation.
//! Coder is an ACP client, never an inference proxy or an OAuth credential reader.

// Rust guideline compliant 2026-08-12

mod wire;

use crate::{
    auth::{Store, field},
    control::Control,
    terminal::{self, dialog},
};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    env, fs,
    io::{self, IsTerminal},
    path::Path,
    process::Command,
    time::{Duration, Instant},
};
use wire::Wire;

pub(crate) const LABEL: &str = "Antigravity · Google login";
pub(crate) const LINK: &str = "antigravity.json";
const INSTALL: &str =
    "Install Google's official Antigravity CLI (agy) on PATH, then use /login antigravity.";
const LOGIN: &str = "Antigravity requires Google sign-in. Use /login antigravity.";
const STALE: &str = "Antigravity access changed. Refresh with /login antigravity and select again.";

pub(crate) fn command() -> Result<Command> {
    // Do not search a relative PATH entry in the chat workspace, or let an
    // API key, Cloud credential or Coder session environment select billing.
    let path = env::var_os("PATH").context(INSTALL)?;
    let executable = env::split_paths(&path)
        .filter(|dir| dir.is_absolute())
        .map(|dir| dir.join("agy"))
        .find(|file| file.is_file())
        .context(INSTALL)?;
    let mut cmd = Command::new(executable);
    cmd.arg("acp").env_clear();
    for name in [
        "HOME",
        "PATH",
        "USER",
        "LANG",
        "TERM",
        "TMPDIR",
        "DISPLAY",
        "WAYLAND_DISPLAY",
        "XDG_RUNTIME_DIR",
        "XDG_CONFIG_HOME",
        "XDG_DATA_HOME",
        "DBUS_SESSION_BUS_ADDRESS",
        "SSH_AUTH_SOCK",
    ] {
        if let Some(value) = env::var_os(name) {
            cmd.env(name, value);
        }
    }
    Ok(cmd)
}

pub(crate) fn linked(store: &Store) -> bool {
    store.0.join(LINK).is_file()
}

pub(crate) fn unlink(store: &Store) -> Result<()> {
    let _lock = store.lock("antigravity.lock")?;
    remove_listing(store)
}

fn remove_listing(store: &Store) -> Result<()> {
    match fs::remove_file(store.0.join(LINK)) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
        other => Ok(other?),
    }
}

fn valid(id: &str) -> bool {
    !id.is_empty() && id.len() <= 256 && id.trim() == id && !id.chars().any(char::is_control)
}

pub(crate) fn models(store: &Store) -> Vec<String> {
    store
        .read(LINK, Vec::<String>::new())
        .unwrap_or_default()
        .into_iter()
        .filter(|s| valid(s))
        .collect()
}

pub(crate) fn login(store: &Store) -> Result<()> {
    ensure!(
        io::stdin().is_terminal() && io::stdout().is_terminal(),
        "Google sign-in requires an interactive terminal"
    );
    let mut cmd = command()?;
    let _lock = store.lock("antigravity.lock")?;
    let temp = tempfile::tempdir()?;
    // Changing the Google account must invalidate even a same-ID menu row.
    remove_listing(store)?;
    ensure!(
        cmd.arg("--login")
            .current_dir(temp.path())
            .status()
            .context(INSTALL)?
            .success(),
        "Google sign-in did not complete"
    );
    // ACP lists account models at session/new. Probe only an empty temporary
    // workspace, never the user's project. Persist IDs only, not the response.
    let agent = Agent::new(temp.path(), None)?;
    ensure!(
        !agent.models.is_empty(),
        "Antigravity returned no models. Check your account and agy version."
    );
    store.write(LINK, &serde_json::to_vec(&agent.models)?)?;
    ui_println!("Google Antigravity connected. Choose a model in /model.");
    Ok(())
}

pub(crate) struct Agent {
    wire: Wire,
    id: String,
    seq: u64,
    models: Vec<String>,
    current: String,
    legacy: bool,
    commands: Vec<String>,
}

impl Agent {
    fn new(cwd: &Path, control: Option<&Control>) -> Result<Self> {
        let mut agent = Self {
            wire: Wire::open(cwd)?,
            id: String::new(),
            seq: 0,
            models: vec![],
            current: String::new(),
            legacy: false,
            commands: vec![],
        };
        let init = agent.call(
            "initialize",
            json!({
                "protocolVersion":1,
                "clientCapabilities":{},
                "clientInfo":{"name":"coder","version":env!("CARGO_PKG_VERSION")}
            }),
            control,
        )?;
        ensure!(
            init["protocolVersion"] == 1,
            "Unsupported Antigravity ACP protocol"
        );
        let session = agent.call("session/new", json!({"cwd":cwd,"mcpServers":[]}), control)?;
        agent.id = field(&session, "sessionId")
            .filter(|s| valid(s))
            .context("Missing Antigravity session")?
            .into();
        agent.options(&session);
        Ok(agent)
    }

    fn options(&mut self, result: &Value) {
        let model = result["configOptions"]
            .as_array()
            .into_iter()
            .flatten()
            .find(|o| o["id"] == "model");
        let (items, key, current) = if let Some(option) = model {
            self.legacy = false;
            (&option["options"], "value", &option["currentValue"])
        } else if let Some(legacy) = result.get("models").filter(|v| v.is_object()) {
            self.legacy = true;
            (
                &legacy["availableModels"],
                "modelId",
                &legacy["currentModelId"],
            )
        } else {
            return;
        };
        self.models.clear();
        for group in items.as_array().into_iter().flatten() {
            let options = group["options"]
                .as_array()
                .map_or(std::slice::from_ref(group), Vec::as_slice);
            for entry in options {
                if let Some(id) = field(entry, key).filter(|id| valid(id))
                    && !self.models.iter().any(|m| m == id)
                {
                    self.models.push(id.into());
                }
            }
        }
        self.current = current.as_str().unwrap_or_default().into();
    }

    pub(crate) fn open(cwd: &Path, model: &str, control: &Control) -> Result<Self> {
        let mut agent = Self::new(cwd, Some(control))?;
        agent.select(model, control)?;
        Ok(agent)
    }

    pub(crate) fn select(&mut self, model: &str, control: &Control) -> Result<()> {
        ensure!(self.models.iter().any(|m| m == model), STALE);
        if self.current == model {
            return Ok(());
        }
        if self.legacy {
            self.call(
                "session/set_model",
                json!({"sessionId":self.id,"modelId":model}),
                Some(control),
            )?;
            self.current = model.into();
        } else {
            let result = self.call(
                "session/set_config_option",
                json!({"sessionId":self.id,"configId":"model","value":model}),
                Some(control),
            )?;
            self.options(&result);
        }
        ensure!(
            self.current == model,
            "Antigravity did not confirm the selected model"
        );
        Ok(())
    }

    // Command and configuration advertisements may arrive between requests.
    // Do not treat a queued permission request as part of the next prompt.
    pub(crate) fn prepare(&mut self, model: &str) -> Result<()> {
        for _ in 0..128 {
            let Some(message) = self.wire.pending()? else {
                ensure!(
                    self.current == model && self.models.iter().any(|m| m == model),
                    STALE
                );
                return Ok(());
            };
            let event = field(&message, "method").context("Unexpected Antigravity response")?;
            self.event(event, &message, false)?;
        }
        bail!("Too many pending Antigravity updates. Try again.")
    }

    pub(crate) fn supports(&self, command: &str) -> bool {
        self.commands.iter().any(|s| s == command)
    }

    pub(crate) fn prompt(&mut self, text: &str, control: &Control) -> Result<()> {
        let result = self.call(
            "session/prompt",
            json!({"sessionId":self.id,"prompt":[{"type":"text","text":text}]}),
            Some(control),
        );
        terminal::end();
        if control.check().is_err() {
            let _ = self.wire.send(
                json!({"jsonrpc":"2.0","method":"session/cancel","params":{"sessionId":self.id}}),
            );
            bail!("Antigravity interrupted");
        }
        match field(&result?, "stopReason") {
            Some("end_turn") => Ok(()),
            Some("cancelled") => bail!("Antigravity cancelled the turn"),
            _ => bail!("Antigravity stopped before completing this turn"),
        }
    }

    fn call(&mut self, method: &str, params: Value, control: Option<&Control>) -> Result<Value> {
        self.seq += 1;
        self.wire
            .send(json!({"jsonrpc":"2.0","id":self.seq,"method":method,"params":params}))?;
        let turn = method == "session/prompt";
        let timeout = Duration::from_secs(if turn { 300 } else { 45 });
        let mut deadline = Instant::now() + timeout;
        loop {
            let msg = self.wire.next(control, deadline)?;
            if let Some(event) = field(&msg, "method") {
                if self.event(event, &msg, turn)? && turn {
                    deadline = Instant::now() + timeout;
                }
                continue;
            }
            ensure!(msg["id"] == self.seq, "Unexpected Antigravity response");
            if msg.get("error").is_some() {
                if msg["error"]["code"] == -32000 {
                    bail!(LOGIN);
                }
                bail!("Antigravity rejected {method}. Check agy and Google account access.");
            }
            return msg
                .get("result")
                .filter(|v| v.is_object())
                .cloned()
                .context("Missing Antigravity result");
        }
    }

    fn event(&mut self, event: &str, msg: &Value, turn: bool) -> Result<bool> {
        let p = &msg["params"];
        let owned = !self.id.is_empty() && p["sessionId"] == self.id;
        if let Some(id) = msg.get("id") {
            let reply = if event == "session/request_permission" {
                let outcome = permission(p, owned && turn);
                json!({"jsonrpc":"2.0","id":id,"result":{"outcome":outcome}})
            } else {
                json!({"jsonrpc":"2.0","id":id,"error":{"code":-32601,"message":"Unsupported client method"}})
            };
            self.wire.send(reply)?;
        } else if event == "session/update" && owned {
            self.update(&p["update"], turn);
        }
        Ok(owned)
    }

    fn update(&mut self, update: &Value, turn: bool) {
        match field(update, "sessionUpdate") {
            Some("agent_message_chunk") if turn && update["content"]["type"] == "text" => {
                if let Some(text) = field(&update["content"], "text") {
                    terminal::delta(text);
                }
            }
            Some("tool_call") if turn => {
                terminal::end();
                ui_println!(
                    "Antigravity tool · {}",
                    field(update, "title").unwrap_or("Running")
                );
            }
            Some("config_option_update") => self.options(update),
            Some("available_commands_update") => {
                self.commands = update["availableCommands"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter_map(|v| field(v, "name").map(str::to_owned))
                    .collect();
            }
            _ => (),
        }
    }
}

// Only a matching live turn can request approval. Never accept persistent
// grants or automatically choose the agent's first (possibly permissive) row.
fn permission(params: &Value, active: bool) -> Value {
    let cancelled = json!({"outcome":"cancelled"});
    let Some(options) = params["options"].as_array() else {
        return cancelled;
    };
    let option = |kind: &str| {
        options
            .iter()
            .find(|o| o["kind"] == kind)
            .and_then(|o| field(o, "optionId"))
            .filter(|id| valid(id) && options.iter().filter(|o| o["optionId"] == **id).count() == 1)
    };
    let Some(title) = field(&params["toolCall"], "title").filter(|t| valid(t)) else {
        return cancelled;
    };
    if !active {
        return cancelled;
    }
    let mut selected = option("reject_once");
    if let Some(allow) = option("allow_once") {
        let _questions = dialog::Questions;
        if dialog::select(
            "Antigravity requests permission",
            title,
            vec![
                ("no".into(), "Deny".into()),
                ("yes".into(), "Allow once".into()),
            ],
            false,
        )
        .as_deref()
            == Some("yes")
        {
            selected = Some(allow);
        }
    }
    selected.map_or(cancelled, |id| json!({"outcome":"selected","optionId":id}))
}
