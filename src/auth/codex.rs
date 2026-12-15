//! Opt-in link to the installed Codex CLI's managed ChatGPT session.

// Rust guideline compliant 2026-08-12

mod file;
mod homes;
pub(crate) use homes::{forget_private, status};

use super::{Data, Store, field};
use crate::{Login, config, control::Control};
use anyhow::{Context, Result, bail, ensure};
use base64::{Engine, engine::general_purpose::URL_SAFE_NO_PAD};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    env,
    io::{BufRead, BufReader, Read, Write},
    path::Path,
    process::{Child, Command, Stdio},
    sync::mpsc,
    time::{Duration, Instant},
};

pub(crate) const BASE: &str = "https://chatgpt.com/backend-api/codex";
// Codex filters the model list by client compatibility. Coder's own
// package version is unrelated and can make every model invisible.
const MODELS_CLIENT_VERSION: &str = "0.177.4";
const PRIVATE: &str = "codex_private";
const LINK: &str = "codex_account_fingerprint";
const RETRY: &str = "Codex ChatGPT sign-in is unavailable. Run coder login codex.";
const PROTOCOL: &str =
    "Could not read the Codex ChatGPT session. Check codex login status and update the Codex CLI.";

impl Data {
    pub(crate) fn codex_link(&self) -> Option<&str> {
        self.extra
            .get(LINK)?
            .as_str()
            .filter(|v| v.len() == 64 && v.bytes().all(|b| b.is_ascii_hexdigit()))
    }
}

impl Store {
    fn set_codex_link(&self, id: Option<&str>, private: bool) -> Result<()> {
        let _lock = self.lock("auth.lock")?;
        let mut data = self.load()?;
        let Some(id) = id else {
            data.extra.remove(PRIVATE);
            if data.extra.remove(LINK).is_some() {
                self.save(&data)?;
            }
            return Ok(());
        };
        let prior = data.extra.clone();
        data.extra.insert(LINK.into(), json!(id));
        if private {
            data.extra.insert(PRIVATE.into(), json!(true));
        } else {
            data.extra.remove(PRIVATE);
        }
        self.save(&data)?;
        // Keep the credential lock through profile selection so a failed
        // switch cannot roll back a concurrent key change or disconnection.
        if let Err(error) = config::switch(
            self,
            json!({"provider":config::RESPONSES,"api_base":BASE,"auth":"codex"}),
            "ChatGPT (codex)",
        ) {
            data.extra = prior;
            self.save(&data)?;
            return Err(error);
        }
        Ok(())
    }
}

pub(crate) fn unlink(store: &Store) -> Result<()> {
    store.set_codex_link(None, false)?;
    ui_println!("Disconnected Codex from Coder. Codex credentials were left unchanged.");
    Ok(())
}

fn command(codex_home: &Path) -> Result<Command> {
    let executable = crate::shell::executable("codex")
        .context("Install the Codex CLI and put codex on PATH.")?;
    let home = env::home_dir().context("Set HOME to use Codex.")?;
    let mut cmd = Command::new(executable);
    // The project being edited must not control Codex configuration or auth.
    cmd.current_dir(&home).env("CODEX_HOME", codex_home);
    for key in [
        "OPENAI_API_KEY",
        "CODEX_API_KEY",
        "CODEX_ACCESS_TOKEN",
        "OPENAI_BASE_URL",
    ] {
        cmd.env_remove(key);
    }
    Ok(cmd)
}

pub(crate) fn login(store: &Store, args: &Login) -> Result<()> {
    if args.new_account || !link_existing(store)? {
        // Stage a new sign-in in Coder's private home. Never log in, log out,
        // or overwrite an account in the user's standalone Codex installation.
        let staging = tempfile::Builder::new()
            .prefix(".codex-login-")
            .tempdir_in(&store.0)?;
        let mut cmd = command(staging.path())?;
        cmd.arg("login");
        if args.no_browser {
            cmd.arg("--device-auth");
        }
        let status = cmd
            .status()
            .context("Install the Codex CLI to sign in with Codex.")?;
        ensure!(
            status.success(),
            "Codex sign-in did not complete. Coder settings are unchanged."
        );
        homes::install(store, staging.path())?;
    }
    ui_println!("Connected to ChatGPT through Codex. New sessions use your Codex sign-in.");
    Ok(())
}

// Keep the terminal in Coder when no interactive authentication is needed.
pub(crate) fn link_existing(store: &Store) -> Result<bool> {
    let shared = homes::shared(store)?;
    let external = read(&shared, false, None);
    if let Ok(Some(grant)) = &external {
        store.set_codex_link(Some(&grant.fingerprint), false)?;
        return Ok(true);
    }
    let private = homes::private(store)?;
    if private.join("auth.json").is_file()
        && let Some(grant) = read(&private, false, None)?
    {
        store.set_codex_link(Some(&grant.fingerprint), true)?;
        return Ok(true);
    }
    external?;
    Ok(false)
}

// Never serialize, log or persist the delegated access token. Codex alone
// handles its refresh token, account policies and file/keyring selection.
pub(crate) struct Grant {
    pub(crate) bearer: String,
    pub(crate) workspace: String,
    expires: Option<u64>,
    fingerprint: String,
}

impl Grant {
    pub(crate) fn authorize(
        &self,
        req: reqwest::RequestBuilder,
        path: &str,
    ) -> reqwest::RequestBuilder {
        let req = req
            .bearer_auth(&self.bearer)
            .header("ChatGPT-Account-Id", &self.workspace)
            .header("originator", "coder");
        if path == "/models" {
            req.query(&[("client_version", MODELS_CLIENT_VERSION)])
        } else {
            req.header("accept", "text/event-stream")
        }
    }

    fn parse(token: &str) -> Result<Self> {
        // Unverified payload fields are only routing hints and an account
        // continuity check. Only the fixed HTTPS service authenticates the JWT.
        let bytes = URL_SAFE_NO_PAD
            .decode(token.split('.').nth(1).context(PROTOCOL)?)
            .map_err(|_| anyhow::anyhow!(PROTOCOL))?;
        let claims: Value =
            serde_json::from_slice(&bytes).map_err(|_| anyhow::anyhow!(PROTOCOL))?;
        let auth = &claims["https://api.openai.com/auth"];
        ensure!(
            auth["chatgpt_account_is_fedramp"] != true,
            "This Codex workspace requires a different endpoint."
        );
        let workspace = field(auth, "chatgpt_account_id").context(PROTOCOL)?;
        let user = field(auth, "chatgpt_user_id")
            .or_else(|| field(auth, "user_id"))
            .or_else(|| field(&claims, "sub"))
            .context(PROTOCOL)?;
        ensure!(
            workspace.bytes().all(|b| b.is_ascii_graphic())
                && token.bytes().all(|b| b.is_ascii_graphic()),
            PROTOCOL
        );
        let fingerprint = crate::session::hex(&Sha256::digest(format!("{workspace}\0{user}")));
        Ok(Self {
            bearer: token.to_owned(),
            workspace: workspace.into(),
            expires: claims["exp"].as_u64(),
            fingerprint,
        })
    }
}

pub(crate) fn token(
    store: &Store,
    link: &str,
    rejected: Option<&str>,
    control: Option<&Control>,
) -> Result<Grant> {
    let home = homes::select(store, link, control)?;
    acquire(store, link, rejected, |refresh| {
        read(&home, refresh, control)?.context(RETRY)
    })
}

fn acquire(
    store: &Store,
    link: &str,
    rejected: Option<&str>,
    mut read: impl FnMut(bool) -> Result<Grant>,
) -> Result<Grant> {
    let mut load = |refresh| -> Result<Grant> {
        let grant = read(refresh)?;
        ensure!(
            grant.fingerprint == link && store.load()?.codex_link() == Some(link),
            "Codex account or workspace changed. Run coder login codex to reconnect."
        );
        Ok(grant)
    };
    let grant = load(false)?;
    if rejected == Some(grant.bearer.as_str()) {
        let refreshed = load(true)?;
        ensure!(
            refreshed.bearer != grant.bearer,
            "Codex could not refresh the rejected session. Run coder login codex --new-account."
        );
        return Ok(refreshed);
    }
    Ok(grant)
}

struct Server(Child);

impl Drop for Server {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

fn read(home: &Path, refresh: bool, control: Option<&Control>) -> Result<Option<Grant>> {
    if !refresh {
        match file::cached(home)? {
            file::Session::Active(grant) => return Ok(Some(grant)),
            file::Session::Missing => return Ok(None),
            file::Session::Managed => {}
        }
    }
    let mut child = Server(
        command(home)?
            .arg("app-server")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .context(
                "Could not start codex app-server. Install the Codex CLI and put codex on PATH.",
            )?,
    );
    let mut input = child.0.stdin.take().context(PROTOCOL)?;
    let output = child.0.stdout.take().context(PROTOCOL)?;
    let (tx, rx) = mpsc::sync_channel(4);
    std::thread::spawn(move || {
        for line in BufReader::new(output.take(1024 * 1024)).lines() {
            let Ok(line) = line else { break };
            let Ok(packet) = serde_json::from_str::<Value>(&line) else {
                break;
            };
            if packet.get("id").is_some() && tx.send(packet).is_err() {
                break;
            }
        }
    });
    let deadline = Instant::now() + Duration::from_secs(20);
    let result = |id: u64| -> Result<Value> {
        loop {
            if let Some(control) = control {
                control.check()?
            }
            ensure!(Instant::now() < deadline, "Codex authentication timed out.");
            match rx.recv_timeout(Duration::from_millis(50)) {
                Ok(mut packet) => {
                    ensure!(packet["id"] == id && packet["result"].is_object(), PROTOCOL);
                    return Ok(packet["result"].take());
                }
                Err(mpsc::RecvTimeoutError::Timeout) => continue,
                Err(_) => bail!(PROTOCOL),
            }
        }
    };
    let mut send = |packet: Value| -> Result<()> {
        writeln!(input, "{packet}").context(PROTOCOL)?;
        Ok(())
    };
    send(
        json!({"id":1,"method":"initialize","params":{"clientInfo":{"name":"coder","version":env!("CARGO_PKG_VERSION")}}}),
    )?;
    result(1)?;
    send(json!({"method":"initialized","params":{}}))?;
    // Ask for the active method before requesting any secret. In particular,
    // a Codex API key must not be imported as a ChatGPT session.
    for (id, include) in [(2, false), (3, true)] {
        send(json!({"id":id,"method":"getAuthStatus","params":{
            "includeToken":include,"refreshToken":include && refresh}}))?;
        let status = result(id)?;
        ensure!(
            status["requiresOpenaiAuth"] == true,
            "Codex is configured for a different provider. Select OpenAI in Codex first."
        );
        match field(&status, "authMethod") {
            Some("chatgpt") if !include => continue,
            Some("chatgpt") => {
                return Ok(Some(Grant::parse(
                    field(&status, "authToken").context(RETRY)?,
                )?));
            }
            None if !include
                && status.get("authMethod") == Some(&Value::Null)
                && status["authToken"].is_null() =>
            {
                return Ok(None);
            }
            _ => bail!(
                "Codex is using a different sign-in method. Sign in with ChatGPT in Codex first, or use coder login codex --new-account."
            ),
        }
    }
    bail!(PROTOCOL)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn grant(user: &str, signature: &str) -> Grant {
        let payload=URL_SAFE_NO_PAD.encode(json!({
            "https://api.openai.com/auth":{"chatgpt_account_id":"org-123","chatgpt_user_id":user}
        }).to_string());
        Grant::parse(&format!("e30.{payload}.{signature}")).unwrap()
    }

    #[test]
    fn rotates_rejected_tokens_only_for_the_linked_identity() {
        let dir = tempfile::tempdir().unwrap();
        let store = Store(dir.path().to_owned());
        let initial = grant("alice", "old");
        let id = &initial.fingerprint;
        store.set_codex_link(Some(id), false).unwrap();
        let mut requested = Vec::new();
        let rotated = acquire(&store, id, Some(&initial.bearer), |refresh| {
            requested.push(refresh);
            Ok(grant("alice", if refresh { "new" } else { "old" }))
        })
        .unwrap();
        assert_eq!(requested, [false, true]);
        assert!(rotated.bearer.ends_with(".new"));
        let already_rotated = acquire(&store, id, Some(&initial.bearer), |refresh| {
            assert!(!refresh);
            Ok(grant("alice", "new"))
        })
        .unwrap();
        assert_eq!(already_rotated.bearer, rotated.bearer);
        assert!(
            acquire(&store, id, Some(&initial.bearer), |_| Ok(grant(
                "alice", "old"
            )))
            .is_err()
        );
        assert!(
            acquire(&store, id, Some(&initial.bearer), |refresh| Ok(grant(
                if refresh { "bob" } else { "alice" },
                "old"
            )))
            .is_err()
        );
        store.set_codex_link(None, false).unwrap();
        assert!(acquire(&store, id, None, |_| Ok(grant("alice", "new"))).is_err());
    }

    #[test]
    fn codex_models_and_responses_use_the_workspace_and_bearer() {
        let client = reqwest::Client::new();
        let grant = grant("alice", "test");
        for path in ["/models", "/responses"] {
            let url = format!("{BASE}{path}");
            let builder = if path == "/models" {
                client.get(&url)
            } else {
                client.post(&url)
            };
            let request = grant.authorize(builder, path).build().unwrap();
            assert_eq!(request.headers()["chatgpt-account-id"], "org-123");
            assert_eq!(
                request.headers()["authorization"],
                format!("Bearer {}", grant.bearer)
            );
            assert_eq!(request.headers()["originator"], "coder");
            if path == "/models" {
                assert_eq!(
                    request.url().as_str(),
                    format!("{url}?client_version=0.177.4")
                );
            } else {
                assert_eq!(request.url().as_str(), url);
                assert_eq!(request.headers()["accept"], "text/event-stream");
            }
        }
    }
}
