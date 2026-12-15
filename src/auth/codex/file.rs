//! Read only the active ChatGPT access grant from Codex's default file store.

// Rust guideline compliant 2026-08-12

use super::{Grant, PROTOCOL};
use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use std::{fs, io::ErrorKind, path::Path};

pub(super) enum Session {
    Active(Grant),
    Missing,
    Managed,
}

// Leave keyring selection, workspace policy and token rotation to Codex.
// No model, prompt, tool or project settings cross this boundary.
#[derive(Deserialize)]
struct AuthSettings {
    cli_auth_credentials_store: Option<String>,
    forced_login_method: Option<String>,
    forced_chatgpt_workspace_id: Option<String>,
    chatgpt_base_url: Option<String>,
}

#[derive(Deserialize)]
struct Credentials {
    auth_mode: Option<String>,
    #[serde(rename = "OPENAI_API_KEY")]
    api_key: Option<serde::de::IgnoredAny>,
    personal_access_token: Option<serde::de::IgnoredAny>,
    bedrock_api_key: Option<serde::de::IgnoredAny>,
    bedrock_access_keys: Option<serde::de::IgnoredAny>,
    tokens: Option<Tokens>,
}

#[derive(Deserialize)]
struct Tokens {
    access_token: String,
    account_id: Option<String>,
}

pub(super) fn cached(home: &Path) -> Result<Session> {
    let config = match fs::read_to_string(home.join("config.toml")) {
        Ok(text) => text,
        Err(e) if e.kind() == ErrorKind::NotFound => String::new(),
        Err(e) => return Err(e).context("Cannot read Codex authentication settings"),
    };
    let settings: AuthSettings = toml::from_str(&config)
        .map_err(|_| anyhow::anyhow!("Check the authentication settings in Codex config.toml."))?;
    if settings
        .cli_auth_credentials_store
        .as_deref()
        .unwrap_or("file")
        != "file"
        || settings.forced_login_method.is_some()
        || settings.forced_chatgpt_workspace_id.is_some()
        || settings.chatgpt_base_url.is_some()
        || Path::new("/etc/codex/requirements.toml").try_exists()?
        || Path::new("/etc/codex/managed_config.toml").try_exists()?
    {
        return Ok(Session::Managed);
    }
    let path = home.join("auth.json");
    let file = match fs::File::open(path) {
        Ok(file) => file,
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(Session::Missing),
        Err(e) => return Err(e).context("Cannot read Codex auth.json"),
    };
    let meta = file.metadata()?;
    ensure!(
        meta.is_file() && meta.len() <= 4 * 1024 * 1024,
        "Invalid Codex auth.json"
    );
    let auth: Credentials = serde_json::from_reader(std::io::BufReader::new(file))
        .map_err(|_| anyhow::anyhow!("Invalid Codex auth.json. Check codex login status."))?;
    let managed = match auth.auth_mode.as_deref() {
        Some(mode) => mode == "chatgpt",
        None => {
            auth.api_key.is_none()
                && auth.personal_access_token.is_none()
                && auth.bedrock_api_key.is_none()
                && auth.bedrock_access_keys.is_none()
        }
    };
    ensure!(
        managed,
        "Codex is using a different sign-in method. Sign in with ChatGPT in Codex first, or use coder login codex --new-account."
    );
    let Some(tokens) = auth.tokens else {
        return Ok(Session::Missing);
    };
    let grant = Grant::parse(&tokens.access_token)?;
    ensure!(
        tokens.account_id.is_none_or(|id| id == grant.workspace),
        PROTOCOL
    );
    if grant
        .expires
        .is_none_or(|exp| exp as f64 <= crate::auth::now() + 300.)
    {
        return Ok(Session::Managed);
    }
    Ok(Session::Active(grant))
}
