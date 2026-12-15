//! Private Coder credentials, account selection, and serialized token rotation.

// Rust guideline compliant 2026-08-12

pub(crate) mod codex;

use std::collections::BTreeMap;
use std::env;
use std::fs::{self, File, OpenOptions};
use std::io::{ErrorKind, Write};
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt, PermissionsExt};
use std::path::PathBuf;

use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use uuid::Uuid;

use crate::oauth::{self, Grant, OpenAi};

pub const RESOURCE: &str = "https://api.openai.com/v1";

pub struct Store(pub PathBuf);

#[derive(Default, Serialize, Deserialize)]
#[serde(default)]
pub struct Data {
    pub active: Option<String>,
    pub accounts: BTreeMap<String, Value>,
    // Preserve unrecognized entries during a targeted change. Only nonempty
    // string credentials are available for use or shown as saved keys.
    api_keys: BTreeMap<String, Value>,
    #[serde(flatten)]
    extra: BTreeMap<String, Value>,
}

impl Data {
    pub fn account(&self) -> Option<&Value> {
        self.accounts.get(self.active.as_ref()?)
    }

    pub fn signed_in(&self) -> bool {
        self.account()
            .is_some_and(|a| field(a, "refresh_token").is_some() && a["plan_usage"] == true)
    }

    pub(crate) fn has_local_tokens(&self) -> bool {
        self.account().is_some_and(has_tokens)
    }

    pub(crate) fn saved_key(&self, name: &str) -> Option<&str> {
        self.api_keys.get(name)?.as_str().filter(|v| !v.is_empty())
    }

    pub(crate) fn saved_names(&self) -> impl Iterator<Item = &str> {
        self.api_keys
            .keys()
            .map(String::as_str)
            .filter(|name| valid_name(name) && self.saved_key(name).is_some())
    }

    pub fn key(&self, name: &str) -> Option<String> {
        if !valid_name(name) {
            return None;
        }
        env::var(name)
            .ok()
            .filter(|v| !v.is_empty())
            .or_else(|| self.saved_key(name).map(str::to_owned))
    }
}

pub(crate) fn valid_name(name: &str) -> bool {
    !name.is_empty()
        && !name
            .chars()
            .any(|c| c == '=' || c.is_control() || c.is_whitespace())
}

fn has_tokens(account: &Value) -> bool {
    ["access_token", "id_token", "refresh_token"]
        .iter()
        .any(|name| !account[*name].is_null())
}

fn same_issuer(account: &Value, api: &OpenAi) -> bool {
    account
        .get("issuer")
        .is_none_or(|issuer| issuer == &api.base)
}

pub fn field<'a>(v: &'a Value, key: &str) -> Option<&'a str> {
    v[key].as_str().filter(|s| !s.is_empty())
}

pub fn now() -> f64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap_or_default()
        .as_secs_f64()
}

fn clear(account: &mut Value) {
    if let Some(obj) = account.as_object_mut() {
        for key in ["access_token", "refresh_token", "id_token", "expires_at"] {
            obj.remove(key);
        }
    }
}

impl Store {
    pub fn new() -> Result<Self> {
        let root = match env::var_os("CODER_HOME").filter(|path| !path.is_empty()) {
            Some(path) => PathBuf::from(path),
            None => env::home_dir().context("Set CODER_HOME")?.join(".coder"),
        };
        fs::DirBuilder::new()
            .mode(0o700)
            .recursive(true)
            .create(&root)?;
        let meta = fs::metadata(&root)?;
        if meta.permissions().mode() & 0o077 != 0 {
            fs::set_permissions(&root, fs::Permissions::from_mode(0o700))?;
        }
        Ok(Self(root.canonicalize()?))
    }

    /// Session data must stay under the configured home. Missing roots
    /// are valid on first launch and are created by the caller.
    pub(crate) fn sessions(&self) -> Result<PathBuf> {
        let root = self.0.join("sessions");
        match root.symlink_metadata() {
            Ok(meta) => ensure!(meta.is_dir(), "Invalid sessions folder"),
            Err(e) if e.kind() == ErrorKind::NotFound => (),
            Err(e) => return Err(e.into()),
        }
        Ok(root)
    }

    pub fn read<T: serde::de::DeserializeOwned>(&self, name: &str, missing: T) -> Result<T> {
        match fs::read(self.0.join(name)) {
            Ok(bytes) => serde_json::from_slice(&bytes).map_err(|error| {
                anyhow::anyhow!(
                    "{name} is not valid JSON (line {}, column {}). Fix it before continuing.",
                    error.line(),
                    error.column()
                )
            }),
            Err(e) if e.kind() == ErrorKind::NotFound => Ok(missing),
            Err(e) => Err(e.into()),
        }
    }

    pub fn load(&self) -> Result<Data> {
        self.read("auth.json", Data::default())
    }

    pub fn lock(&self, name: &str) -> Result<File> {
        let file = OpenOptions::new()
            .create(true)
            .append(true)
            .mode(0o600)
            .open(self.0.join(name))?;
        file.lock()?;
        Ok(file)
    }

    pub fn write(&self, name: &str, bytes: &[u8]) -> Result<()> {
        let mut tmp = tempfile::NamedTempFile::new_in(&self.0)?;
        tmp.as_file()
            .set_permissions(fs::Permissions::from_mode(0o600))?;
        tmp.write_all(bytes)?;
        tmp.write_all(b"\n")?;
        tmp.as_file().sync_all()?;
        tmp.persist(self.0.join(name))?;
        Ok(())
    }

    fn save(&self, data: &Data) -> Result<()> {
        self.write("auth.json", &serde_json::to_vec_pretty(data)?)
    }

    pub fn set_key(&self, name: &str, key: Option<String>) -> Result<bool> {
        ensure!(valid_name(name), "Invalid key variable");
        let _guard = self.lock("auth.lock")?;
        let mut data = self.load()?;
        if let Some(key) = key {
            ensure!(!key.is_empty(), "No key given. Nothing was saved.");
            data.api_keys.insert(name.into(), Value::String(key));
        } else if data.api_keys.remove(name).is_none() {
            return Ok(false);
        }
        self.save(&data)?;
        Ok(true)
    }

    fn host_id(&self) -> Result<String> {
        let _guard = self.lock("auth.lock")?;
        match fs::read_to_string(self.0.join("host_id")) {
            Ok(s) if s.trim().starts_with("urn:uuid:") => return Ok(s.trim().to_owned()),
            Err(e) if e.kind() != ErrorKind::NotFound => return Err(e.into()),
            _ => {}
        }
        let id = Uuid::new_v4().urn().to_string();
        self.write("host_id", id.as_bytes())?;
        Ok(id)
    }

    pub fn login(
        &self,
        api: &OpenAi,
        new_account: bool,
        port: u16,
        open: impl FnOnce(&str, u16),
    ) -> Result<(Value, bool)> {
        let host = self.host_id()?;
        let data = self.load()?;
        let existing = data
            .account()
            .filter(|a| !new_account && same_issuer(a, api));
        let (claims, client, tokens) = api.authorize(existing, &host, port, open)?;
        let sub = field(&claims, "sub").context("ID token has no subject")?;
        ensure!(
            existing
                .and_then(|a| field(a, "subject"))
                .is_none_or(|old| old == sub),
            "Signed in as a different account. Use coder login --new-account."
        );
        let _guard = self.lock("auth.lock")?;
        let mut data = self.load()?;
        let account = data.accounts.entry(sub.into()).or_insert_with(|| json!({}));
        ensure!(account.is_object(), "Invalid account record in auth.json");
        let first = !same_issuer(account, api) || field(account, "client_id").is_none();
        account["subject"] = json!(sub);
        account["issuer"] = claims["iss"].clone();
        account["email"] = claims["email"].clone();
        account["client_id"] = json!(client);
        account["ext_agent_host_id"] = json!(host);
        oauth::apply(account, tokens, Grant::Login)?;
        let result = account.clone();
        data.active = Some(sub.into());
        self.save(&data)?;
        Ok((result, first))
    }

    /// Recheck expiry under the process lock before using a rotating refresh token.
    pub fn token(&self, api: &OpenAi, subject: &str, rejected: Option<&str>) -> Result<String> {
        let _guard = self.lock("auth.lock")?;
        let mut data = self.load()?;
        ensure!(
            data.active.as_deref() == Some(subject),
            "ChatGPT account changed. Retry with the intended account."
        );
        let account = data
            .accounts
            .get_mut(subject)
            .context("To sign in with ChatGPT, run `coder login`.")?;
        ensure!(
            same_issuer(account, api),
            "Sign-in issuer changed. Run coder login."
        );
        ensure!(
            account["plan_usage"] == true,
            "Plan usage is not enabled. Run coder login again."
        );
        let refresh = field(account, "refresh_token").context("Run coder login.")?;
        let client =
            field(account, "client_id").context("Missing registration. Run coder login.")?;
        // Leave the same five-minute margin for a pending model call as Freehand.
        if let Some(token) = field(account, "access_token")
            && rejected != Some(token)
            && account["expires_at"].as_f64().unwrap_or_default() > now() + 300.0
        {
            return Ok(token.into());
        }
        let Some(tokens) = api.refresh(client, refresh)? else {
            clear(account);
            self.save(&data)?;
            bail!("ChatGPT sign-in is no longer valid. Run coder login.");
        };
        oauth::apply(account, tokens, Grant::Refresh)?;
        let token = field(account, "access_token")
            .context("Missing access token")?
            .to_owned();
        // Keep a rotated refresh token for logout even if the new grant no
        // longer permits inference or discovery.
        self.save(&data)?;
        ensure!(
            data.signed_in(),
            "Plan usage is no longer enabled. Run coder login again."
        );
        Ok(token)
    }

    pub fn logout(&self, api: &OpenAi) -> Result<Option<bool>> {
        let _guard = self.lock("auth.lock")?;
        let mut data = self.load()?;
        let Some(account) = data
            .active
            .as_ref()
            .and_then(|id| data.accounts.get_mut(id))
        else {
            return Ok(None);
        };
        if !has_tokens(account) {
            return Ok(None);
        }
        // A damaged or partial sign-in may only have an access or ID token.
        // Clear it locally even when remote revocation is impossible.
        let revoked = same_issuer(account, api)
            && field(account, "client_id")
                .zip(field(account, "refresh_token"))
                .is_some_and(|(id, refresh)| api.revoke(id, refresh));
        clear(account);
        self.save(&data)?;
        Ok(Some(revoked))
    }
}
