//! Coder service presets, connection profiles, and per-task overrides.

// Rust guideline compliant 2026-08-12

use crate::auth::{RESOURCE, Store, field};
use crate::{Cli, Login};
use anyhow::{Context, Result, ensure};
use regex::Regex;
use serde_json::{Value, json};
use std::env;
use std::io::{self, IsTerminal, Write};
use std::sync::LazyLock;
use uuid::Uuid;

pub const MODEL: &str = "gpt-6.3-astra";
pub const EFFORT: &str = "high";
pub const RESPONSES: &str = "openai-responses";
pub const CHAT: &str = "openai-chat";
pub const ANTHROPIC: &str = "anthropic";

pub static SERVICES: LazyLock<Value> = LazyLock::new(|| {
    serde_json::from_str(include_str!("services.json"))
        .expect("bundled service presets must be valid JSON")
});

pub fn names() -> impl Iterator<Item = &'static str> {
    SERVICES
        .as_object()
        .expect("service catalog must be an object")
        .values()
        .filter_map(|s| field(s, "api_key_env"))
}

pub fn settings(store: &Store) -> Result<Value> {
    let v: Value = store.read("config.json", json!({}))?;
    ensure!(v.is_object(), "config.json must hold a JSON object");
    Ok(v)
}

const STARTER_CONFIG: &str = include_str!("default-config.json");

/// Seed only new user files. Call under the config lock before a settings write.
pub(crate) fn settings_for_update(store: &Store) -> Result<Value> {
    if store.0.join("config.json").try_exists()? {
        return settings(store);
    }
    Ok(serde_json::from_str(STARTER_CONFIG)?)
}

/// Materialize the starter file before the first explicit voice session.
pub(crate) fn initialize_settings(store: &Store) -> Result<()> {
    let _guard = store.lock("config.lock")?;
    if !store.0.join("config.json").try_exists()? {
        store.write("config.json", STARTER_CONFIG.trim_end().as_bytes())?;
    }
    Ok(())
}

pub fn read_line(prompt: &str, offered: &str) -> Result<String> {
    if io::stdin().is_terminal() {
        print!("{prompt} [{offered}]: ");
        io::stdout().flush()?;
        let mut line = String::new();
        io::stdin().read_line(&mut line)?;
        if !line.trim().is_empty() {
            return Ok(line.trim().into());
        }
    }
    Ok(offered.into())
}

// Validate the same substitutions when prompting and recognizing a saved address.
const REGION: &str = r"[a-z]{2}(?:-[a-z]+)+-[0-9]{1,2}";
const PROJECT: &str = r"[a-z][a-z0-9-]{4,28}[a-z0-9]";
const RESOURCE_NAME: &str = r"[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?";

// Azure resources and AWS regions each occupy one DNS label. The region
// grammar alone allows arbitrarily long values, including from AWS_REGION.
fn valid_place(pattern: &Regex, value: &str) -> bool {
    let value = value.trim();
    value.len() <= 63 && pattern.is_match(value)
}

pub(crate) fn check_address(base: &str) -> Result<()> {
    if !base.contains('{') {
        return Ok(());
    }
    for place in ["region", "resource", "project"] {
        ensure!(
            !base.contains(&format!("{{{place}}}")),
            "Fill in the {place} in the service address before connecting."
        );
    }
    Ok(())
}

pub fn preset(args: &Login) -> Result<Value> {
    let spec = &SERVICES[&args.service];
    resolve_preset(args, |place, offered| {
        if !crate::terminal::enabled() {
            return read_line(place, offered);
        }
        let hint = match place {
            "project" => "Enter your Google Cloud project ID.",
            "resource" => "Enter the resource name from your Azure endpoint.",
            "region" => "Enter the region hosting your models.",
            _ => "Enter the deployment name from your Azure resource.",
        };
        let label = field(spec, "label").unwrap_or(&args.service);
        crate::terminal::dialog::text(&format!("{label} {}", place.to_lowercase()), hint, offered)
            .context("Setup canceled. Nothing was saved.")
    })
}

/// Resolve and validate service addresses using the same defaults for login and check.
pub(crate) fn resolve_preset(
    args: &Login,
    prompt: impl Fn(&str, &str) -> Result<String>,
) -> Result<Value> {
    let spec = &SERVICES[&args.service];
    let mut cfg = json!({"provider":spec["provider"]});
    let Some(template) = field(spec, "api_base") else {
        return Ok(cfg);
    };
    let mut base = template.to_owned();
    for (place, provided, pattern, vars) in [
        (
            "region",
            &args.region,
            REGION,
            &["AWS_REGION", "AWS_DEFAULT_REGION"][..],
        ),
        (
            "project",
            &args.project,
            PROJECT,
            &[
                "GOOGLE_CLOUD_PROJECT",
                "CLOUDSDK_CORE_PROJECT",
                "GCLOUD_PROJECT",
            ][..],
        ),
        ("resource", &args.resource, RESOURCE_NAME, &[][..]),
    ] {
        let marker = format!("{{{place}}}");
        if !base.contains(&marker) {
            continue;
        }
        let re = Regex::new(&format!("^{pattern}$"))?;
        let offered = vars
            .iter()
            .filter_map(|n| env::var(n).ok())
            .find(|v| valid_place(&re, v))
            .unwrap_or_else(|| field(spec, place).unwrap_or_default().into());
        let value = match provided {
            Some(v) => v.clone(),
            None => prompt(place, offered.trim())?,
        };
        if !valid_place(&re, &value) {
            anyhow::bail!(match place {
                "resource" if !value.trim().is_empty() => {
                    "Invalid Azure resource. Enter a resource name like my-resource."
                }
                "resource" => "Pass a resource name like my-resource with --resource.",
                "region" => "The supplied value is not a region name. Try --region us-east-1.",
                _ => "Pass a valid Google Cloud project ID with --project.",
            });
        }
        base = base.replace(&marker, value.trim());
    }
    cfg["api_base"] = json!(base);
    for k in ["auth", "api_key_env", "model"] {
        if !spec[k].is_null() {
            cfg[k] = spec[k].clone();
        }
    }
    if spec["deployment"] == true {
        let offered = field(spec, "model").unwrap_or(MODEL);
        let deployment = match &args.deployment {
            Some(v) => v.trim().to_owned(),
            None => prompt("Deployment name", offered)?,
        };
        ensure!(
            !deployment.is_empty() && !deployment.contains(char::is_control),
            "Enter a nonempty, single-line Azure deployment name."
        );
        cfg["model"] = json!(deployment);
    }
    Ok(cfg)
}

pub fn defaults(provider: &str) -> (&'static str, &'static str, &'static str) {
    match provider {
        ANTHROPIC => (
            "https://api.anthropic.com",
            "ANTHROPIC_API_KEY",
            "claude-opus-5-5",
        ),
        CHAT => ("", "OPENAI_API_KEY", ""),
        "copilot" => (
            "https://api.githubcopilot.com",
            "COPILOT_GITHUB_TOKEN",
            "auto",
        ),
        _ => (RESOURCE, "OPENAI_API_KEY", MODEL),
    }
}

fn identity(v: &Value) -> Value {
    let provider = field(v, "provider").unwrap_or(RESPONSES);
    let (own, default_key, _) = defaults(provider);
    let base = field(v, "api_base").unwrap_or(own).trim_end_matches('/');
    let key =
        field(v, "api_key_env").or_else(|| (!own.is_empty() && base == own).then_some(default_key));
    let mut mode = field(v, "auth").unwrap_or("auto");
    if mode == "auto" && (provider != RESPONSES || base != own) {
        mode = "api_key";
    }
    json!([provider, base, key, mode, v["gateway"]])
}

pub(crate) fn same_connection(a: &Value, b: &Value) -> bool {
    identity(a) == identity(b)
}

pub(crate) fn connection_label(cfg: &Value) -> Result<&'static str> {
    if !cfg["gateway"].is_null() {
        return Ok("Gateway");
    }
    let provider = field(cfg, "provider").unwrap_or(RESPONSES);
    if provider == "copilot" {
        return Ok("GitHub Copilot");
    }
    let (own, key, _) = defaults(provider);
    let base = field(cfg, "api_base").unwrap_or(own).trim_end_matches('/');
    let key = field(cfg, "api_key_env").or_else(|| (base == own && !own.is_empty()).then_some(key));
    Ok(service(provider, base)?
        .filter(|id| field(&SERVICES[*id], "api_key_env") == key)
        .and_then(|id| field(&SERVICES[id], "label"))
        .unwrap_or("Current connection"))
}

fn service(provider: &str, base: &str) -> Result<Option<&'static str>> {
    for (id, spec) in SERVICES.as_object().into_iter().flatten() {
        if spec["provider"] != provider {
            continue;
        }
        let template = field(spec, "api_base").unwrap_or(defaults(provider).0);
        let matches = if template.contains('{') {
            let pattern = regex::escape(template)
                .replace(r"\{region\}", REGION)
                .replace(r"\{project\}", PROJECT)
                .replace(r"\{resource\}", RESOURCE_NAME);
            Regex::new(&format!("^{pattern}$"))?.is_match(base)
        } else {
            base == template
        };
        if matches {
            return Ok(Some(id));
        }
    }
    Ok(None)
}

/// Azure deployments belong to one resource. A named check can reuse the
/// selected deployment only when its endpoint, API and key still match.
pub(crate) fn checks_saved_deployment(name: &str, cli: &Cli, cfg: &Value) -> Result<bool> {
    let spec = &SERVICES[name];
    if spec["deployment"] != true
        || field(cfg, "api_key_env") != field(spec, "api_key_env")
        || !cfg["gateway"].is_null()
    {
        return Ok(false);
    }
    let route = Route::new(cli, cfg)?;
    Ok(route.matches_connection(cfg) && route.regional_service()? == Some(name))
}

pub fn switch(store: &Store, cfg: Value, label: &str) -> Result<()> {
    switch_profile(store, &cfg, label, None)
}

pub(crate) fn switch_profile(
    store: &Store,
    cfg: &Value,
    label: &str,
    deployment: Option<&str>,
) -> Result<()> {
    let _lock = store.lock("config.lock")?;
    let mut data = settings_for_update(store)?;
    let mut old = json!({});
    for key in [
        "provider",
        "gateway",
        "accounts",
        "reasoning_effort",
        "model",
        "api_base",
        "auth",
        "api_key_env",
        "request_extra",
        "pricing_per_token",
        "send_reasoning",
        "context_window",
        "max_output_tokens",
        "model_options",
        "service_tier",
    ] {
        if let Some(value) = data
            .as_object_mut()
            .context("Invalid settings")?
            .remove(key)
        {
            old[key] = value;
        }
    }
    let current = field(&data, "active_connection").map(str::to_owned);
    if data.get("connections").is_none() {
        data["connections"] = json!({});
    }
    let profiles = data["connections"]
        .as_object_mut()
        .context("Invalid connection profiles")?;
    ensure!(
        profiles
            .values()
            .all(|v| v["config"].is_object() && v["name"].is_string()),
        "Invalid connection profile"
    );
    let new_id = || Uuid::new_v4().simple().to_string()[..12].to_owned();
    let active = current
        .filter(|id| profiles.contains_key(id))
        .unwrap_or_else(|| {
            if profiles.contains_key("current") {
                new_id()
            } else {
                "current".into()
            }
        });
    let old_label = connection_label(&old)?;
    let target = identity(cfg);
    let id = if identity(&old) == target {
        active.clone()
    } else {
        profiles
            .iter()
            .find(|(id, v)| **id != active && identity(&v["config"]) == target)
            .map(|(id, _)| id.clone())
            .unwrap_or_else(new_id)
    };
    profiles
        .entry(active)
        .or_insert_with(|| json!({"name":old_label}))["config"] = old;
    let next = &mut profiles
        .entry(id.clone())
        .or_insert_with(|| json!({"name":label,"config":cfg}))["config"];
    // Key rotation preserves the saved model. An explicitly selected Azure
    // deployment should update the profile even when its endpoint is unchanged.
    if let Some(name) = deployment {
        next["model"] = json!(name);
    }
    let next = next.as_object().context("Invalid profile")?.clone();
    let map = data.as_object_mut().context("Invalid settings")?;
    map.extend(next);
    map.entry("provider").or_insert(json!(RESPONSES));
    data["active_connection"] = json!(id);
    store.write("config.json", &serde_json::to_vec_pretty(&data)?)
}

#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub struct Route {
    pub provider: String,
    pub model: String,
    pub base: String,
    pub mode: String,
    pub key: Option<String>,
    pub effort: String,
    #[serde(default)]
    pub gateway: Value,
}

// Pin only routing fields, including the key name, never its value.
fn gateway_config(settings: &Value) -> Value {
    let gw = &settings["gateway"];
    if field(gw, "api_base").is_none() {
        return Value::Null;
    }
    json!({"api_base":gw["api_base"], "anthropic_api_base":gw["anthropic_api_base"],
        "api_key_env":gw["api_key_env"], "accounts":gw["accounts"]})
}

pub(crate) fn gateway_target<'a>(gw: &'a Value, model: &str) -> Option<(&'static str, &'a str)> {
    let base = field(gw, "api_base")?.trim_end_matches('/');
    Some(if model.contains("claude-") {
        let target = field(gw, "anthropic_api_base")
            .unwrap_or_else(|| base.strip_suffix("/v1").unwrap_or(base));
        (ANTHROPIC, target.trim_end_matches('/'))
    } else if model.contains("gemini-") {
        (CHAT, base)
    } else {
        (RESPONSES, base)
    })
}

pub(crate) fn check_copilot_settings(cfg: &Value) -> Result<()> {
    ensure!(
        ["gateway", "request_extra"]
            .iter()
            .all(|key| cfg[key].is_null() || cfg[key].as_object().is_some_and(|v| v.is_empty()))
            && (cfg["max_output_tokens"].is_null() || cfg["max_output_tokens"] == 0),
        "Copilot uses the official SDK. Remove gateway, request_extra and max_output_tokens."
    );
    Ok(())
}

impl Route {
    pub fn new(cli: &Cli, settings: &Value) -> Result<Self> {
        let current = field(settings, "provider").unwrap_or(RESPONSES);
        let mut provider = cli.provider.as_deref().unwrap_or(current);
        let mut cfg = if current == provider {
            settings.clone()
        } else {
            json!({})
        };
        if field(&cfg, "auth") == Some("codex")
            && cli.auth.as_deref().is_some_and(|auth| auth != "codex")
        {
            cfg = json!({});
        }
        if cli.auth.as_deref() == Some("codex")
            && cli.api_base.is_none()
            && field(&cfg, "api_base").is_none()
        {
            cfg["api_base"] = json!(crate::auth::codex::BASE);
        }
        // A saved key or sign-in belongs to the configured endpoint. Name
        // credentials explicitly when redirecting this run to another service.
        let saved_base = field(&cfg, "api_base").unwrap_or(defaults(provider).0);
        if cli
            .api_base
            .as_deref()
            .is_some_and(|base| base.trim_end_matches('/') != saved_base.trim_end_matches('/'))
        {
            cfg["api_key_env"] = Value::Null;
            if matches!(field(&cfg, "auth"), Some("chatgpt" | "codex" | "google")) {
                cfg["auth"] = Value::Null;
            }
        }
        let gateway = if cli.provider.is_none()
            && cli.api_base.is_none()
            && !matches!(cli.auth.as_deref(), Some("chatgpt" | "codex" | "google"))
        {
            let mut gw = gateway_config(settings);
            if gw.is_object()
                && let Some(name) = &cli.api_key_env
            {
                gw["api_key_env"] = json!(name);
            }
            gw
        } else {
            Value::Null
        };
        // The model chooses the gateway protocol. An old direct-provider
        // default must not choose the model first and force that protocol.
        let fallback = if gateway.is_null() {
            defaults(provider).2
        } else {
            MODEL
        };
        let model = cli
            .model
            .as_deref()
            .or_else(|| field(&cfg, "model"))
            .unwrap_or(fallback)
            .to_owned();
        if provider == "copilot" {
            check_copilot_settings(&cfg)?;
            check_copilot_settings(&cfg["model_options"][&model])?;
        }
        if let Some((kind, base)) = gateway_target(&gateway, &model) {
            provider = kind;
            cfg["api_base"] = json!(base);
            cfg["api_key_env"] = gateway["api_key_env"].clone();
            cfg["auth"] = json!("api_key");
        }
        ensure!(
            matches!(provider, RESPONSES | ANTHROPIC | CHAT | "copilot"),
            "Unknown provider"
        );
        let (own, default_key, _) = defaults(provider);
        let base = cli
            .api_base
            .as_deref()
            .or_else(|| field(&cfg, "api_base"))
            .unwrap_or(own)
            .trim_end_matches('/');
        ensure!(!base.is_empty(), "Set --api-base for this provider");
        check_address(base)?;
        let key = cli
            .api_key_env
            .as_deref()
            .or_else(|| field(&cfg, "api_key_env"))
            .or_else(|| (base == own).then_some(default_key))
            .map(str::to_owned);
        let mode = cli
            .auth
            .as_deref()
            .or_else(|| field(&cfg, "auth"))
            .unwrap_or("auto");
        if mode == "codex" {
            ensure!(
                provider == RESPONSES
                    && base == crate::auth::codex::BASE
                    && gateway.is_null()
                    && key.is_none(),
                "Codex sign-in requires the Codex Responses endpoint without a gateway or API key."
            );
        }
        if provider == "copilot" {
            ensure!(
                base == own && mode == "auto",
                "Copilot uses the official SDK endpoint and sign-in"
            );
        }
        if mode == "google" {
            ensure!(
                gateway.is_null() && matches!(provider, CHAT | ANTHROPIC),
                "Google Cloud sign-in requires Vertex AI Chat Completions or Claude without a gateway."
            );
            if provider == ANTHROPIC {
                ensure!(
                    Regex::new(r"^https?://[^/]+/v1/projects/[^/]+/locations/[^/]+$")?
                        .is_match(base),
                    "Claude on Vertex AI requires /v1/projects/<project>/locations/<location>."
                );
            }
        }
        let mut route = Self {
            provider: provider.into(),
            model,
            base: base.into(),
            mode: mode.into(),
            key,
            effort: cli
                .effort
                .as_deref()
                .or_else(|| field(settings, "reasoning_effort"))
                .unwrap_or(EFFORT)
                .into(),
            gateway,
        };
        if cli.effort.is_none()
            && route.uses_model_settings(settings)
            && let Some(effort) = field(&cfg["model_options"][&route.model], "reasoning_effort")
        {
            route.effort = effort.into();
        }
        Ok(route)
    }

    /// A gateway can change protocols without changing its model options.
    /// Replacing its endpoint or explicitly bypassing it detaches those options.
    pub(crate) fn uses_model_settings(&self, settings: &Value) -> bool {
        let gateway = &settings["gateway"];
        if field(gateway, "api_base").is_some() || !self.gateway.is_null() {
            return ["api_base", "anthropic_api_base"]
                .iter()
                .all(|key| field(gateway, key) == field(&self.gateway, key));
        }
        let provider = field(settings, "provider").unwrap_or(RESPONSES);
        self.provider == provider
            && self.base
                == field(settings, "api_base")
                    .unwrap_or(defaults(provider).0)
                    .trim_end_matches('/')
    }

    pub fn select_model(&mut self, model: &str) {
        if let Some((provider, base)) = gateway_target(&self.gateway, model) {
            let (own, key, _) = defaults(provider);
            self.key = field(&self.gateway, "api_key_env")
                .or_else(|| (base == own).then_some(key))
                .map(str::to_owned);
            self.provider = provider.into();
            self.base = base.into();
        }
        self.model = model.into();
    }

    /// Another client may switch models and protocols on the same gateway.
    /// A changed service or credential requires reopening the session.
    pub(crate) fn permits_refresh(&self, next: &Self) -> bool {
        let mut expected = self.clone();
        expected.select_model(&next.model);
        expected.provider == next.provider
            && expected.base == next.base
            && expected.key == next.key
            && expected.mode == next.mode
            && expected.gateway == next.gateway
    }

    /// Discovery uses the gateway's shared bearer endpoint even when the
    /// selected model sends inference requests to a separate Messages API.
    pub(crate) fn discovery(&self) -> std::borrow::Cow<'_, Self> {
        let Some(base) = field(&self.gateway, "api_base") else {
            return std::borrow::Cow::Borrowed(self);
        };
        let key = field(&self.gateway, "api_key_env").map(str::to_owned);
        let mode = if self.mode == "none" || key.is_none() {
            "none"
        } else {
            "api_key"
        };
        std::borrow::Cow::Owned(Self {
            provider: RESPONSES.into(),
            base: base.trim_end_matches('/').into(),
            key,
            mode: mode.into(),
            ..self.clone()
        })
    }

    pub fn deployment(&self, accounts: &Value) -> String {
        if let Some(accounts) = self.gateway["accounts"]
            .as_object()
            .or_else(|| accounts.as_object())
        {
            for (prefix, account) in accounts {
                if !prefix.is_empty()
                    && let Some(name) = self.model.strip_prefix(prefix).filter(|s| !s.is_empty())
                    && let Some(account) = account.as_str().filter(|s| !s.is_empty())
                {
                    return format!("{}/{name}@{account}", prefix.trim_end_matches('-'));
                }
            }
        }
        self.model.clone()
    }

    pub(crate) fn matches_connection(&self, cfg: &Value) -> bool {
        if self.gateway != gateway_config(cfg) {
            return false;
        }
        if !self.gateway.is_null() {
            return self.mode == "api_key";
        }
        identity(cfg)
            == identity(&json!({
                "provider":self.provider,"api_base":self.base,"auth":self.mode,"api_key_env":self.key
            }))
    }

    pub fn save_preference(&self, store: &Store, connection: &Value, model: bool) -> Result<()> {
        let _guard = store.lock("config.lock")?;
        let mut data = settings_for_update(store)?;
        let active = data["active_connection"].clone();
        if connection != &active || !self.matches_connection(&data) {
            return Ok(());
        }
        let (key, value) = if model {
            ("model", &self.model)
        } else {
            ("reasoning_effort", &self.effort)
        };
        if let Some(id) = active.as_str() {
            let profile = &data["connections"][id]["config"];
            if !profile.is_object() || !self.matches_connection(profile) {
                return Ok(());
            }
            data["connections"][id]["config"][key] = json!(value);
        }
        data[key] = json!(value);
        store.write("config.json", &serde_json::to_vec_pretty(&data)?)
    }

    // A cloud endpoint still requires a key when an address override has
    // correctly detached the previous key. Never infer the secret from a URL.
    pub(crate) fn regional_service(&self) -> Result<Option<&'static str>> {
        if !self.gateway.is_null() || !matches!(self.mode.as_str(), "auto" | "api_key") {
            return Ok(None);
        }
        let Ok(url) = reqwest::Url::parse(&self.base) else {
            return Ok(None);
        };
        let host = crate::catalog::service_host(&url).unwrap_or_default();
        if url.scheme() != "https"
            || url.port().is_some()
            || !(host.ends_with(".azure.com") || host.ends_with(".amazonaws.com"))
        {
            return Ok(None);
        }
        let base = format!("https://{host}{}", url.path().trim_end_matches('/'));
        Ok(service(&self.provider, &base)?
            .filter(|id| matches!(*id, "azure" | "azure-claude" | "bedrock" | "bedrock-openai")))
    }

    pub fn own(&self) -> bool {
        self.base == defaults(&self.provider).0
    }
}
