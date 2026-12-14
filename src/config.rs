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

pub fn preset(args: &Login) -> Result<Value> {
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
            r"[a-z]{2}(?:-[a-z]+)+-[0-9]{1,2}",
            &["AWS_REGION", "AWS_DEFAULT_REGION"][..],
        ),
        (
            "project",
            &args.project,
            r"[a-z][a-z0-9-]{4,28}[a-z0-9]",
            &[
                "GOOGLE_CLOUD_PROJECT",
                "CLOUDSDK_CORE_PROJECT",
                "GCLOUD_PROJECT",
            ][..],
        ),
        (
            "resource",
            &args.resource,
            r"[a-z0-9](?:[a-z0-9-]{0,62}[a-z0-9])?",
            &[][..],
        ),
    ] {
        let marker = format!("{{{place}}}");
        if !base.contains(&marker) {
            continue;
        }
        let re = Regex::new(&format!("^{pattern}$"))?;
        let offered = vars
            .iter()
            .filter_map(|n| env::var(n).ok())
            .find(|v| re.is_match(v.trim()))
            .unwrap_or_else(|| field(spec, place).unwrap_or_default().into());
        let value = match provided {
            Some(v) => v.clone(),
            None => read_line(place, offered.trim())?,
        };
        ensure!(re.is_match(value.trim()), "Pass a valid --{place}.");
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
        cfg["model"] = json!(match &args.deployment {
            Some(v) => v.trim().to_owned(),
            None => read_line("Deployment name", offered)?,
        });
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

pub fn switch(store: &Store, cfg: Value, label: &str) -> Result<()> {
    let _lock = store.lock("config.lock")?;
    let mut data = settings(store)?;
    let mut old = json!({});
    for key in [
        "provider",
        "gateway",
        "reasoning_effort",
        "model",
        "api_base",
        "auth",
        "api_key_env",
        "request_extra",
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
    let old_label = if !old["gateway"].is_null() {
        "Gateway"
    } else if identity(&old) == identity(&json!({})) {
        "OpenAI"
    } else {
        "Current connection"
    };
    profiles
        .entry(active)
        .or_insert_with(|| json!({"name":old_label}))["config"] = old;
    let target = identity(&cfg);
    let id = profiles
        .iter()
        .find(|(_, v)| identity(&v["config"]) == target)
        .map(|(id, _)| id.clone())
        .unwrap_or_else(new_id);
    let next = profiles
        .entry(id.clone())
        .or_insert_with(|| json!({"name":label,"config":cfg}))["config"]
        .clone();
    let map = data.as_object_mut().context("Invalid settings")?;
    map.extend(next.as_object().context("Invalid profile")?.clone());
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
        let model = cli
            .model
            .as_deref()
            .or_else(|| field(&cfg, "model"))
            .unwrap_or(defaults(provider).2)
            .to_owned();
        let gateway = &settings["gateway"];
        if cli.provider.is_none()
            && let Some(base) = field(gateway, "api_base")
        {
            let base = base.trim_end_matches('/');
            provider = if model.contains("claude-") {
                ANTHROPIC
            } else if model.contains("gemini-") {
                CHAT
            } else {
                RESPONSES
            };
            cfg["api_base"] = if provider == ANTHROPIC {
                json!(
                    field(gateway, "anthropic_api_base")
                        .unwrap_or(base.strip_suffix("/v1").unwrap_or(base))
                )
            } else {
                json!(base)
            };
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
        let effort = cli
            .effort
            .as_deref()
            .or_else(|| field(&cfg["model_options"][&model], "reasoning_effort"))
            .or_else(|| field(settings, "reasoning_effort"))
            .unwrap_or(EFFORT);
        Ok(Self {
            provider: provider.into(),
            model,
            base: base.into(),
            mode: mode.into(),
            key,
            effort: effort.into(),
        })
    }

    pub fn own(&self) -> bool {
        self.base == defaults(&self.provider).0
    }
}
