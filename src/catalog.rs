//! Synchronize model capabilities and resolve reasoning options by service.

// Rust guideline compliant 2026-08-12

mod capabilities;
mod discovery;
pub(crate) mod metadata;
#[cfg(test)]
mod tests;
pub(crate) mod trust;
pub(crate) use capabilities::window;
pub(crate) use discovery::{anthropic_models, take_models};

use crate::{
    auth::{Store, field},
    config::Route,
    usage::evidence::amount,
};
use anyhow::{Context, Result, ensure};
use reqwest::{Url, blocking::Client};
use serde_json::{Value, json};
use std::{collections::BTreeSet, io::Read, sync::LazyLock, time::Duration};

const LEVELS: [&str; 6] = ["none", "low", "medium", "high", "xhigh", "max"];
const SERVICES: &[(&str, &str)] = &[
    ("api.openai.com", "openai"),
    ("chatgpt.com", "openai"),
    ("api.anthropic.com", "anthropic"),
    ("generativelanguage.googleapis.com", "google"),
    ("api.x.ai", "xai"),
    ("api.groq.com", "groq"),
    ("api.mistral.ai", "mistral"),
    ("amazonaws.com", "amazon-bedrock"),
    ("openai.azure.com", "azure"),
    ("services.ai.azure.com", "azure-cognitive-services"),
    ("services.ai.azure.com", "azure"),
    ("aiplatform.googleapis.com", "google-vertex"),
    ("aiplatform.googleapis.com", "google-vertex-anthropic"),
];

/// Ignore a DNS root dot when matching provider capabilities.
pub(crate) fn service_host(url: &Url) -> Option<&str> {
    let host = url.host_str()?;
    Some(host.strip_suffix('.').unwrap_or(host))
}

pub(crate) fn efforts(store: &Store, route: &Route) -> Vec<&'static str> {
    static BUNDLED: LazyLock<Value> = LazyLock::new(|| {
        serde_json::from_str(include_str!("efforts.json")).expect("valid bundled efforts")
    });
    let cache = store.read("models.json", Value::Null).unwrap_or_default();
    if let Some(levels) =
        metadata::observed(store, route, &cache)["supported_reasoning_levels"].as_array()
    {
        let supported: Vec<_> = LEVELS
            .into_iter()
            .filter(|l| levels.iter().any(|v| v == *l))
            .collect();
        if !supported.is_empty() {
            return supported;
        }
    }
    let url = Url::parse(&route.base).ok();
    let host = url.as_ref().and_then(service_host).unwrap_or_default();
    let plain = route.model.split('@').next().unwrap_or_default();
    let bare = plain.rsplit('/').next().unwrap_or_default();
    for table in [&cache["efforts"], &*BUNDLED] {
        for service in SERVICES
            .iter()
            .filter_map(|(suffix, name)| {
                (host == *suffix || host.ends_with(&format!(".{suffix}"))).then_some(*name)
            })
            .chain([host])
        {
            for model in [
                route.model.as_str(),
                plain,
                bare,
                &format!("{plain}@default"),
            ] {
                if let Some(s) = table[service][model].as_str()
                    && s.split_whitespace().all(|m| LEVELS.contains(&m))
                {
                    return LEVELS
                        .into_iter()
                        .filter(|l| s.split_whitespace().any(|v| v == *l))
                        .collect();
                }
            }
        }
    }
    LEVELS[1..].to_vec()
}

pub(crate) fn effort_label<'a>(level: &'a str, offered: &[&str]) -> &'a str {
    match level {
        "none" => "off",
        "high" if offered == ["none", "high"] => "on",
        _ => level,
    }
}

pub(crate) fn fit(store: &Store, route: &mut Route) {
    let options = efforts(store, route);
    if options.contains(&route.effort.as_str()) {
        return;
    }
    let rank = |v: &str| LEVELS.iter().position(|s| *s == v).unwrap_or(3);
    if let Some(level) = options.into_iter().min_by_key(|v| {
        (
            *v == "none",
            rank(v).abs_diff(rank(&route.effort)),
            std::cmp::Reverse(rank(v)),
        )
    }) {
        route.effort = level.into();
    }
}

fn levels(options: &Value) -> Option<String> {
    let options = options.as_array()?;
    let mut found = BTreeSet::new();
    let mut known = options.is_empty();
    for opt in options {
        match field(opt, "type") {
            Some("effort") if opt["values"].is_array() => {
                known = true;
                found.extend(
                    opt["values"]
                        .as_array()?
                        .iter()
                        .filter_map(Value::as_str)
                        .filter(|v| LEVELS.contains(v)),
                );
            }
            Some("toggle") => {
                known = true;
                found.insert("none");
            }
            _ => (),
        }
    }
    if found.len() == 1 && found.contains("none") && options.iter().any(|o| o["type"] == "toggle") {
        found.insert("high");
    }
    known.then(|| {
        LEVELS
            .into_iter()
            .filter(|v| found.contains(v))
            .collect::<Vec<_>>()
            .join(" ")
    })
}

fn add_details(entry: &mut serde_json::Map<String, Value>, info: &Value) {
    if let Some(name) = field(info, "name") {
        entry.insert(
            "display_name".into(),
            json!(crate::history::single_line(name)),
        );
    }
    if let Some(rates) = catalog_prices(&info["cost"]) {
        entry.insert("pricing".into(), rates);
    }
}

fn catalog_prices(cost: &Value) -> Option<Value> {
    fn rates(cost: &Value) -> Option<Value> {
        let input = amount(&cost["input"])?;
        let output = amount(&cost["output"])?;
        let read = cost.get("cache_read").map_or(Some(0.0), amount)?;
        let write = cost.get("cache_write").map_or(Some(input), amount)?;
        Some(
            // Preserve the legacy rate table for other readers, but never
            // interpret an omitted cache price as evidence of a discount.
            json!({"input":input/1e6, "output":output/1e6, "cached_input":read/1e6,"cache_write":write/1e6,
                "read_published":cost.get("cache_read").is_some(),
                "write_published":cost.get("cache_write").is_some()}),
        )
    }
    let mut price = rates(cost)?;
    // A second breakpoint cannot be represented by the two-band meter.
    // Do not silently turn it into a flat price or guess from legacy aliases.
    if let Some(tiers) = cost.get("tiers") {
        let mut bands = tiers
            .as_array()?
            .iter()
            .filter(|t| t["tier"]["type"] == "context");
        if let Some(tier) = bands.next() {
            if bands.next().is_some() {
                return None;
            }
            price["long_above"] = json!(capabilities::limit(&tier["tier"]["size"])?);
            price["long"] = rates(tier)?;
        }
    }
    Some(price)
}

pub(crate) fn sync(
    store: &Store,
    settings: &Value,
    client: &Client,
    url: Option<String>,
) -> Result<()> {
    let target = url.as_deref().unwrap_or_else(|| {
        settings["model_catalog_url"]
            .as_str()
            .unwrap_or("https://models.dev/api.json")
    });
    if target.is_empty()
        || (url.is_none()
            && settings
                .get("model_catalog_url")
                .is_some_and(|v| v.is_null()))
    {
        ui_println!("Catalog sync disabled.");
        return Ok(());
    }
    let response = client
        .get(target)
        .timeout(Duration::from_secs(15))
        .send()
        .and_then(reqwest::blocking::Response::error_for_status)
        .map_err(reqwest::Error::without_url)?;
    let mut data = Vec::new();
    const MAX_BYTES: u64 = 64 * 1024 * 1024;
    response
        .take(MAX_BYTES + 1)
        .read_to_end(&mut data)
        .map_err(|_| anyhow::anyhow!("Could not read the model catalog"))?;
    ensure!(data.len() as u64 <= MAX_BYTES, "Catalog too large");
    let raw: Value = serde_json::from_slice(&data)?;
    let providers = raw.as_object().context("Expected provider catalog")?;
    let updates = capabilities::build(providers);
    let mut efforts = json!({});
    let mut profiles = json!({});
    let fetched = crate::auth::now() as u64;
    for (name, p) in providers {
        let Some(models) = p["models"].as_object() else {
            continue;
        };
        let api = field(p, "api").and_then(|s| Url::parse(s).ok());
        let service = api.as_ref().and_then(service_host).unwrap_or(name);
        for (slug, info) in models {
            if !info.is_object() || slug.is_empty() {
                continue;
            }
            if SERVICES.iter().any(|(_, id)| name == id) {
                let mut entry = metadata::catalog_fields(info);
                entry["observed_at"] = json!(fetched);
                entry["models_dev"] = json!(target == "https://models.dev/api.json");
                profiles[name][slug] = entry;
            }
            if let Some(mut offered) = levels(&info["reasoning_options"]) {
                if let Some(prev) = efforts[service][slug].as_str() {
                    offered = offered
                        .split_whitespace()
                        .filter(|e| prev.split_whitespace().any(|v| v == *e))
                        .collect::<Vec<_>>()
                        .join(" ");
                }
                efforts[service][slug] = json!(offered);
            }
        }
    }
    let count = updates.len();
    ensure!(
        count > 0 || efforts != json!({}),
        "No model metadata in catalog"
    );
    save_models(store, updates, Some((efforts, profiles)), None)?;
    ui_println!("Synced {count} models.");
    Ok(())
}

pub(crate) fn discovered_name(item: &Value) -> Option<String> {
    field(item, "display_name")
        .or_else(|| field(item, "name"))
        .map(crate::history::single_line)
}

/// Refresh service metadata without replacing pricing or catalog effort levels.
pub(crate) fn discovered(store: &Store, scope: &str, items: &[Value]) -> Result<()> {
    let mut updates = serde_json::Map::new();
    for item in items {
        let Some(id) = field(item, "slug")
            .or_else(|| field(item, "id"))
            .filter(|id| !id.chars().any(char::is_control))
        else {
            continue;
        };
        let entry = updates.entry(id).or_insert_with(|| json!({}));
        if let Value::Object(fields) = metadata::public_fields(item) {
            for (key, value) in fields {
                entry[key] = value;
            }
        }
    }
    save_models(store, updates, None, Some(scope))
}

fn save_models(
    store: &Store,
    updates: serde_json::Map<String, Value>,
    catalog: Option<(Value, Value)>,
    scope: Option<&str>,
) -> Result<()> {
    let _lock = store.lock("config.lock")?;
    let mut cache = store.read("models.json", json!({}))?;
    ensure!(cache.is_object(), "Invalid model cache");
    if !cache["models"].is_object() {
        cache["models"] = json!({});
    }
    let now = crate::auth::now() as u64;
    let mut updates = updates;
    if let Some(scope) = scope {
        for entry in updates.values_mut() {
            entry["observed_at"] = json!(now);
        }
        if !cache["discovery"].is_object() {
            cache["discovery"] = json!({});
        }
        cache["discovery"][scope] = json!({"fetched":now,"models":updates});
    }
    // Keep the legacy catalog projection for existing readers. A provenance
    // marker prevents other connections from consuming its discovered limits.
    if !cache["discovered_ids"].is_object() {
        cache["discovered_ids"] = json!({});
    }
    if !cache["price_times"].is_object() {
        cache["price_times"] = json!({});
    }
    for (slug, mut entry) in updates {
        if entry.get("pricing").is_some() {
            cache["price_times"][&slug] = json!(now);
        }
        if scope.is_some() {
            if entry["context_window"].is_number() {
                cache["discovered_ids"][&slug] = json!(true);
            }
            if let Some(obj) = entry.as_object_mut() {
                obj.retain(|key, _| {
                    matches!(
                        key.as_str(),
                        "display_name" | "context_window" | "visibility" | "input_modalities"
                    )
                });
            }
        } else if entry["context_window"].is_number() {
            cache["discovered_ids"][&slug] = json!(false);
        }
        let dest = &mut cache["models"][slug];
        if !dest.is_object() {
            *dest = json!({});
        }
        let prev = dest.as_object_mut().context("Invalid model cache")?;
        let Value::Object(fields) = entry else {
            anyhow::bail!("Invalid model metadata");
        };
        for (name, value) in fields {
            // Missing means unreported. An explicit null marks a conflict.
            if value.is_null() {
                prev.remove(&name);
            } else {
                prev.insert(name, value);
            }
        }
    }
    cache["fetched"] = json!(crate::auth::now());
    if let Some((efforts, profiles)) = catalog {
        cache["profiles"] = profiles;
        if efforts != json!({}) {
            cache["efforts"] = efforts;
        }
        cache["catalog_synced"] = cache["fetched"].clone();
    }
    store.write("models.json", &serde_json::to_vec(&cache)?)
}

/// Apply the reasoning controls supported by a chat-completions service.
pub(crate) fn chat_reasoning(route: &Route, body: &mut Value) {
    let url = Url::parse(&route.base).ok();
    let host = url.as_ref().and_then(service_host).unwrap_or_default();
    let model = crate::chat::slug(route);
    let starts = |prefixes: &[&str]| prefixes.iter().any(|p| model.starts_with(p));
    let at = |domains: &[&str]| {
        domains
            .iter()
            .any(|d| host == *d || host.ends_with(&format!(".{d}")))
    };
    let effort = route.effort.as_str();
    if effort.is_empty() {
        return;
    }
    let off = matches!(effort, "none" | "off");
    let mut sent = effort;
    let toggle = if off { "disabled" } else { "enabled" };
    let use_effort = if at(&["openrouter.ai"]) {
        body["reasoning"] = json!({"effort":if off {"none"} else {effort}});
        false
    } else if at(&["mistral.ai"]) && starts(&["deepseek-v4"]) {
        if off {
            sent = "none";
        }
        true
    } else if at(&["deepseek.com"])
        || starts(&["deepseek-reasoner", "deepseek-v3.2", "deepseek-v4"])
    {
        body["thinking"] = json!({"type":toggle});
        !off && starts(&["deepseek-v4", "deepseek-flash"])
    } else if at(&["moonshot.ai", "moonshot.cn", "kimi.ai", "kimi.com"])
        || starts(&["kimi-k2", "kimi-k3"])
    {
        if starts(&["kimi-k2.7"]) {
            body["thinking"] = json!({"type":"enabled"});
        }
        if starts(&["kimi-k2.5", "kimi-k2.6"]) {
            body["thinking"] = json!({"type":toggle});
        }
        !off && starts(&["kimi-k3"])
    } else if at(&["bigmodel.cn", "z.ai"]) || starts(&["glm-4.5", "glm-4.6", "glm-4.7", "glm-5"]) {
        let always = starts(&[
            "glm-5.3", "glm-5.4", "glm-5.5", "glm-5.6", "glm-5.7", "glm-5.8", "glm-5.9", "glm-6",
            "glm-7", "glm-8", "glm-9",
        ]);
        body["thinking"] = json!({"type":if always{"enabled"}else{toggle}});
        !off && (always || starts(&["glm-5.2"]))
    } else if at(&["minimax.io", "minimax.cn", "minimaxi.com"])
        || starts(&["minimax-m2", "minimax-m3"])
    {
        if starts(&["minimax-m3"]) && !starts(&["minimax-m3.1"]) {
            body["thinking"] = json!({"type":if off{"disabled"}else{"adaptive"}});
        }
        (!off && starts(&["minimax-m3.1"]))
            || (model == "minimax-m4"
                && matches!(
                    host,
                    "api.minimax.io" | "api.minimax.cn" | "api.minimaxi.com"
                )
                && matches!(effort, "low" | "medium" | "high" | "xhigh" | "max"))
    } else if at(&["aliyuncs.com", "qwencloud.com"]) {
        body["enable_thinking"] = json!(!off);
        !off && starts(&["qwen3.8", "qwen4"])
    } else if at(&["mistral.ai"])
        || starts(&["mistral-large-4", "mistral-medium-26", "mistral-medium-3"])
    {
        if off {
            sent = "none";
        }
        starts(&["mistral-medium-26", "mistral-medium-3"]) || (!off && starts(&["mistral-large-4"]))
    } else if at(&["groq.com"]) && starts(&["gpt-oss", "qwen3"]) {
        if off {
            sent = "none";
        }
        !off || starts(&["qwen3"])
    } else if at(&["generativelanguage.googleapis.com"]) {
        !off
    } else {
        starts(&[
            "gemini-2.5",
            "gemini-3",
            "gemini-4",
            "o1",
            "o3",
            "o4",
            "gpt-5",
            "gpt-6",
            "grok-3-mini",
            "grok-4",
            "qwen3",
            "qwen4",
        ])
    };
    if use_effort {
        body["reasoning_effort"] = json!(sent);
    }
}
