//! Synchronize model capabilities and resolve reasoning options by service.

// Rust guideline compliant 2026-08-12

mod capabilities;
#[cfg(test)]
mod tests;
pub(crate) use capabilities::window;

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

fn add_details(entry: &mut Value, info: &Value) {
    if let Some(name) = field(info, "name") {
        entry["display_name"] = json!(crate::history::single_line(name));
    }
    let cost = &info["cost"];
    if let (Some(input), Some(output)) = (amount(&cost["input"]), amount(&cost["output"]))
        && let Some(read) = cost.get("cache_read").map_or(Some(0.0), amount)
        && let Some(write) = cost.get("cache_write").map_or(Some(input), amount)
    {
        entry["pricing"] = json!({
            "input":input/1e6, "output":output/1e6,
            "cached_input":read/1e6, "cache_write":write/1e6
        });
    }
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
    let mut updates = capabilities::build(providers);
    let mut efforts = json!({});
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
            let mut details = json!({});
            add_details(&mut details, info);
            let details = details.as_object().expect("model details are an object");
            if !details.is_empty() {
                for id in [
                    Some(slug.as_str()),
                    slug.rsplit_once('/').map(|(_, bare)| bare),
                ]
                .into_iter()
                .flatten()
                .filter(|id| !id.is_empty())
                {
                    updates
                        .entry(id)
                        .or_insert(json!({}))
                        .as_object_mut()
                        .expect("catalog entries are objects")
                        .extend(details.clone());
                }
            }
        }
    }
    let count = updates.len();
    ensure!(
        count > 0 || efforts != json!({}),
        "No model metadata in catalog"
    );
    save_models(store, updates, Some(efforts))?;
    ui_println!("Synced {count} models.");
    Ok(())
}

pub(crate) fn discovered_name(item: &Value) -> Option<String> {
    field(item, "display_name")
        .or_else(|| field(item, "name"))
        .map(crate::history::single_line)
}

/// Refresh service metadata without replacing pricing or catalog effort levels.
pub(crate) fn discovered(store: &Store, items: &[Value]) -> Result<()> {
    let mut updates = serde_json::Map::new();
    for item in items {
        let Some(id) = field(item, "slug")
            .or_else(|| field(item, "id"))
            .filter(|id| !id.chars().any(char::is_control))
        else {
            continue;
        };
        let mut entry = json!({});
        if let Some(name) = discovered_name(item) {
            entry["display_name"] = json!(name);
        }
        if let Some(window) = [
            &item["context_window"],
            &item["context_length"],
            &item["max_input_tokens"],
            &item["max_model_len"],
            &item["input_token_limit"],
            &item["top_provider"]["context_length"],
        ]
        .into_iter()
        .filter_map(Value::as_u64)
        .find(|n| (1..=100_000_000).contains(n))
        {
            entry["context_window"] = json!(window);
        }
        if let Some(visibility) = field(item, "visibility") {
            entry["visibility"] = json!(visibility);
        }
        if let Some(inputs) = capabilities::modalities(&item["input_modalities"]) {
            entry["input_modalities"] = json!(inputs);
        }
        updates.insert(id.to_owned(), entry);
    }
    if !updates.is_empty() {
        save_models(store, updates, None)?;
    }
    Ok(())
}

fn save_models(
    store: &Store,
    updates: serde_json::Map<String, Value>,
    efforts: Option<Value>,
) -> Result<()> {
    let _lock = store.lock("config.lock")?;
    let mut cache = store.read("models.json", json!({}))?;
    ensure!(cache.is_object(), "Invalid model cache");
    if !cache["models"].is_object() {
        cache["models"] = json!({});
    }
    for (slug, entry) in updates {
        let dest = &mut cache["models"][slug];
        if let (Some(prev), Value::Object(m)) = (dest.as_object_mut(), &entry) {
            prev.extend(m.clone());
        } else {
            *dest = entry;
        }
    }
    cache["fetched"] = json!(crate::auth::now());
    if let Some(efforts) = efforts {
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
