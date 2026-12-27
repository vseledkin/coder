//! Provider observations and reviewed limits. Persist only public model fields.

// Rust guideline compliant 2026-08-12

use super::{
    capabilities::{limit, modalities},
    discovered_name,
};
use crate::{
    auth::{Store, field},
    config::Route,
    transport,
};
use serde_json::{Value, json};
use std::sync::LazyLock;

pub(crate) static OPENAI: LazyLock<Value> = LazyLock::new(|| {
    serde_json::from_str(include_str!("openai.json")).expect("valid reviewed OpenAI profiles")
});

/// Do not copy model instructions, service payloads or credential fields.
pub(crate) fn public_fields(item: &Value) -> Value {
    let mut info = json!({});
    if let Some(name) = discovered_name(item) {
        info["display_name"] = json!(name);
    }
    if let Some(window) = [
        &item["context_window"],
        &item["context_length"],
        &item["max_model_len"],
        &item["top_provider"]["context_length"],
        &item["max_input_tokens"],
        &item["input_token_limit"],
    ]
    .into_iter()
    .find_map(limit)
    {
        info["context_window"] = json!(window);
    }
    for key in [
        "max_context_window",
        "max_input_tokens",
        "max_output_tokens",
        "auto_compact_token_limit",
    ] {
        if let Some(n) = limit(&item[key]) {
            info[key] = json!(n);
        }
    }
    if let Some(n) = limit(&item["effective_context_window_percent"]).filter(|n| *n <= 100) {
        info["effective_context_window_percent"] = json!(n);
    }
    if let Some(values) = modalities(&item["input_modalities"]) {
        info["input_modalities"] = json!(values);
    }
    for key in [
        "visibility",
        "default_reasoning_level",
        "default_verbosity",
        "description",
    ] {
        if let Some(s) = field(item, key) {
            info[key] = json!(crate::history::single_line(s));
        }
    }
    if let Some(levels) = item["supported_reasoning_levels"].as_array() {
        info["supported_reasoning_levels"] = json!(super::effort::advertised(levels));
    }
    for key in ["additional_speed_tiers", "output_modalities"] {
        if let Some(xs) = item[key].as_array() {
            let values: Vec<_> = xs
                .iter()
                .filter_map(|v| v.as_str().or_else(|| field(v, "effort")))
                .filter(|s| !s.is_empty() && s.len() <= 64 && !s.chars().any(char::is_control))
                .collect();
            if !values.is_empty() {
                info[key] = json!(values);
            }
        }
    }
    for key in [
        "reasoning",
        "supports_image_detail_original",
        "supports_reasoning_effort_updates",
        "supports_search_tool",
        "support_verbosity",
        "supported_in_api",
    ] {
        if let Some(b) = item[key].as_bool() {
            info[key] = json!(b);
        }
    }
    info
}

pub(crate) fn observed<'a>(store: &Store, route: &Route, cache: &'a Value) -> &'a Value {
    if !cache["discovery"].is_object() {
        return &Value::Null;
    }
    &cache["discovery"][transport::model_scope(store, route)]["models"][&route.model]
}

/// Resolve the full window separately from the usable input budget. Provider
/// headroom and Coder's own reserve overlap, so apply the stricter cap once.
#[derive(Default)]
pub(crate) struct Profile {
    pub fields: Value,
    pub limit_source: Option<super::trust::Evidence<u64>>,
    pub price_stale: bool,
    pub source: &'static str,
    pub maximum: Option<u64>,
    pub selected: Option<u64>,
    pub input_limit: Option<u64>,
    pub reviewed: bool,
    pub plan: bool,
    pub reference: bool,
    pub price_source: &'static str,
    pub price_time: Option<u64>,
}

/// Resolve limits and prices at the same instant, including at expiry boundaries.
pub(crate) struct Snapshot<'a> {
    pub cache: &'a Value,
    pub now: u64,
}

impl Profile {
    pub(crate) fn resolve(
        store: &Store,
        route: Option<&Route>,
        settings: &Value,
        snapshot: Snapshot<'_>,
        model: &str,
        base: &str,
        bundled: &Value,
    ) -> Self {
        let Snapshot { cache, now } = snapshot;
        let codex = route.is_some_and(|r| r.mode == "codex");
        let plan = codex
            || route.is_some_and(|r| {
                r.mode == "chatgpt"
                    || (r.mode == "auto" && r.own() && transport::uses_plan(store, r))
            });
        let direct = route.is_some_and(|r| {
            r.base == crate::auth::RESOURCE
                && r.gateway.is_null()
                && matches!(
                    r.provider.as_str(),
                    crate::config::RESPONSES | crate::config::CHAT
                )
        }) && !plan;
        let api = &OPENAI[model];
        let reviewed = (direct || plan) && api.is_object();
        let documented = if codex {
            &api["codex"]
        } else if direct {
            api
        } else {
            &Value::Null
        };
        let observation = route.map_or(&Value::Null, |r| observed(store, r, cache));
        let index = if plan {
            &Value::Null
        } else {
            indexed(route, cache, model)
        };
        let provider_at = observation["observed_at"].as_u64().unwrap_or_default();
        let checked = api["verified_at"].as_u64().unwrap_or_default();
        let indexed_at = index["observed_at"].as_u64().unwrap_or_default();
        let capacity =
            |v: &Value| limit(&v["max_context_window"]).or_else(|| limit(&v["context_window"]));
        // Codex context_window is a default, never evidence against a
        // separately documented maximum.
        let live_capacity = if codex && limit(&documented["max_context_window"]).is_some() {
            limit(&observation["max_context_window"])
        } else {
            capacity(observation)
        };
        let limit_source = super::trust::pick(
            now,
            live_capacity.map(|n| (n, provider_at)),
            capacity(documented).map(|n| (n, checked)),
            capacity(index).map(|n| (n, indexed_at)),
            None,
        );
        let maximum = limit_source.map(|e| e.value);
        let mut fields = json!({});
        // Select each field separately. A missing API value cannot erase
        // documented limits or fill an account field from another service.
        for key in [
            "context_window",
            "max_context_window",
            "max_input_tokens",
            "max_output_tokens",
            "effective_context_window_percent",
            "auto_compact_token_limit",
            "display_name",
            "description",
            "visibility",
            "input_modalities",
            "output_modalities",
            "supported_reasoning_levels",
            "additional_speed_tiers",
            "default_reasoning_level",
            "default_verbosity",
            "reasoning",
            "supports_image_detail_original",
            "supports_reasoning_effort_updates",
            "supports_search_tool",
            "support_verbosity",
            "supported_in_api",
        ] {
            if let Some(best) = super::trust::pick(
                now,
                observation.get(key).map(|v| (v, provider_at)),
                documented.get(key).map(|v| (v, checked)),
                index.get(key).map(|v| (v, indexed_at)),
                None,
            ) {
                fields[key] = best.value.clone();
            }
        }
        if let (Some(default), Some(cap)) = (limit(&fields["context_window"]), maximum)
            && default > cap
        {
            fields["context_window"] = Value::Null;
        }
        if (1..=now).contains(&provider_at) {
            fields["observed_at"] = json!(provider_at);
        }
        if (1..=now).contains(&indexed_at) {
            fields["indexed_at"] = json!(indexed_at);
            fields["last_updated"] = index["last_updated"].clone();
        }
        let generic = if codex || cache["discovered_ids"][model] == true {
            &Value::Null
        } else {
            &cache["models"][model]["context_window"]
        };
        let configured = settings["context_window"].as_u64().filter(|n| *n > 0);
        let (selected, source) = if configured.is_some() {
            (configured, "session setting")
        } else if settings["benchmark"] == true {
            (None, "benchmark")
        } else if let Some(best) = limit_source {
            (maximum, best.source.label())
        } else {
            (
                super::window(model, base, generic, bundled),
                if limit(generic).is_some() {
                    "catalog cache"
                } else {
                    "offline catalog"
                },
            )
        };
        let input_limit = selected.map(|window| {
            let percent = limit(&fields["effective_context_window_percent"])
                .filter(|n| *n <= 100)
                .unwrap_or(100);
            let usable = (window.saturating_mul(percent) / 100).max(1);
            limit(&fields["max_input_tokens"])
                .unwrap_or(window)
                .min(usable)
        });
        Self {
            fields,
            limit_source,
            source,
            maximum,
            selected,
            input_limit,
            reviewed,
            plan,
            reference: plan || route.is_some_and(|r| !direct && !r.own()),
            ..Self::default()
        }
    }
}

pub(super) fn catalog_fields(info: &Value) -> Value {
    let mut entry = serde_json::Map::new();
    super::add_details(&mut entry, info);
    let mut fields = Value::Object(entry);
    for (key, target) in [
        ("context", "context_window"),
        ("input", "max_input_tokens"),
        ("output", "max_output_tokens"),
    ] {
        if let Some(n) = limit(&info["limit"][key]) {
            fields[target] = json!(n);
        }
    }
    for key in ["input", "output"] {
        if let Some(values) = modalities(&info["modalities"][key]) {
            fields[format!("{key}_modalities")] = json!(values);
        }
    }
    if let Some(enabled) = info["reasoning"].as_bool() {
        fields["reasoning"] = json!(enabled);
    }
    if let Some(updated) = field(info, "last_updated")
        .and_then(|s| chrono::NaiveDate::parse_from_str(s, "%Y-%m-%d").ok())
    {
        fields["last_updated"] = json!(updated.to_string());
    }
    fields
}

// Match the service and exact deployment ID. Identical bare names on other
// hosts are not evidence for this connection.
pub(crate) fn indexed<'a>(route: Option<&Route>, cache: &'a Value, model: &str) -> &'a Value {
    let Some(url) = route.and_then(|r| reqwest::Url::parse(&r.base).ok()) else {
        return &Value::Null;
    };
    let Some(host) = super::service_host(&url) else {
        return &Value::Null;
    };
    for (suffix, service) in super::SERVICES {
        if host == *suffix || host.ends_with(&format!(".{suffix}")) {
            let entry = &cache["profiles"][*service][model];
            if entry.is_object() {
                return entry;
            }
        }
    }
    &Value::Null
}
