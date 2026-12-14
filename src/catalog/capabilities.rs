//! Resolve offline model limits and merge capability data from the catalog.

// Rust guideline compliant 2026-08-12

use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::LazyLock,
};

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub(super) struct Capabilities {
    #[serde(skip_serializing_if = "Option::is_none")]
    context_window: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    max_output_tokens: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    reasoning: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    input_modalities: Option<BTreeSet<String>>,
}

pub(super) static BUNDLED: LazyLock<BTreeMap<String, Capabilities>> = LazyLock::new(|| {
    serde_json::from_str(include_str!("../capabilities.json"))
        .expect("valid bundled model capabilities")
});

pub(super) fn limit(value: &Value) -> Option<u64> {
    value.as_u64().filter(|n| (1..=100_000_000).contains(n))
}

pub(super) fn modalities(value: &Value) -> Option<BTreeSet<String>> {
    let inputs = value.as_array().filter(|v| !v.is_empty())?;
    inputs
        .iter()
        .map(|v| v.as_str().filter(|s| !s.is_empty()).map(str::to_owned))
        .collect()
}

/// A direct provider discovery applies to the exact ID. The local model
/// table records fixed windows which supersede generic catalog suggestions.
pub(crate) fn window(model: &str, base: &str, cache: &Value, fixed: &Value) -> Option<u64> {
    limit(&cache["models"][model]["context_window"])
        .or_else(|| limit(&fixed["context_window"]))
        .or_else(|| BUNDLED.get(model)?.context_window)
        .or_else(|| BUNDLED.get(base)?.context_window)
}

impl Capabilities {
    fn read(info: &Value) -> Self {
        let context_window = limit(&info["limit"]["context"]);
        let max_output_tokens = limit(&info["limit"]["output"]);
        let reasoning = info["reasoning"].as_bool();
        let input_modalities = modalities(&info["modalities"]["input"]);
        Self {
            context_window,
            max_output_tokens,
            reasoning,
            input_modalities,
        }
    }

    fn merge(&mut self, other: &Self) {
        if let Some(n) = other.context_window {
            self.context_window = Some(n.min(self.context_window.unwrap_or(n)));
        }
        if let Some(n) = other.max_output_tokens {
            self.max_output_tokens = Some(n.min(self.max_output_tokens.unwrap_or(n)));
        }
        if let Some(enabled) = other.reasoning {
            self.reasoning = Some(enabled && self.reasoning != Some(false));
        }
        if let Some(inputs) = &other.input_modalities {
            match &mut self.input_modalities {
                Some(existing) => existing.retain(|m| inputs.contains(m)),
                None => self.input_modalities = Some(inputs.clone()),
            }
        }
    }
}

// Pick exact IDs before generating any aliases. Otherwise a later
// "vendor/model" can silently replace the pricing of "model".
#[derive(Default, Serialize)]
struct Entry {
    #[serde(flatten)]
    capabilities: Capabilities,
    #[serde(flatten)]
    details: serde_json::Map<String, Value>,
}

impl Entry {
    fn read(info: &Value) -> Option<Self> {
        let capabilities = Capabilities::read(info);
        let mut details = serde_json::Map::new();
        super::add_details(&mut details, info);
        if details.is_empty()
            && capabilities.context_window.is_none()
            && capabilities.max_output_tokens.is_none()
            && capabilities.reasoning.is_none()
            && capabilities.input_modalities.is_none()
        {
            return None;
        }
        Some(Self {
            capabilities,
            details,
        })
    }

    fn merge(&mut self, other: &Self) {
        self.capabilities.merge(&other.capabilities);
        // A shared identifier has no reliable price or name if its
        // sources disagree. Clear any stale value from earlier syncs.
        for (key, value) in &other.details {
            let current = self.details.entry(key).or_insert_with(|| value.clone());
            if current != value {
                *current = Value::Null;
            }
        }
    }
}

/// Keep the intersection across hosts, including when the intersection
/// becomes empty. Only a real capability entry can shadow a bare alias.
pub(super) fn build(providers: &serde_json::Map<String, Value>) -> serde_json::Map<String, Value> {
    let mut exact: BTreeMap<&str, Entry> = BTreeMap::new();
    for models in providers.values().filter_map(|p| p["models"].as_object()) {
        for (name, info) in models {
            if !name.is_empty()
                && let Some(entry) = Entry::read(info)
            {
                exact.entry(name).or_default().merge(&entry);
            }
        }
    }
    let mut aliases: BTreeMap<&str, Entry> = BTreeMap::new();
    for (name, entry) in &exact {
        if let Some((_, bare)) = name.rsplit_once('/')
            && !bare.is_empty()
            && !exact.contains_key(bare)
        {
            aliases.entry(bare).or_default().merge(entry);
        }
    }
    exact
        .into_iter()
        .chain(aliases)
        .map(|(name, entry)| {
            let mut value = json!(entry);
            if entry
                .capabilities
                .input_modalities
                .as_ref()
                .is_some_and(BTreeSet::is_empty)
            {
                // A newly empty intersection invalidates a previous suggestion.
                value["input_modalities"] = Value::Null;
            }
            (name.to_owned(), value)
        })
        .collect()
}
