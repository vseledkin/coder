//! Normalize provider usage and track one task's token and cost totals.

// Rust guideline compliant 2026-08-12

use crate::auth::Store;
use serde_json::{Value, json};
use std::time::Instant;

pub struct Meter {
    start: Instant,
    elapsed: f64,
    window: Option<u64>,
    pricing: Value,
    turn: u32,
    calls: u64,
    context: Option<u64>,
    input: u64,
    cached: u64,
    written: u64,
    output: u64,
    reasoning: u64,
    cost: Option<f64>,
    complete: bool,
}

fn per_token(rates: &Value) -> Option<[f64; 4]> {
    if let Some(array) = rates["per_million"].as_array() {
        let numbers: [f64; 4] = serde_json::from_value(Value::Array(array.clone())).ok()?;
        return Some(numbers.map(|n| n / 1_000_000.0));
    }
    let input = rates["input"].as_f64()?;
    Some([
        input,
        rates["cached_input"].as_f64().unwrap_or_default(),
        rates["cache_write"].as_f64().unwrap_or(input),
        rates["output"].as_f64()?,
    ])
}

fn estimate(
    pricing: &Value,
    input: u64,
    cached: u64,
    written: u64,
    extended: u64,
    output: u64,
) -> Option<f64> {
    let long = input > pricing["long_above"].as_u64().unwrap_or(272_000);
    let rates = if long && pricing["long"].is_array() {
        json!({"per_million":pricing["long"]})
    } else if long && pricing["long"].is_object() {
        pricing["long"].clone()
    } else {
        pricing.clone()
    };
    let [plain, read, write, out] = per_token(&rates)?;
    // OpenAI reports 12-hour writes as a subset of writes, at twice the 30-minute rate.
    let extended_rate = rates["cache_write_12h"].as_f64().unwrap_or(2.0 * write);
    Some(
        input.checked_sub(cached)?.checked_sub(written)? as f64 * plain
            + cached as f64 * read
            + written.checked_sub(extended)? as f64 * write
            + extended as f64 * extended_rate
            + output as f64 * out,
    )
}

impl Meter {
    pub fn new(store: &Store, model: &str, settings: &Value) -> Self {
        let catalog: Value = serde_json::from_str(include_str!("models.json"))
            .expect("bundled model metadata must be JSON");
        let cache: Value = store.read("models.json", Value::Null).unwrap_or_default();
        let slug = model
            .rsplit('/')
            .next()
            .unwrap_or(model)
            .split('@')
            .next()
            .unwrap_or(model)
            .to_ascii_lowercase();
        let base = catalog
            .as_object()
            .expect("model catalog must be an object")
            .keys()
            .filter(|name| slug == **name || slug.ends_with(&format!("-{name}")))
            .max_by_key(|s| s.len())
            .unwrap_or(&slug);
        let cached = cache["models"].get(model).unwrap_or(&cache["models"][base]);
        let window = [
            &settings["context_window"],
            &cached["context_window"],
            &catalog[base]["context_window"],
        ]
        .into_iter()
        .find_map(Value::as_u64)
        .filter(|n| *n > 0);
        let pricing = [
            &settings["pricing_per_token"],
            &cached["pricing"],
            &catalog[base],
        ]
        .into_iter()
        .find(|v| v.is_object())
        .cloned()
        .unwrap_or_default();
        Self {
            start: Instant::now(),
            elapsed: 0.0,
            window,
            pricing,
            turn: 0,
            calls: 0,
            context: None,
            input: 0,
            cached: 0,
            written: 0,
            output: 0,
            reasoning: 0,
            cost: Some(0.0),
            complete: true,
        }
    }

    pub fn resume(&mut self, meta: &Value) {
        let count = |key: &str| meta[key].as_u64().unwrap_or_default();
        self.turn = u32::try_from(count("turn")).unwrap_or_default();
        self.calls = meta["model_calls"].as_u64().unwrap_or(self.turn.into());
        self.context = meta["last_context_tokens"].as_u64();
        self.input = count("input_tokens");
        self.output = count("output_tokens");
        self.cached = count("cached_tokens");
        self.written = count("cache_write_tokens");
        self.reasoning = count("reasoning_tokens");
        self.cost = meta["cost_usd"]
            .as_f64()
            .filter(|_| meta["cost_known"] != false);
        self.complete = meta["usage_complete"] != false;
        self.elapsed = meta["elapsed_s"].as_f64().unwrap_or_default();
    }

    pub fn record(&mut self, u: &Value, summary: bool) {
        self.calls += 1;
        if !summary {
            self.turn += 1;
        }
        let details = &u["input_tokens_details"];
        let chat = &u["prompt_tokens_details"];
        let cached = [
            &details["cached_tokens"],
            &chat["cached_tokens"],
            &u["prompt_cache_hit_tokens"],
            &u["cache_read_input_tokens"],
        ]
        .into_iter()
        .find_map(Value::as_u64)
        .unwrap_or_default();
        let written = [
            &details["cache_write_tokens"],
            &chat["cache_write_tokens"],
            &u["cache_creation_input_tokens"],
        ]
        .into_iter()
        .find_map(Value::as_u64)
        .unwrap_or_default();
        // Anthropic reports only uncached input in input_tokens.
        let input = u["input_tokens"]
            .as_u64()
            .or_else(|| u["prompt_tokens"].as_u64())
            .map(|n| {
                n.saturating_add(u["cache_read_input_tokens"].as_u64().unwrap_or_default())
                    .saturating_add(
                        u["cache_creation_input_tokens"]
                            .as_u64()
                            .unwrap_or_default(),
                    )
            });
        let output = u["output_tokens"]
            .as_u64()
            .or_else(|| u["completion_tokens"].as_u64());
        if !summary {
            self.context = input;
        }
        self.complete &= input.is_some() && output.is_some();
        self.input = self.input.saturating_add(input.unwrap_or_default());
        self.output = self.output.saturating_add(output.unwrap_or_default());
        self.cached = self.cached.saturating_add(cached);
        self.written = self.written.saturating_add(written);
        self.reasoning = self.reasoning.saturating_add(
            u["output_tokens_details"]["reasoning_tokens"]
                .as_u64()
                .or_else(|| u["completion_tokens_details"]["reasoning_tokens"].as_u64())
                .unwrap_or_default(),
        );
        let extended = details["cache_write_tokens_details"]["ttl_12h_tokens"]
            .as_u64()
            .unwrap_or_default();
        let cost = u["cost_usd"]
            .as_f64()
            .or_else(|| u["cost"].as_f64())
            .or_else(|| estimate(&self.pricing, input?, cached, written, extended, output?));
        self.cost = self.cost.zip(cost).map(|(prev, delta)| prev + delta);
    }

    pub fn line(&self) -> String {
        let window = self.window.map(|n| format!(" / {n}")).unwrap_or_default();
        let context = self
            .context
            .map(|n| n.to_string())
            .unwrap_or_else(|| "unknown".into());
        let cost = self
            .cost
            .map(|n| format!("${n:.2}"))
            .unwrap_or_else(|| "cost unknown".into());
        let totals = if self.complete {
            format!(
                "total in {} (cached {}) out {}",
                self.input, self.cached, self.output
            )
        } else {
            "total tokens unknown".into()
        };
        format!(
            "[harness] turn {} | context {context}{window} tokens | {totals} | {cost} | {:.1} min elapsed",
            self.turn,
            (self.elapsed + self.start.elapsed().as_secs_f64()) / 60.0
        )
    }

    pub fn meta(&self) -> Value {
        json!({"turn":self.turn,"model_calls":self.calls,"last_context_tokens":self.context,"context_window":self.window,
            "input_tokens":self.input,"output_tokens":self.output,"cached_tokens":self.cached,"cache_write_tokens":self.written,
            "reasoning_tokens":self.reasoning,"cost_known":self.cost.is_some(),"cost_usd":self.cost,
            "usage_complete":self.complete,"elapsed_s":self.elapsed+self.start.elapsed().as_secs_f64()})
    }
}
