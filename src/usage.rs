//! Normalize provider usage and track one task's token and cost totals.

// Rust guideline compliant 2026-08-12

use crate::{auth::Store, history::grouped};
use serde_json::{Value, json};
use std::time::Instant;

pub struct Meter {
    timing: crate::transport::Timing,
    last_latency_s: f64,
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
    cost: f64,
    cost_known: bool,
    complete: bool,
}

/// Label plan usage with the equivalent cost at API prices.
pub(crate) fn display_cost(usd: f64, plan: bool) -> String {
    if plan {
        format!("≈${usd:.2} at API prices")
    } else {
        format!("${usd:.2}")
    }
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

pub(crate) fn estimate(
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

/// Anthropic reports cache hits and writes separately from uncached input.
pub(crate) fn context_input(u: &Value) -> Option<u64> {
    u["input_tokens"]
        .as_u64()
        .or_else(|| u["prompt_tokens"].as_u64())
        .map(|n| {
            n.saturating_add(u["cache_read_input_tokens"].as_u64().unwrap_or_default())
                .saturating_add(
                    u["cache_creation_input_tokens"]
                        .as_u64()
                        .unwrap_or_default(),
                )
        })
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
        let window = if settings["benchmark"] == true {
            settings["context_window"].as_u64()
        } else {
            window
        };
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
            timing: Default::default(),
            last_latency_s: 0.0,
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
            cost: 0.0,
            cost_known: true,
            complete: true,
        }
    }

    pub(crate) fn model_pricing(store: &Store, model: &str) -> Value {
        Self::new(store, model, &Value::Null).pricing
    }

    pub fn resume(&mut self, meta: &Value) {
        let count = |key: &str| meta[key].as_u64().unwrap_or_default();
        self.turn = u32::try_from(count("turn")).unwrap_or_default();
        self.calls = meta["model_calls"].as_u64().unwrap_or(self.turn.into());
        self.timing.auth = match meta["auth"].as_str() {
            Some("chatgpt") => Some("chatgpt"),
            Some("api_key") => Some("api_key"),
            Some("google") => Some("google"),
            Some("copilot") => Some("copilot"),
            Some("none") => Some("none"),
            _ => None,
        };
        self.timing.throttle_waits = count("throttle_waits");
        self.timing.throttle_wait_s = meta["throttle_wait_s"].as_f64().unwrap_or_default();
        self.timing.latency_s = meta["model_latency_s"].as_f64().unwrap_or_default();
        self.context = meta["last_context_tokens"].as_u64();
        self.input = count("input_tokens");
        self.output = count("output_tokens");
        self.cached = count("cached_tokens");
        self.written = count("cache_write_tokens");
        self.reasoning = count("reasoning_tokens");
        self.cost = meta["cost_usd"].as_f64().unwrap_or_default();
        self.cost_known =
            meta["cost_known"] != false && (self.calls == 0 || meta["cost_usd"].is_number());
        self.complete = meta["usage_complete"] != false;
        self.elapsed = meta["elapsed_s"].as_f64().unwrap_or_default();
    }

    pub(crate) fn observe(&mut self, timing: crate::transport::Timing) {
        self.timing.auth = timing.auth.or(self.timing.auth);
        self.timing.throttle_waits = self
            .timing
            .throttle_waits
            .saturating_add(timing.throttle_waits);
        self.timing.throttle_wait_s += timing.throttle_wait_s;
        self.last_latency_s = timing.latency_s;
    }

    pub(crate) fn account_latency(&mut self) -> f64 {
        let latency = std::mem::take(&mut self.last_latency_s);
        self.timing.latency_s += latency;
        latency
    }

    pub fn record(&mut self, u: &Value, summary: bool) -> Option<f64> {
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
        let input = context_input(u);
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
        // An unpriced call prevents enforcing a cap but must not erase the
        // amounts reported for earlier or later calls, including after resume.
        self.cost_known &= cost.is_some();
        self.cost += cost.unwrap_or_default();
        cost
    }

    pub(crate) fn known_cost(&self) -> Option<f64> {
        self.cost_known.then_some(self.cost)
    }

    pub(crate) fn plan_pricing(&self) -> bool {
        self.timing.auth == Some("chatgpt")
    }

    pub(crate) fn context(&self) -> Option<u64> {
        self.context
    }

    pub(crate) fn calls(&self) -> u64 {
        self.calls
    }

    pub(crate) fn context_warning(&self) -> Option<String> {
        let used = self.context?;
        let window = self.window.filter(|&n| n > 0)?;
        let pct = 100.0 * used as f64 / window as f64;
        (pct >= 85.0).then(|| format!(
            "The context is {pct:.0}% full. The model can trim its transcript. Use /context to edit it yourself."
        ))
    }

    pub(crate) fn context_status(&self, estimate: Option<u64>) -> String {
        let Some(used) = estimate.or(self.context) else {
            return "unknown".into();
        };
        let marker = if estimate.is_some() { "~" } else { "" };
        let mut text = format!("{marker}{} tokens", grouped(used));
        if let Some(window) = self.window.filter(|&n| n > 0) {
            let pct = 100.0 * used as f64 / window as f64;
            text.push_str(&format!(" of {} ({pct:.0}%)", grouped(window)));
        }
        text
    }

    pub(crate) fn token_status(&self, separators: bool) -> String {
        let number = |n: u64| {
            if separators {
                grouped(n)
            } else {
                n.to_string()
            }
        };
        let cached = if self.input == 0 {
            String::new()
        } else {
            format!(
                " ({:.0}% cached)",
                100.0 * self.cached as f64 / self.input as f64
            )
        };
        let mut line = format!(
            "in {}{cached} · out {}",
            number(self.input),
            number(self.output)
        );
        if self.calls > 0 {
            let cost = self.known_cost().map_or_else(
                || "cost unknown".to_owned(),
                |usd| display_cost(usd, self.plan_pricing()),
            );
            line.push_str(&format!(" · {cost}"));
        }
        line
    }

    pub fn session_usage(&self) -> String {
        let calls = self.calls;
        let plural = if calls == 1 { "" } else { "s" };
        format!(
            "This session: {calls} model call{plural} · {}",
            self.token_status(false)
        )
    }

    pub fn line(&self) -> String {
        let window = self
            .window
            .map(|n| format!(" / {}", grouped(n)))
            .unwrap_or_default();
        let context = self
            .context
            .map(grouped)
            .unwrap_or_else(|| "unknown".into());
        let cost = self
            .known_cost()
            .map(|n| format!("${n:.2}"))
            .unwrap_or_else(|| "cost unknown".into());
        let totals = if self.complete {
            format!(
                "total in {} (cached {}) out {}",
                grouped(self.input),
                grouped(self.cached),
                grouped(self.output)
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
        let mut meta = json!({"turn":self.turn,"model_calls":self.calls,"last_context_tokens":self.context,"context_window":self.window,
            "model_latency_s":self.timing.latency_s,"throttle_waits":self.timing.throttle_waits,"throttle_wait_s":self.timing.throttle_wait_s,
            "input_tokens":self.input,"output_tokens":self.output,"cached_tokens":self.cached,"cache_write_tokens":self.written,
            "reasoning_tokens":self.reasoning,"cost_known":self.cost_known,"cost_usd":self.cost,
            "usage_complete":self.complete,"elapsed_s":self.elapsed+self.start.elapsed().as_secs_f64()});
        if let Some(auth) = self.timing.auth {
            meta["auth"] = json!(auth);
        }
        meta
    }
}
