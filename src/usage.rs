//! Normalize provider usage and track one task's token and cost totals.

// Rust guideline compliant 2026-08-12

pub(crate) mod checkpoint;
mod economics;
pub(crate) mod evidence;
pub(crate) use economics::{SummaryId, missing_reads, ratio, saved_cache_ratio};
mod partition;
mod pricing;
mod report;
pub(crate) use pricing::{
    Input, PriceBreak, cache_quotes, cache_sample, checkpoint_cost, context_input,
};

use crate::{auth::Store, history::grouped};
use serde_json::{Value, json};
use std::{sync::LazyLock, time::Instant};

pub(crate) struct CallUsage {
    pub cost: Option<f64>,
    pub complete: bool,
    pub cache_measured: bool,
}

/// Saved totals include reads and writes. Older journals omitted unused
/// cache fields, but a present field must be a valid part of the input.
pub(crate) fn complete(meta: &Value, empty: bool) -> bool {
    let count = |key: &str| meta.get(key).map_or(Some(0), Value::as_u64);
    evidence::complete(meta, empty)
        && matches!(
            (count("input_tokens"), count("cached_tokens"), count("cache_write_tokens")),
            (Some(total), Some(read), Some(write)) if Input::new(total, read, write, 0).is_some()
        )
}

/// Pricing inputs captured before running a tool. Recovery must not use a
/// different model's catalog or a newly refreshed rate table.
#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct BillingBasis {
    pub(crate) model: String,
    provider: String,
    pricing: Value,
    fallback: bool,
    window: Option<u64>,
    input_limit: Option<u64>,
    auth: Option<String>,
}

pub struct Meter {
    economics: economics::Ledger,
    scope: (String, String),
    timing: crate::transport::Timing,
    last_latency_s: f64,
    start: Instant,
    elapsed: f64,
    window: Option<u64>,
    pub(crate) profile: crate::catalog::metadata::Profile,
    pub(crate) pricing: Value,
    fallback_pricing: bool,
    turn: u32,
    calls: u64,
    context: Option<u64>,
    input: u64,
    cached: u64,
    written: u64,
    // Older snapshots cannot distinguish omitted writes from a measured zero.
    writes_measured: bool,
    output: u64,
    reasoning: u64,
    cost: f64,
    limit_extra: f64,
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

// Match Python round(value, 6) at decimal halfway points. Scaling the
// binary float by a million before rounding can change which side it is on.
fn rounded_usd(value: f64) -> f64 {
    format!("{value:.6}").parse().expect("formatted USD value")
}

static CATALOG: LazyLock<Value> = LazyLock::new(|| {
    serde_json::from_str(include_str!("models.json")).expect("valid bundled model metadata")
});

/// A deployment can name a gateway, a version and an account as well as its
/// underlying model. Only the underlying name belongs in the bundled lookup.
fn base_model(model: &str) -> String {
    let name = model.split('@').next().unwrap_or_default();
    let slug = name
        .rsplit('/')
        .next()
        .unwrap_or_default()
        .split(':')
        .next()
        .unwrap_or_default();
    let lower = slug.to_ascii_lowercase();
    if CATALOG.get(&lower).is_some() {
        return lower;
    }
    for family in [
        "claude-",
        "gemini-",
        "deepseek-",
        "kimi-",
        "qwen",
        "glm-",
        "minimax-",
        "grok-",
    ] {
        if let Some(index) = lower.find(family) {
            return lower[index..].to_owned();
        }
    }
    CATALOG
        .as_object()
        .expect("model catalog is an object")
        .keys()
        .filter(|key| {
            lower
                .strip_suffix(key.as_str())
                .is_some_and(|prefix| prefix.ends_with('-'))
        })
        .max_by_key(|key| key.len())
        .cloned()
        .unwrap_or_else(|| slug.to_owned())
}

impl Meter {
    pub fn new(store: &Store, model: &str, settings: &Value) -> Self {
        Self::resolve_at(store, model, settings, None, crate::auth::now() as u64)
    }

    pub(crate) fn for_route(store: &Store, route: &crate::config::Route, settings: &Value) -> Self {
        Self::resolve_at(
            store,
            &route.model,
            settings,
            Some(route),
            crate::auth::now() as u64,
        )
    }

    pub(crate) fn resolve_at(
        store: &Store,
        model: &str,
        settings: &Value,
        route: Option<&crate::config::Route>,
        now: u64,
    ) -> Self {
        let cache = store.read("models.json", Value::Null).unwrap_or_default();
        let base = base_model(model);
        let lower = base.to_ascii_lowercase();
        let bundled = &CATALOG[&lower];
        let mut profile = crate::catalog::metadata::Profile::resolve(
            store,
            route,
            settings,
            crate::catalog::metadata::Snapshot { cache: &cache, now },
            model,
            &base,
            bundled,
        );
        let window = profile.selected;
        let configured = &settings["pricing_per_token"];
        let synced = [model, &base, &lower].into_iter().find_map(|id| {
            let rates = &cache["models"][id]["pricing"];
            rates
                .is_object()
                .then_some((rates, cache["price_times"][id].as_u64()))
        });
        let index = crate::catalog::metadata::indexed(route, &cache, model);
        let api = &crate::catalog::metadata::OPENAI[model];
        let official = profile
            .reviewed
            .then(|| (api, api["verified_at"].as_u64().unwrap_or_default()));
        let indexed = index["pricing"].is_object().then(|| {
            (
                &index["pricing"],
                index["observed_at"].as_u64().unwrap_or_default(),
            )
        });
        let trusted = crate::catalog::trust::pick(now, None, official, indexed, None);
        let (pricing, fallback_pricing, source, timestamp) =
            if configured.as_object().is_some_and(|m| !m.is_empty()) {
                profile.reference = false;
                (configured, false, "configured rates", None)
            } else if let Some(best) = trusted {
                profile.price_stale = best.stale;
                let label = if best.source == crate::catalog::trust::Source::Official {
                    "OpenAI API Standard"
                } else if index["models_dev"] == true {
                    "models.dev"
                } else {
                    "provider catalog"
                };
                (best.value, profile.plan, label, best.at)
            } else if bundled["per_million"].is_array() && bundled["fallback_pricing"] != true {
                (
                    bundled,
                    false,
                    "bundled reference",
                    bundled["snapshot_at"].as_u64(),
                )
            } else if let Some((rates, at)) = synced {
                (rates, false, "synced catalog", at)
            } else {
                (
                    bundled,
                    true,
                    "bundled reference",
                    bundled["snapshot_at"].as_u64(),
                )
            };
        profile.price_source = source;
        profile.price_time = timestamp;
        let mut pricing = pricing.clone();
        if matches!(source, "synced catalog" | "models.dev" | "provider catalog") {
            pricing::mark_legacy_catalog(&mut pricing);
        }
        Self {
            scope: (
                route.map_or("", |r| &r.provider).to_owned(),
                model.to_owned(),
            ),
            economics: Default::default(),
            timing: Default::default(),
            last_latency_s: 0.0,
            start: Instant::now(),
            elapsed: 0.0,
            window,
            profile,
            pricing,
            fallback_pricing,
            turn: 0,
            calls: 0,
            context: None,
            input: 0,
            cached: 0,
            written: 0,
            writes_measured: true,
            output: 0,
            reasoning: 0,
            cost: 0.0,
            limit_extra: 0.0,
            cost_known: true,
            complete: true,
        }
    }

    pub(crate) fn model_pricing(store: &Store, model: &str) -> Value {
        Self::new(store, model, &Value::Null).pricing
    }

    pub(crate) fn update_profile(&mut self, next: Self) {
        self.scope = next.scope;
        self.window = next.window;
        self.profile = next.profile;
        self.pricing = next.pricing;
        self.fallback_pricing = next.fallback_pricing;
    }

    pub(crate) fn billing_basis(&self) -> BillingBasis {
        BillingBasis {
            model: self.scope.1.clone(),
            provider: self.scope.0.clone(),
            pricing: self.pricing.clone(),
            fallback: self.fallback_pricing,
            window: self.window,
            input_limit: self.profile.input_limit,
            auth: self.timing.auth.map(str::to_owned),
        }
    }

    pub(crate) fn apply_basis(&mut self, basis: BillingBasis) {
        self.scope = (basis.provider, basis.model);
        self.pricing = basis.pricing;
        self.fallback_pricing = basis.fallback;
        self.window = basis.window;
        self.profile.input_limit = basis.input_limit;
        self.set_auth(basis.auth.as_deref());
    }

    fn set_auth(&mut self, auth: Option<&str>) {
        self.timing.auth = match auth {
            Some("chatgpt") => Some("chatgpt"),
            Some("api_key") => Some("api_key"),
            Some("google") => Some("google"),
            Some("copilot") => Some("copilot"),
            Some("none") => Some("none"),
            _ => None,
        };
    }

    pub fn resume(&mut self, meta: &Value, items: &[Value]) {
        let count = |key: &str| meta[key].as_u64().unwrap_or_default();
        self.turn = u32::try_from(count("turn")).unwrap_or_default();
        self.calls = meta["model_calls"].as_u64().unwrap_or(self.turn.into());
        self.set_auth(meta["auth"].as_str());
        self.timing.throttle_waits = count("throttle_waits");
        self.timing.throttle_wait_s = meta["throttle_wait_s"].as_f64().unwrap_or_default();
        self.timing.latency_s = meta["model_latency_s"].as_f64().unwrap_or_default();
        self.context = meta["last_context_tokens"].as_u64();
        self.input = count("input_tokens");
        self.output = count("output_tokens");
        self.cached = count("cached_tokens");
        self.written = count("cache_write_tokens");
        self.writes_measured = self.calls == 0 && self.written == 0;
        self.reasoning = count("reasoning_tokens");
        self.cost = evidence::amount(&meta["cost_usd"]).unwrap_or_default();
        self.limit_extra = evidence::amount(&meta["cost_limit_extra_usd"]).unwrap_or_default();
        // An imported transcript or recovery checkpoint can outlive its
        // counters. Missing values imply zero only before the first reply.
        let empty = self.calls == 0
            && !items.iter().any(|item| {
                item["role"] == "assistant"
                    || matches!(item["type"].as_str(), Some("function_call" | "reasoning"))
            });
        self.cost_known = evidence::priced(meta, empty);
        self.complete = complete(meta, empty);
        self.economics = economics::Ledger::restore(meta, empty);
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

    pub(crate) fn reported_cost(u: &Value) -> Option<f64> {
        [&u["cost_usd"], &u["cost"]]
            .into_iter()
            .filter_map(Value::as_f64)
            .find(|cost| *cost >= 0.0 && cost.is_finite())
    }

    pub(crate) fn record(&mut self, u: &Value, summary: bool) -> CallUsage {
        self.calls += 1;
        if !summary {
            self.turn += 1;
        }
        let input = context_input(u);
        let split = input.and_then(|total| Input::read(u, total));
        let output = u["output_tokens"]
            .as_u64()
            .or_else(|| u["completion_tokens"].as_u64());
        if !summary {
            self.context = input;
        }
        let cache_measured = split.as_ref().is_some_and(|s| s.measured || s.total == 0);
        let complete = split.is_some() && output.is_some();
        self.complete &= complete;
        let details = if u["input_tokens_details"].is_null() {
            &u["prompt_tokens_details"]
        } else {
            &u["input_tokens_details"]
        };
        self.writes_measured &= input == Some(0)
            || details["cache_write_tokens"].is_u64()
            || u["cache_creation_input_tokens"].is_u64();
        self.input = self.input.saturating_add(input.unwrap_or_default());
        self.output = self.output.saturating_add(output.unwrap_or_default());
        if let Some(parts) = &split {
            self.cached = self.cached.saturating_add(parts.cached());
            self.written = self.written.saturating_add(parts.written());
        }
        self.reasoning = self.reasoning.saturating_add(
            u["output_tokens_details"]["reasoning_tokens"]
                .as_u64()
                .or_else(|| u["completion_tokens_details"]["reasoning_tokens"].as_u64())
                .unwrap_or_default(),
        );
        let reported = Self::reported_cost(u);
        let estimate = split
            .as_ref()
            .zip(output)
            .and_then(|(parts, n)| parts.bill(&self.pricing, n, reported.is_some() && !summary));
        // One decision for the journal, limits and ledger. A summary
        // quote takes precedence over an estimate based on absent reads.
        let use_quote = reported.is_some()
            && (self.fallback_pricing || estimate.is_none() || (summary && !cache_measured));
        let cost = if use_quote { reported } else { estimate };
        self.record_economics(split.as_ref(), output, summary, cost.filter(|_| use_quote));
        // Unknown usage makes a cap unenforceable, but retain any known subtotal.
        let Some(cost) = cost else {
            self.cost_known = false;
            return CallUsage {
                cost: None,
                cache_measured,
                complete,
            };
        };
        // Preserve larger provider quotes for the spending limit only. Keeping
        // the difference lets other clients update the shared session total.
        let protected = self.cost + self.limit_extra + cost.max(reported.unwrap_or_default());
        self.cost = rounded_usd(self.cost + cost);
        self.limit_extra = (protected - self.cost).max(0.0);
        CallUsage {
            cost: Some(rounded_usd(cost)),
            cache_measured,
            complete,
        }
    }

    pub(crate) fn limit_cost(&self) -> Option<f64> {
        self.known_cost().map(|cost| cost + self.limit_extra)
    }

    pub(crate) fn known_cost(&self) -> Option<f64> {
        self.cost_known.then_some(self.cost)
    }

    pub(crate) fn plan_pricing(&self) -> bool {
        self.profile.plan || self.timing.auth == Some("chatgpt")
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
        let cached = self
            .cache_ratio()
            .map(|r| format!(" ({r} cached)"))
            .unwrap_or_default();
        let mut line = if self.complete {
            format!(
                "in {}{cached} · out {}",
                number(self.input),
                number(self.output)
            )
        } else {
            "total tokens unknown".to_owned()
        };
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
        self.economics.save(&mut meta, &self.scope);
        meta["cost_limit_extra_usd"] = json!(self.limit_extra);
        if let Some(auth) = self.timing.auth {
            meta["auth"] = json!(auth);
        }
        meta
    }
}
#[cfg(test)]
mod checkpoint_tests {
    use super::checkpoint::{PathCost, Score};
    use crate::usage::Input;
    use serde_json::json;

    #[test]
    fn downside_is_paired_before_averaging() {
        let prices = json!({"input":2.0,"cached_input":1.0,"output":1.0});
        let price = |n, h| {
            Input::new(n, h, 0, 0)
                .unwrap()
                .estimate(&prices, 0)
                .unwrap() as u64
        };
        let keep = PathCost {
            first: price(2, 2),
            later: price(2, 0),
        };
        let reset = PathCost {
            first: price(2, 0),
            later: price(0, 0),
        };
        let a = Score::compare(keep, reset, &[0, 2]).unwrap();
        let b = Score::compare(keep, reset, &[1, 1]).unwrap();
        let decisions = |score: &Score| {
            (0..4)
                .map(|w| u128::from(score.wins(w).unwrap()))
                .collect::<Vec<_>>()
        };
        let rows = [
            vec![a.keep, a.reset, a.downside],
            decisions(&a),
            decisions(&b),
        ];
        assert_eq!(a.keep, b.keep);
        assert_eq!(a.reset, b.reset);
        assert_ne!(rows[1], rows[2]);
        assert!(Score::compare(keep, reset, &[]).is_none());
        let max = PathCost {
            first: u64::MAX,
            later: u64::MAX,
        };
        assert!(Score::compare(keep, max, &[u64::MAX; 2]).is_none());
        crate::receipts::observe("riskReplay.json", &rows);
    }

    #[test]
    fn default_write_rates() {
        let active = json!({
            "input": 0.0001, "cached_input": 0.00001,
            "cache_write": 0.0002, "output": 0.0003
        });
        let rewind = json!({"per_million": [10, 2, 12, 30]});
        let mut rows = Vec::new();
        for (shape, tariff) in [(0u64, active), (1, rewind)] {
            for explicit in [false, true] {
                let mut prices = tariff.clone();
                if explicit {
                    prices["cache_write_12h"] = json!(0.000017);
                }
                for extended in [0, 1, 3, 4] {
                    let usage = json!({
                        "input_tokens": 11, "output_tokens": 2,
                        "input_tokens_details": {
                            "cached_tokens": 4, "cache_write_tokens": 3,
                            "cache_write_tokens_details": {"ttl_12h_tokens": extended}
                        }
                    });
                    let split = Input::read(&usage, 11);
                    assert_eq!(split.is_some(), extended <= 3);
                    if let Some(input) = &split {
                        assert!(input.measured);
                        assert_eq!(input.parts, [4, 4, 3 - extended, extended]);
                    }
                    let charge = split
                        .as_ref()
                        .and_then(|input| input.estimate(&prices, 2))
                        .map(|usd| {
                            let pico = (usd * 1e12).round();
                            assert!((0.0..(1u64 << 53) as f64).contains(&pico));
                            pico as u64
                        });
                    assert_eq!(charge.is_some(), split.is_some());
                    rows.push([
                        shape,
                        u64::from(explicit),
                        extended,
                        u64::from(split.is_some()),
                        u64::from(charge.is_some()),
                        charge.unwrap_or_default(),
                    ]);
                }
            }
        }
        assert_eq!(rows.len(), 16);
        // Both default extended rates exceed the override. Short writes are unchanged.
        for group in rows.as_chunks::<8>().0 {
            let (implicit, explicit) = group.split_at(4);
            assert_eq!(implicit[0][5], explicit[0][5]);
            assert!(implicit[0][5] < implicit[1][5] && implicit[1][5] < implicit[2][5]);
            for i in [1, 2] {
                assert!(implicit[i][5] > explicit[i][5]);
            }
        }
        crate::receipts::observe("writeDefaults.json", &rows);
    }

    #[test]
    fn tier_crossing() {
        use super::{cache_quotes, cache_sample, checkpoint_cost};

        let catalog = |long_output: u64| {
            json!({
                "long_above": 512,
                "per_million": [10, 1, 12, 40],
                "cache_write_12h": 0.000020,
                "long": {
                    "per_million": [20, 2, 24, long_output],
                    "cache_write_12h": 0.000040
                }
            })
        };
        let mut rows: Vec<Vec<u64>> = Vec::new();
        let prices = catalog(60);
        for (n, cached, writes, extended, out) in [
            (511, Some(384), 25, 5, 2),
            (512, Some(384), 25, 5, 2),
            (513, Some(384), 25, 5, 2),
            (511, None, 0, 0, 2),
            (511, Some(0), 0, 0, 2),
            (513, Some(384), 25, 26, 2),
        ] {
            let mut usage = json!({
                "input_tokens": n, "output_tokens": out,
                "input_tokens_details": {
                    "cache_write_tokens": writes,
                    "cache_write_tokens_details": {"ttl_12h_tokens": extended}
                }
            });
            if let Some(hits) = cached {
                usage["input_tokens_details"]["cached_tokens"] = json!(hits);
            }
            let sample = cache_sample(&usage);
            let (_, hits, written) = sample.unwrap_or_default();
            let charge = Input::read(&usage, n)
                .and_then(|input| input.estimate(&prices, out))
                .map(|usd| {
                    let pico = (usd * 1e12).round();
                    assert!((0.0..(1u64 << 53) as f64).contains(&pico));
                    pico as u64
                });
            assert_eq!(sample, (extended <= writes).then_some((n, cached, writes)));
            assert_eq!(charge.is_some(), sample.is_some());
            rows.push(vec![
                n,
                u64::from(sample.is_some()),
                u64::from(hits.is_some()),
                hits.unwrap_or_default(),
                written,
                u64::from(charge.is_some()),
                charge.unwrap_or_default(),
            ]);
        }

        for (long_output, out) in [(40, 0), (60, 0), (40, 100), (60, 100)] {
            let prices = catalog(long_output);
            let [input_keep, input_reset] = cache_quotes(&prices, 513, 384, 0, 512).unwrap();
            let keep = checkpoint_cost(&prices, 513, 384, out).unwrap();
            let reset = checkpoint_cost(&prices, 512, 0, out).unwrap();
            let score = Score::compare(keep, reset, &[0, 1, 7]).unwrap();
            rows.push(vec![
                long_output,
                out,
                input_keep,
                input_reset,
                keep.first,
                keep.later,
                reset.first,
                reset.later,
                score.keep.try_into().unwrap(),
                score.reset.try_into().unwrap(),
                score.downside.try_into().unwrap(),
                u64::from(score.wins(0).unwrap()),
                u64::from(score.wins(1).unwrap()),
            ]);
        }
        // Only the keep path crosses the threshold. Its output premium
        // changes both decisions without changing either input-only quote.
        assert_eq!(&rows[6][1..], &rows[7][1..]);
        assert_eq!(&rows[8][2..4], &rows[9][2..4]);
        assert_eq!(&rows[8][6..8], &rows[9][6..8]);
        assert!(rows[8][11] < rows[9][11]);
        assert!(rows[8][12] < rows[9][12]);
        crate::receipts::observe("tierCrossing.json", &rows);
    }
}
