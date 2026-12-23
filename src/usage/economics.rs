//! Session cache evidence and compaction expenses.

// Rust guideline compliant 2026-08-12

#[cfg(test)]
mod tests;

use super::{Input, Meter, pricing};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

// Picodollars retain six decimal places per million tokens.
const USD: u64 = 1_000_000_000_000;

fn units(n: f64) -> Option<u64> {
    let scaled = n * USD as f64;
    (scaled.is_finite()
        && scaled >= 0.
        && scaled < u64::MAX as f64
        && (scaled - scaled.round()).abs() <= 4. * f64::EPSILON * scaled)
        .then(|| scaled.round() as u64)
}

fn money(amount: u64) -> String {
    // Round summary costs to the nearest thousandth of a dollar.
    let unit = USD / 1000;
    let n = amount / unit + u64::from(amount % unit >= unit / 2);
    if n == 0 && amount != 0 {
        return "<$0.001".into();
    }
    format!("${}.{:03}", n / 1000, n % 1000)
}

/// A lower bound rounds down; a measured ratio rounds to the nearest tenth.
pub(crate) fn ratio(input: u64, read: u64, partial: bool) -> Option<String> {
    if input == 0 || read > input || (partial && read == 0) {
        return None;
    }
    let offset = if partial { 0 } else { input / 2 };
    let n = (1000 * u128::from(read) + u128::from(offset)) / u128::from(input);
    let mark = if partial { "≥" } else { "" };
    Some(match n {
        0 if read > 0 && partial => ">0%".into(),
        0 if read > 0 => "<0.1%".into(),
        1000 if read < input => ">99.9%".into(),
        _ if n % 10 == 0 => format!("{mark}{}%", n / 10),
        _ => format!("{mark}{}.{}%", n / 10, n % 10),
    })
}

#[derive(Serialize, Deserialize)]
pub(super) struct Ledger {
    calls: u64,
    input: u64,
    read: u64,
    // None: denominator unknown. Some(n): n tokens lack read telemetry.
    missing: Option<u64>,
    summaries: Option<u64>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    estimated: bool,
    #[serde(skip)]
    batch_estimated: bool,
    attempts: u64,
    summary_calls: u64,
    compacted: u64,
    removed: u64,
    #[serde(skip)]
    batch: Option<u64>,
}

impl Default for Ledger {
    fn default() -> Self {
        Self {
            calls: 0,
            input: 0,
            read: 0,
            missing: Some(0),
            summaries: Some(0),
            estimated: false,
            batch_estimated: false,
            attempts: 0,
            summary_calls: 0,
            compacted: 0,
            removed: 0,
            batch: None,
        }
    }
}

impl Ledger {
    // Bind the typed ledger to the same durable snapshot as the price meter.
    // This detects corruption and mixed generations, not hostile rewrites.
    fn checksum(ledger: &impl Serialize, meta: &Value) -> String {
        let fields = [
            "economics_version",
            "economics_scope",
            "turn",
            "model_calls",
            "input_tokens",
            "output_tokens",
            "cached_tokens",
            "cache_write_tokens",
            "reasoning_tokens",
            "cost_usd",
            "cost_known",
            "usage_complete",
        ];
        let bytes = serde_json::to_vec(&(ledger, fields.map(|key| &meta[key])))
            .expect("ledger and JSON values serialize");
        crate::session::hex(&Sha256::digest(bytes))
    }

    pub(super) fn save(&self, meta: &mut Value, scope: &(String, String)) {
        meta["economics_version"] = json!(2);
        meta["economics_scope"] = json!(scope);
        meta["economics"] = json!(self);
        meta["economics_checksum"] = json!(Self::checksum(self, meta));
    }

    fn verified(meta: &Value) -> Option<Self> {
        let data = &meta["economics"];
        let saved = serde_json::from_value::<Self>(data.clone()).ok()?;
        let checksum = match meta["economics_version"].as_u64()? {
            1 => Self::checksum(
                &serde_json::from_value::<LegacyLedger>(data.clone()).ok()?,
                meta,
            ),
            2 => Self::checksum(&saved, meta),
            _ => return None,
        };
        if meta["economics_checksum"] != checksum
            || meta["model_calls"] != saved.calls
            || meta["input_tokens"] != saved.input
            || meta["cached_tokens"] != saved.read
            || saved.read > saved.input
            || saved.missing.is_some_and(|n| n > saved.input - saved.read)
            || saved.compacted > saved.attempts
            || saved.summary_calls > saved.calls
            || saved.compacted > saved.summary_calls
            || Input::new(
                saved.input,
                saved.read,
                meta["cache_write_tokens"].as_u64()?,
                0,
            )
            .is_none()
        {
            return None;
        }
        Some(saved)
    }

    pub(super) fn restore(meta: &Value, empty: bool) -> Self {
        if let Some(saved) = Self::verified(meta) {
            return saved;
        }
        if empty && meta["input_tokens"].as_u64().unwrap_or(0) == 0 && super::complete(meta, true) {
            return Self::default();
        }
        // Legacy totals can't distinguish omitted reads from confirmed misses.
        let input = meta["input_tokens"].as_u64().unwrap_or_default();
        let read = meta["cached_tokens"].as_u64().unwrap_or_default();
        Self {
            calls: meta["model_calls"].as_u64().unwrap_or_default(),
            input,
            read,
            missing: super::complete(meta, false).then(|| input - read),
            ..Self::default()
        }
    }

    fn ratio(&self) -> Option<String> {
        ratio(self.input, self.read, self.missing? != 0)
    }
}

// Version 1 checksummed the typed fields in declaration order, regardless
// of JSON key order. Verify that exact encoding before dropping old fields.
#[derive(Serialize, Deserialize)]
struct LegacyLedger {
    calls: u64,
    input: u64,
    read: u64,
    missing: Option<u64>,
    ordinary: Option<LegacyCosts>,
    summaries: Option<u64>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    estimated: bool,
    attempts: u64,
    summary_calls: u64,
    compacted: u64,
    removed: u64,
    active: u64,
    anchor: Option<u64>,
    last_read: Option<u64>,
}

#[derive(Serialize, Deserialize)]
struct LegacyCosts {
    baseline: u64,
    uncached: u64,
    paid: u64,
}

pub(crate) fn saved_cache_ratio(meta: &Value) -> Option<String> {
    if !meta["summary_submission"].is_null() {
        return None;
    }
    Ledger::restore(meta, false).ratio()
}

/// Legacy journals did not distinguish missing reads from a measured zero.
pub(crate) fn missing_reads(v: &Value) -> bool {
    if let Some(measured) = v["cache_measured"].as_bool() {
        return !measured;
    }
    Ledger::restore(v, false).missing != Some(0)
}

fn charge(tier: &Value, input: &Input, output: u64) -> Option<u64> {
    let [read, write] = pricing::published(tier);
    if (input.cached() > 0 && !read) || (input.written() > 0 && !write) {
        return None;
    }
    let rates = pricing::rates(tier)?;
    input
        .parts
        .into_iter()
        .chain([output])
        .zip(rates)
        .try_fold(0_u64, |sum, (n, rate)| {
            if n == 0 {
                return Some(sum);
            }
            sum.checked_add(n.checked_mul(units(rate)?)?)
        })
}

/// Sequence within a compaction attempt, captured before submitting the request.
#[derive(Clone, Copy, PartialEq)]
pub(crate) struct SummaryId(u64, u64);

impl Meter {
    /// Display evidence only. Never estimate missing reads or a price here.
    pub(crate) fn scope_totals(&self) -> scope_window::packet::Totals {
        scope_window::packet::Totals {
            calls: self.calls,
            input: self.complete.then_some(self.input),
            output: self.complete.then_some(self.output),
            cached: (self.complete && self.economics.missing == Some(0)).then_some(self.cached),
            written: (self.complete && self.writes_measured).then_some(self.written),
            usd: self.known_cost(),
            plan: self.plan_pricing(),
        }
    }

    pub(crate) fn cache_ratio(&self) -> Option<String> {
        self.economics.ratio()
    }

    pub(super) fn record_economics(
        &mut self,
        split: Option<&Input>,
        output: Option<u64>,
        summary: bool,
        quote: Option<f64>,
    ) {
        let ledger = &mut self.economics;
        ledger.calls = self.calls;
        let valid = split.is_some_and(|s| ledger.input.checked_add(s.total) == Some(self.input));
        ledger.input = self.input;
        ledger.read = self.cached;
        let measured = split.is_some_and(|s| s.measured || s.total == 0);
        ledger.missing = ledger.missing.and_then(|n| {
            if !valid {
                None
            } else if measured {
                Some(n)
            } else {
                n.checked_add(split?.total)
            }
        });
        if !summary {
            return;
        }
        let tier = split.and_then(|s| pricing::tier(&self.pricing, s.total));
        let paid = match quote {
            Some(amount) => units(amount),
            None => tier.and_then(|t| charge(t, split?, output?)),
        };
        // Missing reads only affect an unquoted expense when the rates differ.
        if !measured
            && quote.is_none()
            && paid.is_some()
            && !tier.is_some_and(|t| {
                pricing::published(t)[0] && pricing::rates(t).is_some_and(|r| r[0] == r[1])
            })
        {
            ledger.estimated = true;
            ledger.batch_estimated = true;
        }
        ledger.summary_calls += 1;
        ledger.summaries = ledger.summaries.and_then(|n| n.checked_add(paid?));
        ledger.batch = ledger.batch.and_then(|n| n.checked_add(paid?));
    }

    pub(crate) fn begin_compaction(&mut self) {
        self.economics.attempts = self.economics.attempts.saturating_add(1);
        self.economics.batch = Some(0);
        self.economics.batch_estimated = false;
    }

    pub(crate) fn summary_id(&self) -> SummaryId {
        SummaryId(self.economics.attempts, self.economics.summary_calls)
    }

    pub(crate) fn record_summary(
        &mut self,
        id: SummaryId,
        usage: &Value,
    ) -> Option<super::CallUsage> {
        (id == self.summary_id()).then(|| self.record(usage, true))
    }

    /// Report the expense even when the compaction failed.
    pub(crate) fn batch_expense(&self) -> String {
        let api = if self.plan_pricing() { "API " } else { "" };
        let mark = if self.economics.batch_estimated {
            "≈"
        } else {
            ""
        };
        match self.economics.batch {
            Some(cost) => format!("Compaction {api}cost {mark}{}", money(cost)),
            None => format!("Compaction {api}cost unknown"),
        }
    }

    /// Count reductions only after installing the replacement transcript.
    pub(crate) fn compacted(&mut self, before: u64, after: u64) -> String {
        let ledger = &mut self.economics;
        ledger.compacted = ledger.compacted.saturating_add(1);
        ledger.removed = ledger.removed.saturating_add(before.saturating_sub(after));
        self.batch_expense()
    }

    pub(crate) fn economics_report(&self) -> String {
        let mut text = self.session_usage();
        let ledger = &self.economics;
        if let Some(percent) = self.cache_ratio() {
            let mark = if ledger.missing == Some(0) { "" } else { "≥" };
            text.push_str(&format!(
                "\nCache-read ratio {percent} · {mark}{} read / {} input tokens",
                self.cached, self.input
            ));
        }
        if ledger.attempts > 0 || ledger.summary_calls > 0 {
            let cost = ledger.summaries.map_or_else(
                || "unknown".into(),
                |n| {
                    let mark = if ledger.estimated { "≈" } else { "" };
                    format!("{mark}{}", money(n))
                },
            );
            text.push_str(&format!(
                "\nCompactions {} / {} attempt{} · {} summary call{} · ~{} tokens removed · Summary cost {cost}",
                ledger.compacted, ledger.attempts, if ledger.attempts == 1 { "" } else { "s" },
                ledger.summary_calls, if ledger.summary_calls == 1 { "" } else { "s" }, ledger.removed
            ));
        }
        text
    }
}
