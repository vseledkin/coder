//! Session cache evidence and net savings against uncached, uncompressed requests.
//!
//! Price each call at its original tier. Forecasts are not ledger entries.

// Rust guideline compliant 2026-08-12

#[cfg(test)]
mod tests;

use super::{Input, Meter, pricing};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

// Picodollars retain six decimal places per million tokens. An unsupported
// rate or overflow disables comparisons rather than saturating a saving.
const USD: u64 = 1_000_000_000_000;

fn units(n: f64) -> Option<u64> {
    let scaled = n * USD as f64;
    (scaled.is_finite()
        && scaled >= 0.
        && scaled < u64::MAX as f64
        && (scaled - scaled.round()).abs() <= 4. * f64::EPSILON * scaled)
        .then(|| scaled.round() as u64)
}

fn money(amount: impl Into<u128>, digits: u32) -> String {
    let amount = amount.into();
    let scale = 10_u128.pow(digits);
    let unit = u128::from(USD) / scale;
    let n = amount / unit + u128::from(amount % unit >= unit / 2);
    let mark = if n == 0 && amount != 0 { "<" } else { "" };
    let n = n.max(u128::from(amount != 0));
    format!(
        "{mark}${}.{:0width$}",
        n / scale,
        n % scale,
        width = digits as usize
    )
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

#[derive(Clone, Copy, Default, Serialize, Deserialize)]
struct Ordinary {
    baseline: u64,
    uncached: u64,
    paid: u64,
}

#[derive(Serialize, Deserialize)]
pub(super) struct Ledger {
    calls: u64,
    input: u64,
    read: u64,
    // None: denominator unknown. Some(n): n tokens lack read telemetry.
    missing: Option<u64>,
    ordinary: Option<Ordinary>,
    summaries: Option<u64>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    estimated: bool,
    #[serde(skip)]
    batch_estimated: bool,
    attempts: u64,
    summary_calls: u64,
    compacted: u64,
    removed: u64,
    active: u64,
    // The next ordinary input can reduce a projection, never enlarge it.
    anchor: Option<u64>,
    last_read: Option<u64>,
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
            ordinary: Some(Ordinary::default()),
            summaries: Some(0),
            estimated: false,
            batch_estimated: false,
            attempts: 0,
            summary_calls: 0,
            compacted: 0,
            removed: 0,
            active: 0,
            anchor: None,
            last_read: None,
            batch: None,
        }
    }
}

impl Ledger {
    // Bind the typed ledger to the same durable snapshot as the price meter.
    // This detects corruption and mixed generations, not hostile rewrites.
    fn checksum(&self, meta: &Value) -> String {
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
        let bytes = serde_json::to_vec(&(self, fields.map(|key| &meta[key])))
            .expect("ledger and JSON values serialize");
        crate::session::hex(&Sha256::digest(bytes))
    }

    pub(super) fn save(&self, meta: &mut Value, scope: &(String, String)) {
        meta["economics_version"] = json!(1);
        meta["economics_scope"] = json!(scope);
        meta["economics"] = json!(self);
        meta["economics_checksum"] = json!(self.checksum(meta));
    }

    fn verified(meta: &Value) -> Option<Self> {
        if meta["economics_version"] != 1 {
            return None;
        }
        let saved = serde_json::from_value::<Self>(meta["economics"].clone()).ok()?;
        if meta["economics_checksum"] != saved.checksum(meta)
            || meta["model_calls"] != saved.calls
            || meta["input_tokens"] != saved.input
            || meta["cached_tokens"] != saved.read
            || saved.read > saved.input
            || saved.missing.is_some_and(|n| n > saved.input - saved.read)
            || saved.last_read.is_some_and(|n| n > saved.read)
            || saved.active > saved.removed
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
        if let Some(mut saved) = Self::verified(meta) {
            // Journal USD rounds after each call. Allow half a microdollar
            // per call, but never accept charges on a different basis.
            if let (Some(ordinary), Some(summaries)) = (saved.ordinary, saved.summaries) {
                let paid = (u128::from(ordinary.paid) + u128::from(summaries)) as f64 / USD as f64;
                let tolerance = saved.calls as f64 * (0.0000005 + f64::EPSILON * paid.max(1.));
                if !super::evidence::priced(meta, empty)
                    || meta["cost_usd"]
                        .as_f64()
                        .is_none_or(|reported| (paid - reported).abs() > tolerance)
                {
                    saved.ordinary = None;
                }
            }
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
            ordinary: None,
            ..Self::default()
        }
    }

    fn ratio(&self) -> Option<String> {
        ratio(self.input, self.read, self.missing? != 0)
    }

    fn net(&self) -> Option<i128> {
        let costs = self.ordinary?;
        Some(i128::from(costs.baseline) - i128::from(costs.paid) - i128::from(self.summaries?))
    }

    fn saved(&self) -> Option<String> {
        let net = self.net()?;
        if net == 0 {
            return None;
        }
        let label = if net < 0 { "extra cost" } else { "saved" };
        Some(format!("Est. {label} {}", money(net.unsigned_abs(), 2)))
    }
}

pub(crate) fn saved_metrics(meta: &Value) -> (Option<String>, Option<String>) {
    if !meta["summary_submission"].is_null() {
        return (None, None);
    }
    let ledger = Ledger::restore(meta, false);
    (ledger.ratio(), ledger.saved())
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

// The longer counterfactual may reach a different tier. Do not claim
// a price jump based only on an estimated number of removed tokens.
fn comparison(prices: &Value, observed: u64, restored: &Input, output: u64) -> Option<u64> {
    let at_observed = pricing::tier(prices, observed)?;
    let at_restored = pricing::tier(prices, restored.total)?;
    let full = charge(at_restored, restored, output)?;
    if std::ptr::eq(at_observed, at_restored) {
        return Some(full);
    }
    Some(full.min(charge(at_observed, restored, output)?))
}

/// Sequence within a compaction attempt, captured before submitting the request.
#[derive(Clone, Copy, PartialEq)]
pub(crate) struct SummaryId(u64, u64);

impl Meter {
    pub(crate) fn cache_ratio(&self) -> Option<String> {
        self.economics.ratio()
    }

    pub(crate) fn savings(&self) -> Option<String> {
        self.economics.saved()
    }

    fn fits(&self, input: u64, output: u64) -> bool {
        self.window
            .is_some_and(|w| input <= w && output <= w - input)
            && self.profile.input_limit.is_none_or(|cap| input <= cap)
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
        let priced = || charge(pricing::tier(&self.pricing, split?.total)?, split?, output?);
        let paid = match quote {
            Some(amount) => units(amount),
            None if measured => priced(),
            None => None,
        };
        if summary {
            // A missing read counter does not erase the meter's expense.
            // Only compare it when the read count cannot affect the price.
            let paid = if !measured && quote.is_none() {
                let amount = priced();
                let invariant = split
                    .and_then(|s| pricing::tier(&self.pricing, s.total))
                    .is_some_and(|tier| {
                        pricing::published(tier)[0]
                            && pricing::rates(tier).is_some_and(|r| r[0] == r[1])
                    });
                if amount.is_some() && !invariant {
                    ledger.estimated = true;
                    ledger.batch_estimated = true;
                    ledger.ordinary = None;
                }
                amount
            } else {
                paid
            };
            ledger.summary_calls += 1;
            ledger.summaries = ledger.summaries.and_then(|n| n.checked_add(paid?));
            ledger.batch = ledger.batch.and_then(|n| n.checked_add(paid?));
            return;
        }
        ledger.last_read = split
            .filter(|s| measured && s.written() == 0 && s.total > 0)
            .map(Input::cached);
        if let Some(before) = ledger.anchor.take() {
            ledger.active = ledger
                .active
                .min(split.map_or(0, |s| before.saturating_sub(s.total)));
        }
        let active = ledger.active;
        let restored = split.and_then(|s| s.total.checked_add(active));
        if active > 0
            && !restored
                .zip(output)
                .is_some_and(|(n, out)| self.fits(n, out))
        {
            self.economics.active = 0;
        }
        self.economics.ordinary = self.economics.ordinary.and_then(|old| {
            let input = split?.total;
            let plain = |n| comparison(&self.pricing, input, &Input::new(n, 0, 0, 0)?, output?);
            // A quote on a different price basis isn't evidence of cache savings.
            if !measured || (quote.is_some() && priced()? != paid?) {
                return None;
            }
            Some(Ordinary {
                baseline: old
                    .baseline
                    .checked_add(plain(input.checked_add(self.economics.active)?)?)?,
                uncached: old.uncached.checked_add(plain(input)?)?,
                paid: old.paid.checked_add(paid?)?,
            })
        });
    }

    pub(crate) fn unknown_basis(&mut self) {
        self.economics.ordinary = None;
        self.invalidate_comparison();
    }

    pub(crate) fn invalidate_comparison(&mut self) {
        self.economics.active = 0;
        self.economics.anchor = None;
        self.economics.last_read = None;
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

    /// An unsuccessful batch has an expense but no forecast or reduction.
    pub(crate) fn batch_expense(&self) -> String {
        let api = if self.plan_pricing() { "API " } else { "" };
        let mark = if self.economics.batch_estimated {
            "≈"
        } else {
            ""
        };
        match self.economics.batch {
            Some(cost) => format!("Compaction {api}cost {mark}{}", money(cost, 3)),
            None => format!("Compaction {api}cost unknown"),
        }
    }

    /// Commit only a successfully installed reduction, never the forecast.
    pub(crate) fn compacted(&mut self, before: u64, after: u64, overflow: bool) -> String {
        let cost = self.economics.batch;
        let comparable = !overflow && before > after && self.fits(before, 0);
        let forecast = || {
            let hits = self.economics.last_read?.min(before);
            let old = comparison(&self.pricing, after, &Input::new(before, hits, 0, 0)?, 0)?;
            let cold = charge(
                pricing::tier(&self.pricing, after)?,
                &Input::new(after, 0, 0, 0)?,
                0,
            )?;
            Some(i128::from(old) - i128::from(cold) - i128::from(cost?))
        };
        let net = (comparable && !self.economics.batch_estimated)
            .then(forecast)
            .flatten();
        let mut note = self.batch_expense();
        let ledger = &mut self.economics;
        ledger.compacted = ledger.compacted.saturating_add(1);
        let removed = before.saturating_sub(after);
        ledger.removed = ledger.removed.saturating_add(removed);
        // A second rewrite before an observation cannot relax an earlier cap.
        ledger.anchor = if comparable {
            Some(
                ledger
                    .anchor
                    .unwrap_or(u64::MAX)
                    .min(before.saturating_add(ledger.active)),
            )
        } else {
            None
        };
        ledger.active = if comparable {
            ledger.active.checked_add(removed).unwrap_or(0)
        } else {
            0
        };
        ledger.last_read = None;
        if net == Some(0) {
            note.push_str(" · Est. break-even next step (cold cache)");
        } else if let Some(n) = net {
            let label = if n < 0 { "extra cost" } else { "savings" };
            note.push_str(&format!(
                " · Est. net {label} next step {} (cold cache)",
                money(n.unsigned_abs(), 3)
            ));
        }
        note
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
                    format!("{mark}{}", money(n, 3))
                },
            );
            text.push_str(&format!(
                "\nCompactions {} / {} attempt{} · {} summary call{} · ~{} tokens removed · Summary cost {cost}",
                ledger.compacted, ledger.attempts, if ledger.attempts == 1 { "" } else { "s" },
                ledger.summary_calls, if ledger.summary_calls == 1 { "" } else { "s" }, ledger.removed
            ));
        }
        if let (Some(costs), Some(summary), Some(net)) =
            (ledger.ordinary, ledger.summaries, ledger.net())
            && self.calls > 0
        {
            let cache = i128::from(costs.uncached) - i128::from(costs.paid);
            let compact =
                i128::from(costs.baseline) - i128::from(costs.uncached) - i128::from(summary);
            let signed = |n: i128| {
                format!(
                    "{}{}",
                    if n < 0 { "−" } else { "" },
                    money(n.unsigned_abs(), 3)
                )
            };
            text.push_str(&format!(
                "\nEst. net savings {} · Cache {} · Compaction {}\nCompared with uncached, uncompacted input at conservative API rates.",
                signed(net),
                signed(cache),
                signed(compact)
            ));
        }
        text
    }
}
