//! Normalize provider cache counters and choose the applicable price tier.

// Rust guideline compliant 2026-08-12

use super::{evidence::amount, partition};
use serde_json::Value;

fn count(value: &Value) -> Option<u64> {
    if value.is_null() {
        Some(0)
    } else {
        value.as_u64()
    }
}

/// Anthropic reports cache hits and writes separately from uncached input.
pub(crate) fn context_input(u: &Value) -> Option<u64> {
    u["input_tokens"]
        .as_u64()
        .or_else(|| u["prompt_tokens"].as_u64())?
        .checked_add(count(&u["cache_read_input_tokens"])?)?
        .checked_add(count(&u["cache_creation_input_tokens"])?)
}

/// A valid split of total input into plain, cached, short and extended writes.
pub(crate) struct Input {
    pub(super) measured: bool,
    pub(super) total: u64,
    pub(super) parts: [u64; 4],
}

impl Input {
    /// Quote a planner request in exact integer units, rejecting overflow.
    pub(crate) fn quote_units(&self, output: u32, rates: [u32; 5]) -> Option<u64> {
        let [plain, cached, short, long] = self.parts;
        [plain, cached, short, long, output.into()]
            .into_iter()
            .zip(rates)
            .try_fold(0u64, |sum, (n, rate)| {
                sum.checked_add(n.checked_mul(u64::from(rate))?)
            })
    }

    pub(crate) fn new(total: u64, cached: u64, written: u64, extended: u64) -> Option<Self> {
        Some(Self {
            measured: true,
            total,
            parts: partition::split(total, cached, written, extended)?,
        })
    }

    pub(super) fn read(u: &Value, total: u64) -> Option<Self> {
        let details = if u["input_tokens_details"].is_null() {
            &u["prompt_tokens_details"]
        } else {
            &u["input_tokens_details"]
        };
        let writes = &details["cache_write_tokens_details"];
        if [details, writes]
            .iter()
            .any(|v| !v.is_null() && !v.is_object())
        {
            return None;
        }
        // Some Chat Completions gateways leave a zero in the standard
        // field and provide the actual hit count in prompt_cache_hit_tokens.
        let mut cached = count(&details["cached_tokens"])?;
        if cached == 0 {
            cached = count(&u["prompt_cache_hit_tokens"])?;
        }
        if cached == 0 {
            cached = count(&u["cache_read_input_tokens"])?;
        }
        let written = if details["cache_write_tokens"].is_null() {
            count(&u["cache_creation_input_tokens"])?
        } else {
            count(&details["cache_write_tokens"])?
        };
        let extended = count(&writes["ttl_12h_tokens"])?;
        if !writes["ttl_30m_tokens"].is_null()
            && count(&writes["ttl_30m_tokens"])?.checked_add(extended)? != written
        {
            return None;
        }
        let mut split = Self::new(total, cached, written, extended)?;
        split.measured = details["cached_tokens"].is_u64()
            || u["prompt_cache_hit_tokens"].is_u64()
            || u["cache_read_input_tokens"].is_u64();
        Some(split)
    }

    pub(super) fn cached(&self) -> u64 {
        self.parts[1]
    }

    pub(super) fn written(&self) -> u64 {
        self.parts[2] + self.parts[3]
    }

    pub(crate) fn estimate(&self, pricing: &Value, output: u64) -> Option<f64> {
        self.bill(pricing, output, false)
    }

    pub(super) fn bill(&self, pricing: &Value, output: u64, quoted: bool) -> Option<f64> {
        let tier = tier(pricing, self.total)?;
        // Preserve the legacy flat-rate billing contract. Synchronized
        // placeholders, however, are not published prices.
        if (self.cached() > 0 && tier["read_published"] == false)
            || (self.written() > 0 && tier["write_published"] == false)
        {
            return None;
        }
        let legacy_gap = tier["legacy_catalog"] == true
            && ((self.cached() > 0 && tier.get("cached_input").is_none())
                || (self.written() > 0 && tier.get("cache_write").is_none()));
        // Older clients used the flat table even alongside a quote. Keep
        // that historical subtotal only with independent billing evidence;
        // the spending limit also protects the full quote.
        if legacy_gap && !quoted {
            return None;
        }
        let estimate = partition::charge(self.parts, output, rates(tier)?)?;
        (!legacy_gap || estimate > 0.).then_some(estimate)
    }
}

/// Older synchronized catalogs filled omitted reads with zero and writes
/// with the input price. Ambiguous values require a new catalog observation.
pub(super) fn mark_legacy_catalog(prices: &mut Value) {
    fn mark(tier: &mut Value) {
        if !tier.is_object() || tier["per_million"].is_array() {
            return;
        }
        if tier.get("cached_input").is_none() || tier.get("cache_write").is_none() {
            tier["legacy_catalog"] = Value::Bool(true);
        }
        if tier.get("read_published").is_none() && tier["cached_input"].as_f64() == Some(0.) {
            tier["read_published"] = Value::Bool(false);
        }
        if tier.get("write_published").is_none() && tier["cache_write"] == tier["input"] {
            tier["write_published"] = Value::Bool(false);
        }
    }
    mark(prices);
    if let Some(long) = prices.get_mut("long") {
        mark(long);
    }
}

pub(super) fn published(tier: &Value) -> [bool; 2] {
    if tier.is_array() || tier["per_million"].is_array() {
        return [true, true];
    }
    [
        tier.get("cached_input").is_some() && tier["read_published"] != false,
        tier.get("cache_write").is_some() && tier["write_published"] != false,
    ]
}

pub(super) fn tier(pricing: &Value, input: u64) -> Option<&Value> {
    Some(
        if !pricing["long"].is_null() && input > threshold(pricing)? {
            &pricing["long"]
        } else {
            pricing
        },
    )
}

pub(super) fn threshold(pricing: &Value) -> Option<u64> {
    pricing
        .get("long_above")
        .map_or(Some(272_000), Value::as_u64)
}

pub(super) fn rates(tier: &Value) -> Option<[f64; 5]> {
    let [plain, read, write, out] = if tier.is_array() {
        per_million(tier)?
    } else if let Some(array) = tier.get("per_million") {
        per_million(array)?
    } else {
        let plain = amount(&tier["input"])?;
        [
            plain,
            tier.get("cached_input").map_or(Some(0.0), amount)?,
            tier.get("cache_write").map_or(Some(plain), amount)?,
            amount(&tier["output"])?,
        ]
    };
    // A 12-hour write defaults to twice the 30-minute rate.
    let extended = tier
        .get("cache_write_12h")
        .map_or(Some(2.0 * write), amount)?;
    Some([plain, read, write, extended, out])
}

/// The rate for ordinary input changes for the entire request above this count.
#[derive(Clone, Copy, Debug)]
pub(crate) struct PriceBreak {
    pub(crate) above: u64,
    pub(crate) increases: bool,
    pub(crate) multiplier: Option<f64>,
    pub(crate) reference: bool,
}

impl super::Meter {
    pub(crate) fn price_break(&self) -> Option<PriceBreak> {
        let long = self.pricing.get("long")?;
        let above = threshold(&self.pricing)?;
        if above == 0 || above >= self.window? {
            return None;
        }
        let base = rates(&self.pricing)?[0];
        let next = rates(long)?[0];
        if base == next {
            return None;
        }
        Some(PriceBreak {
            above,
            increases: next > base,
            reference: self.profile.reference,
            multiplier: (base > 0.).then(|| next / base).filter(|v| v.is_finite()),
        })
    }
}

fn per_million(array: &Value) -> Option<[f64; 4]> {
    let [plain, read, write, out] = array.as_array()?.as_slice() else {
        return None;
    };
    Some([amount(plain)?, amount(read)?, amount(write)?, amount(out)?].map(|n| n / 1_000_000.0))
}

/// Return normalized recent usage without treating missing reads as zero hits.
pub(crate) fn cache_sample(usage: &Value) -> Option<(u64, Option<u64>, u64)> {
    let total = context_input(usage)?;
    let input = Input::read(usage, total)?;
    Some((
        total,
        input.measured.then(|| input.cached()),
        input.written(),
    ))
}

/// Compare warm replay with a cold rewrite, in integer picodollars.
///
/// Output is held constant. An observed cache write needs a distinct forecast;
/// do not silently count it as a plain read. Use each request's own price tier.
pub(crate) fn cache_quotes(
    pricing: &Value,
    total: u64,
    hits: u64,
    writes: u64,
    after: u64,
) -> Option<[u64; 2]> {
    if writes != 0 || after > total || !published(tier(pricing, total)?)[0] {
        return None;
    }
    let price = |n, read| {
        let pico = (Input::new(n, read, 0, 0)?.estimate(pricing, 0)? * 1e12).round();
        // Integer comparisons should not depend on floating point rounding noise.
        (pico.is_finite() && pico < (1u64 << 53) as f64).then_some(pico as u64)
    };
    Some([price(total, hits)?, price(after, 0)?])
}

/// Forecast input and output in picodollars, refusing unpublished read rates.
/// Each branch uses its own tier. Only model write-free repeated demand.
pub(crate) fn checkpoint_cost(
    pricing: &Value,
    n: u64,
    hits: u64,
    out: u64,
) -> Option<super::checkpoint::PathCost> {
    if !published(tier(pricing, n)?)[0] {
        return None;
    }
    let price = |reads| {
        let usd = Input::new(n, reads, 0, 0)?.estimate(pricing, out)?;
        let pico = (usd * 1e12).round();
        (pico.is_finite() && pico < (1u64 << 53) as f64).then_some(pico as u64)
    };
    Some(super::checkpoint::PathCost {
        first: price(hits)?,
        later: price(n)?,
    })
}
