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
    total: u64,
    parts: [u64; 4],
}

impl Input {
    pub(crate) fn new(total: u64, cached: u64, written: u64, extended: u64) -> Option<Self> {
        Some(Self {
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
        Self::new(total, cached, written, extended)
    }

    pub(super) fn cached(&self) -> u64 {
        self.parts[1]
    }

    pub(super) fn written(&self) -> u64 {
        self.parts[2] + self.parts[3]
    }

    pub(crate) fn estimate(&self, pricing: &Value, output: u64) -> Option<f64> {
        let tier = if !pricing["long"].is_null() && self.total > threshold(pricing)? {
            &pricing["long"]
        } else {
            pricing
        };
        partition::charge(self.parts, output, rates(tier)?)
    }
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
