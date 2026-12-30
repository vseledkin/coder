//! Price deterministic host checkpoints against a verified submitted prefix.
//!
//! Only the first call gets the last observed reads. Later demand is a
//! hypothetical fully warm replay on each branch, not measured cache reuse.

// Rust guideline compliant 2026-08-12

use super::{Anchor, Decision, Forecast, Report, Route, Session, history_digest, tokens};
use crate::{
    agent::context::{Policy, lengths},
    compaction,
    usage::{cache_quotes, checkpoint::Score, checkpoint_cost},
};
use serde_json::Value;

// Match the explicit offline prior and cap. Economic uses only the prior.
const PRIOR_TAIL: u64 = 7;
const MAX_TAIL: u64 = 31;

fn tails(s: &Session, mode: Policy) -> Vec<u64> {
    let mut samples = vec![PRIOR_TAIL];
    if mode == Policy::Adaptive {
        let age = s.extra["adaptive_age"].as_u64().unwrap_or(0);
        samples.extend(
            lengths(s)
                .into_iter()
                .filter(|n| *n > age)
                .map(|n| (n - age - 1).min(MAX_TAIL)),
        );
    }
    samples
}

fn price(
    s: &Session,
    mode: Policy,
    old: &Anchor,
    tail: u64,
    removed: u64,
    f: &mut Forecast,
) -> Option<Decision> {
    let (total, read, writes) = old.usage?;
    let hits = read?;
    let n = total.checked_add(tail)?;
    let after = n.checked_sub(removed)?;
    let pricing = &s.meter.pricing;
    let [a, b] = cache_quotes(pricing, n, hits, writes, after)?;
    f.keep_input_picousd = Some(a);
    f.rewrite_input_picousd = Some(b);
    let output = old.output?;
    let keep = checkpoint_cost(pricing, n, hits, output)?;
    let reset = checkpoint_cost(pricing, after, 0, output)?;
    let samples = tails(s, mode);
    let risk = u32::from(mode == Policy::Adaptive);
    let score = Score::compare(keep, reset, &samples)?;
    f.samples = Some(samples.len());
    f.additional_calls = Some(samples.iter().sum());
    f.risk_weight = Some(risk);
    // These are sums over the same denominator, not actual provider charges.
    f.keep_sum_picousd = Some(score.keep.try_into().ok()?);
    f.reset_sum_picousd = Some(score.reset.try_into().ok()?);
    f.downside_sum_picousd = Some(score.downside.try_into().ok()?);
    Some(if score.wins(risk)? {
        Decision::Rewrite
    } else {
        Decision::Preserve
    })
}

fn pressure(s: &Session, r: &Route, instructions: &str, n: u64) -> bool {
    let tools = if s.record.agent {
        tokens(&[crate::shell::spec()])
    } else {
        0
    };
    let overhead = tools.saturating_add((instructions.chars().count() as u64).div_ceil(4));
    compaction::Policy::projection_limit(s, r)
        .is_some_and(|limit| n.saturating_add(overhead) > limit)
}

fn raw(s: &Session, mut report: Report) -> (Vec<Value>, Report) {
    report.projected_tokens = report.original_tokens;
    report.changes.clear();
    (s.items.clone(), report)
}

pub(super) fn project(
    s: &Session,
    r: &Route,
    mode: Policy,
    previous: Option<&Anchor>,
    instructions: &str,
    recall: bool,
) -> (Vec<Value>, Report) {
    let (candidate, mut report) = super::super::project(&r.provider, &s.items);
    if recall {
        report.cache.decision = Decision::Recall;
        return raw(s, report);
    }
    if report.fallback {
        return (candidate, report);
    }
    let prior = previous.filter(|old| {
        old.mode == Some(mode)
            && s.items
                .get(..old.count)
                .is_some_and(|p| history_digest(p) == old.raw)
    });
    let Some(old) = prior else {
        if pressure(s, r, instructions, report.original_tokens)
            && report.projected_tokens < report.original_tokens
        {
            report.cache.decision = Decision::Capacity;
            return (candidate, report);
        }
        // Only optimize a never-submitted view here. Stale scope, edits or
        // an undecodable anchor do not establish that rewriting is cheap.
        if mode != Policy::Economic && s.extra["core_anchor"].is_null() {
            return (candidate, report);
        }
        return raw(s, report);
    };
    let cut = if mode == Policy::Economic {
        s.items.len()
    } else {
        old.count
    };
    let (stable, mut held) =
        super::super::project_locked(&r.provider, &s.items, Some((cut, &old.links)));
    if held.fallback || history_digest(&stable[..old.count]) != old.sent {
        return raw(s, report);
    }
    let mut f = Forecast::default();
    if let Some((_, hits, writes)) = old.usage {
        f.previous_cached_tokens = hits;
        f.previous_write_tokens = Some(writes);
    }
    let removed = held
        .projected_tokens
        .saturating_sub(report.projected_tokens);
    f.decision = if removed == 0 {
        Decision::NoConflict
    } else if pressure(s, r, instructions, held.projected_tokens) {
        Decision::Capacity
    } else if mode == Policy::CacheFirst {
        Decision::Preserve
    } else {
        price(s, mode, old, tokens(&stable[old.count..]), removed, &mut f)
            .unwrap_or(Decision::Unpriced)
    };
    if matches!(f.decision, Decision::Rewrite | Decision::Capacity) {
        report.cache = f;
        (candidate, report)
    } else {
        f.deferred_changes = report.changes.len().saturating_sub(held.changes.len());
        held.cache = f;
        (stable, held)
    }
}
