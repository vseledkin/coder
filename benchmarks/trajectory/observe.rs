//! Compare matched policy costs across complete archived repetitions.

// Rust guideline compliant 2026-08-12

use super::{Archive, EFFORT, Grade, MODEL, POLICIES};
use anyhow::{Context, Result, ensure};
use serde::Serialize;
use serde_json::{Value, json};
use std::collections::HashSet;

#[derive(Clone, Default, Serialize)]
pub(super) struct Usage {
    input: u64,
    cached_reads: u64,
    writes: u64,
    output: u64,
    peak_input: u64,
    provider_quotes: usize,
    logged_usd: f64,
    provider_seconds: f64,
}

impl Usage {
    pub(super) fn record(&mut self, row: &Value) -> Option<()> {
        let input = row["input_tokens"].as_u64()?;
        self.input = self.input.checked_add(input)?;
        self.peak_input = self.peak_input.max(input);
        self.cached_reads = self
            .cached_reads
            .checked_add(row["cached_tokens"].as_u64()?)?;
        self.writes = self
            .writes
            .checked_add(row["cache_write_tokens"].as_u64()?)?;
        self.output = self.output.checked_add(row["output_tokens"].as_u64()?)?;
        self.logged_usd += row["cost_usd"].as_f64()?;
        self.provider_quotes += usize::from(row["provider_cost_usd"].as_f64().is_some());
        self.provider_seconds += row["latency_s"].as_f64().filter(|s| *s >= 0.)?;
        (self.provider_seconds.is_finite() && self.logged_usd.is_finite()).then_some(())
    }
}

pub(super) fn compare(batches: &[Archive]) -> Result<Vec<Value>> {
    let mut sessions = HashSet::new();
    let mut fixtures = HashSet::new();
    let mut builds = HashSet::new();
    let mut profiles = HashSet::new();
    let mut rows = Vec::new();
    for policy in POLICIES {
        let mut successes = 0;
        let mut logged = 0.;
        let mut attempts = Vec::new();
        for batch in batches {
            let (plan, grade, evidence) = batch.check(policy)?;
            ensure!(sessions.insert(plan.session), "Repeated session");
            fixtures.insert(plan.fixture.context("Missing fixture fingerprint")?);
            builds.insert(plan.binary);
            profiles.insert(plan.profile);
            ensure!(
                grade != Grade::Unscored && evidence.accounted(),
                "Incomplete attempt"
            );
            let usage = evidence.metrics().context("Incomplete metrics")?;
            successes += usize::from(grade == Grade::Passed);
            logged += usage.logged_usd;
            ensure!(logged.is_finite(), "Amount overflow");
            attempts.push(json!({"grade":grade,"outcome":evidence.outcome,"requests":evidence.requests.len(),"projections":evidence.projections,"usage":usage}));
        }
        ensure!(
            fixtures.len() == 1 && builds.len() == 1 && profiles.len() == 1,
            "Unmatched repetitions"
        );
        rows.push(json!({
            "profile":profiles.iter().next(),"model":MODEL, "effort":EFFORT, "policy":policy,
            "fixture_sha256":fixtures.iter().next(), "coder_sha256":builds.iter().next(),
            "attempts":attempts, "successes":successes, "logged_usd":logged,
            "logged_usd_per_success":(successes > 0).then(|| logged / successes as f64)
        }));
    }
    Ok(rows)
}
