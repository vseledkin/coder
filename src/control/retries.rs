//! Decode request, stream and reconnect settings before contacting a provider.

// Rust guideline compliant 2026-08-12

use anyhow::{Context, Result, ensure};
use serde_json::Value;
use std::time::Duration;

fn count(settings: &Value, key: &str, default: u64) -> Result<u64> {
    let value = &settings[key];
    if value.is_null() {
        return Ok(default);
    }
    let n = value
        .as_i64()
        .map(i128::from)
        .or_else(|| value.as_u64().map(i128::from))
        .or_else(|| value.as_str()?.trim().parse().ok())
        .with_context(|| format!("{key} must be an integer"))?;
    Ok(n.clamp(0, 100) as u64)
}

fn number(settings: &Value, key: &str) -> Result<Option<f64>> {
    let value = &settings[key];
    if value.is_null() {
        return Ok(None);
    }
    let n = value
        .as_f64()
        .or_else(|| value.as_str()?.trim().parse().ok())
        .filter(|n| n.is_finite() && *n >= 0.0)
        .with_context(|| format!("{key} must be a finite nonnegative number"))?;
    Ok(Some(n))
}

pub(super) fn configure(control: &mut super::Control, settings: &Value) -> Result<()> {
    let requests = count(settings, "request_max_retries", 4)?;
    let streams = count(settings, "stream_max_retries", 5)?;
    let budget = number(settings, "retry_budget_s")?
        .map(Duration::try_from_secs_f64)
        .transpose()
        .context("retry_budget_s exceeds the supported duration")?;
    let idle_ms = number(settings, "stream_idle_timeout_ms")?.unwrap_or(300_000.);
    let reconnect = &settings["unbounded_connection_retries"];
    ensure!(
        reconnect.is_null() || reconnect.is_boolean(),
        "unbounded_connection_retries must be true or false"
    );
    control.retries = requests;
    control.stream_retries = streams;
    control.budget = budget;
    control.idle = Duration::from_secs_f64(idle_ms.clamp(1., 3_600_000.) / 1000.);
    control.reconnect = reconnect != false;
    Ok(())
}
