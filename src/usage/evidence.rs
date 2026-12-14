//! Saved usage policy checked against Coder.Accounting in Lean.

// Rust guideline compliant 2026-08-12

use serde_json::Value;

pub(crate) fn amount(value: &Value) -> Option<f64> {
    value.as_f64().filter(|n| n.is_finite() && *n >= 0.0)
}

pub(crate) fn complete(meta: &Value, empty: bool) -> bool {
    meta.get("usage_complete").is_none_or(|v| v == true)
        && meta.get("input_tokens").map_or(empty, Value::is_u64)
        && meta.get("output_tokens").map_or(empty, Value::is_u64)
}

pub(crate) fn priced(meta: &Value, empty: bool) -> bool {
    meta.get("cost_known").is_none_or(|v| v == true)
        && meta.get("cost_usd").map_or(empty, |v| amount(v).is_some())
        && meta
            .get("cost_limit_extra_usd")
            .is_none_or(|v| amount(v).is_some())
}
