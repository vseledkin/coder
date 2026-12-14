//! Validate the tool result before displaying it or saving media.

// Rust guideline compliant 2026-08-12

use super::field;
use anyhow::{Result, bail};
use serde_json::Value;

fn valid_part(part: &Value) -> bool {
    match field(part, "type") {
        Some("text") => part["text"].is_string(),
        Some(_) => true,
        None => false,
    }
}

pub(super) fn failed(result: &Value) -> Result<bool> {
    let valid = match result.get("content") {
        Some(Value::Array(parts)) => parts.iter().all(valid_part),
        None => result["structuredContent"].is_object(),
        _ => false,
    };
    match (valid, result.get("isError")) {
        (true, None) => Ok(false),
        (true, Some(Value::Bool(false))) => Ok(false),
        (true, Some(Value::Bool(true))) => Ok(true),
        _ => bail!("Invalid tools/call result"),
    }
}
