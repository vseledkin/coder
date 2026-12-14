//! Choose one Chat Completions alternative before processing any deltas.

// Rust guideline compliant 2026-08-12

use anyhow::{Context, Result, ensure};
use serde_json::Value;

/// Usage-only packets and packets containing only later choices have no primary.
/// A gateway can omit the index when it supplies just one choice.
pub(crate) fn primary(packet: &Value) -> Result<Option<usize>> {
    let Some(choices) = packet["choices"].as_array() else {
        return Ok(None);
    };
    let mut position = None;
    for (slot, choice) in choices.iter().enumerate() {
        let index = match choice.get("index") {
            None if choices.len() == 1 => 0,
            Some(value) => value.as_u64().context("Invalid chat choice index")?,
            None => anyhow::bail!("Missing chat choice index"),
        };
        if index == 0 {
            ensure!(position.is_none(), "Duplicate primary chat choice");
            position = Some(slot);
        }
    }
    Ok(position)
}
