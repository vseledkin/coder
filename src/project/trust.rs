//! Keep unknown folder decisions separate from an explicit refusal.

// Rust guideline compliant 2026-08-12

use serde_json::{Value, json};

pub(super) fn decision(settings: &Value, key: &str) -> Option<bool> {
    match settings["projects"][key].as_str()? {
        "trusted" => Some(true),
        "untrusted" => Some(false),
        _ => None,
    }
}

pub(super) fn record(settings: &mut Value, key: &str, trusted: bool) -> &'static str {
    let projects = &mut settings["projects"];
    if !projects.is_object() {
        *projects = json!({});
    }
    let level = if trusted { "trusted" } else { "untrusted" };
    projects[key] = json!(level);
    level
}
