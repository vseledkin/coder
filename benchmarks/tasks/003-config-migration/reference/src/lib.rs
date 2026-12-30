//! Migrate a base document with an optional profile, both UTF-8 text.
//!
//! Ignore blank lines and lines starting with # after trimming. Split each
//! remaining line at its first '=' and trim both sides. No empty values,
//! repeated keys within a document or unknown keys except extensions named
//! x_ followed by one or more ASCII letters, digits or underscores. Extension
//! values are opaque strings. Numbers use ASCII decimal digits only. Booleans
//! are exactly true or false. An empty document supplies no overrides.
//!
//! Canonical output has one key=value per line including a final newline:
//! timeout_ms, attempts, enabled, ttl (defaults 30000, 3, true, 300), then
//! extension names in ascending byte order. No aliases, comments or padding.

// Rust guideline compliant 2026-08-12

mod document;
mod layer;

/// A document could not be migrated.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Invalid;

/// Return the canonical configuration for these documents.
///
/// # Errors
/// Returns `Invalid` for a malformed document or invalid setting.
pub fn migrate(base: &str, profile: &str) -> Result<String, Invalid> {
    let mut state = layer::Settings::default();
    state.apply(document::parse(base)?, false)?;
    state.apply(document::parse(profile)?, true)?;
    Ok(state.render())
}
