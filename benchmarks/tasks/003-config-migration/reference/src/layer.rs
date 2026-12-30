//! Resolve one layer at a time and write a deterministic settings file.

// Rust guideline compliant 2026-08-12

use super::{
    Invalid,
    document::{Fields, number},
};
use std::collections::BTreeMap;

pub(super) struct Settings {
    millis: u64,
    attempts: u64,
    enabled: bool,
    ttl: u64,
    extensions: BTreeMap<String, String>,
}

impl Default for Settings {
    fn default() -> Self {
        Self {
            millis: 30000,
            attempts: 3,
            enabled: true,
            ttl: 300,
            extensions: BTreeMap::new(),
        }
    }
}

fn select<'a>(fields: &Fields<'a>, modern: &str, legacy: &str) -> Option<(&'a str, bool)> {
    let new = fields.get(modern).map(|&v| (v, false));
    let old = fields.get(legacy).map(|&v| (v, true));
    new.or(old)
}

impl Settings {
    pub(super) fn apply(&mut self, fields: Fields<'_>, profile: bool) -> Result<(), Invalid> {
        if let Some((value, seconds)) = select(&fields, "timeout_ms", "timeout_s") {
            let n = number(value)?;
            self.millis = if seconds {
                n.checked_mul(1000).ok_or(Invalid)?
            } else {
                n
            };
        }
        if let Some((value, retries)) = select(&fields, "attempts", "retries") {
            self.attempts = number(value)?
                .checked_add(u64::from(retries))
                .ok_or(Invalid)?;
        }
        if let Some(value) = fields.get("enabled") {
            self.enabled = value.parse().map_err(|_| Invalid)?;
        }
        if let Some(value) = fields.get("ttl") {
            self.ttl = number(value)?;
        }
        if !(1..=86_400_000).contains(&self.millis)
            || !(1..=10).contains(&self.attempts)
            || !(1..=86_400).contains(&self.ttl)
        {
            return Err(Invalid);
        }
        for (key, value) in fields {
            if key.starts_with("x_") {
                if profile || !self.extensions.contains_key(key) {
                    self.extensions.insert(key.to_owned(), value.to_owned());
                }
            }
        }
        Ok(())
    }
    pub(super) fn render(&self) -> String {
        let mut out = format!(
            "timeout_ms={}\nattempts={}\nenabled={}\nttl={}\n",
            self.millis, self.attempts, self.enabled, self.ttl
        );
        for (key, value) in &self.extensions {
            out.push_str(&format!("{key}={value}\n"));
        }
        out
    }
}
