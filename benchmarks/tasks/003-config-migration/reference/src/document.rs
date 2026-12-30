//! Parse one document without interpreting shadowed numbers.

// Rust guideline compliant 2026-08-12

use super::Invalid;
use std::collections::BTreeMap;

pub(super) type Fields<'a> = BTreeMap<&'a str, &'a str>;

pub(super) fn parse(text: &str) -> Result<Fields<'_>, Invalid> {
    let mut fields = Fields::new();
    for line in text.lines().map(str::trim) {
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let (key, value) = line.split_once('=').ok_or(Invalid)?;
        let (key, value) = (key.trim(), value.trim());
        let extension = key.strip_prefix("x_").is_some_and(|suffix| {
            !suffix.is_empty()
                && suffix
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        });
        if !extension
            && !matches!(
                key,
                "timeout_s" | "timeout_ms" | "attempts" | "retries" | "ttl" | "enabled"
            )
        {
            return Err(Invalid);
        }
        if value.is_empty() || fields.insert(key, value).is_some() {
            return Err(Invalid);
        }
    }
    Ok(fields)
}

pub(super) fn number(text: &str) -> Result<u64, Invalid> {
    if !text.bytes().all(|b| b.is_ascii_digit()) {
        return Err(Invalid);
    }
    text.parse().map_err(|_| Invalid)
}
