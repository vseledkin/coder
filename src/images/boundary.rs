//! Boundaries of an unquoted image name in ordinary terminal text.

// Rust guideline compliant 2026-08-12

fn separator(c: char) -> bool {
    c.is_whitespace() && !matches!(c, '\u{a0}' | '\u{202f}')
}

pub(super) fn ends_name(tail: &str) -> bool {
    tail.chars()
        .take_while(|c| !separator(*c))
        .all(|c| ",.;:)!?".contains(c))
}

pub(crate) fn starts_drop(left: &str) -> bool {
    let prefix = left.strip_suffix('@').unwrap_or(left);
    prefix.is_empty() || prefix.ends_with(separator) && !prefix.ends_with("\\ ")
}
