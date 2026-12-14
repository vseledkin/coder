//! Unfinished appearance reports checked against Coder.Terminal in Lean.

// Rust guideline compliant 2026-08-12

pub(super) fn cut(
    recognized: usize,
    paused: Option<usize>,
    boundary: bool,
    timeout: bool,
    invalid: bool,
) -> Option<usize> {
    if boundary || timeout && invalid && paused.is_some() {
        Some(recognized.min(paused.unwrap_or(recognized)))
    } else {
        None
    }
}
