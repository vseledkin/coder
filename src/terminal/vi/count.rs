//! Combine normal-mode operator and motion counts.

// Rust guideline compliant 2026-08-12

// Limit work per keystroke, including counts supplied on both sides of an operator.
const LIMIT: usize = 999;

pub(super) fn digit(value: usize, next: usize) -> usize {
    (value * 10 + next).min(LIMIT)
}

pub(super) fn combine(operator: usize, motion: usize) -> usize {
    (operator.max(1) * motion.max(1)).min(LIMIT)
}
