//! Decide when imported usage observations describe the same charge.

// Rust guideline compliant 2026-08-12

/// Missing counters cannot establish equality. Count the first explicit zero.
pub(super) fn repeated(previous: Option<[u64; 4]>, current: Option<[u64; 4]>) -> bool {
    previous.is_some() && previous == current
}

/// For one message ID and request ID, keep the latest complete observation.
pub(super) fn replace(previous_complete: bool, current_complete: bool) -> bool {
    !previous_complete || current_complete
}
