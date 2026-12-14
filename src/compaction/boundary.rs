//! Native transcript cut policy checked against Coder.Pairs in Lean.

// Rust guideline compliant 2026-08-12

pub(super) fn eligible(
    pending: bool,
    result: bool,
    user: bool,
    assistant: bool,
    continuation: bool,
) -> bool {
    !pending && !result && (user || assistant && !continuation)
}
