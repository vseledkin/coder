//! Checkpoint selection checked against Coder.Journal in Lean.

// Rust guideline compliant 2026-08-12

pub(super) enum Recovery {
    Stale,
    Legacy,
    Restore(u64, u64),
}

pub(super) fn select(
    current: u64,
    pending: u64,
    tools: Option<u64>,
    bash: Option<u64>,
) -> Recovery {
    match (current == pending, tools, bash) {
        (false, _, _) => Recovery::Stale,
        (true, Some(t), Some(b)) => Recovery::Restore(t, b),
        _ => Recovery::Legacy,
    }
}
