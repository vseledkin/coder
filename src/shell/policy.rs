//! Pure manual shell gates checked against Coder.Manual in Lean.

// Rust guideline compliant 2026-08-12

pub(super) fn may_run(granted: bool, available: bool) -> bool {
    granted && available
}

pub(super) fn may_share(private: bool, killed: bool, cancelled: bool) -> bool {
    !private && !killed && !cancelled
}
