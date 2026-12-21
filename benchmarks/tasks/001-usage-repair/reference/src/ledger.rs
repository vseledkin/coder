//! Recover a settled total from a checkpoint and the full ordered journal.

// Rust guideline compliant 2026-08-12

/// An already settled prefix of the payment journal.
#[derive(Debug, Clone, Copy)]
pub struct Snapshot {
    /// Number of journal entries already included in the total.
    pub covered: usize,
    /// Microcredits paid for the covered entries.
    pub total: u64,
}

/// Apply uncovered charges once, returning None for a short journal or overflow.
pub fn restore(snapshot: Snapshot, journal: &[u64]) -> Option<u64> {
    let start = snapshot.covered;
    journal
        .get(start..)?
        .iter()
        .try_fold(snapshot.total, |sum, &amount| sum.checked_add(amount))
}
