//! Partition input tokens and price each category once.

// Rust guideline compliant 2026-08-12

pub(super) fn split(input: u64, cached: u64, written: u64, extended: u64) -> Option<[u64; 4]> {
    Some([
        input.checked_sub(cached)?.checked_sub(written)?,
        cached,
        written.checked_sub(extended)?,
        extended,
    ])
}
