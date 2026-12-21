//! Convert a provider observation to a single estimated charge.

// Rust guideline compliant 2026-08-12

use crate::{partition, pricing};

/// Token counters for one completed request.
#[derive(Debug, Clone, Copy)]
pub struct Usage {
    /// All input, including reads and writes.
    pub input: u64,
    /// Measured cache hits, or None if not reported.
    pub cached: Option<u64>,
    /// Cache writes of both durations.
    pub written: u64,
    /// The portion of writes at the extended duration.
    pub extended: u64,
    /// All generated tokens, including reasoning.
    pub output: u64,
}

/// Return microcredits, or None for missing, inconsistent or overflowing usage.
pub fn estimate(u: Usage) -> Option<u64> {
    let cached = u.cached?;
    let parts = partition::split(u.input, cached, u.written, u.extended)?;
    pricing::charge(u.input, parts, u.output)
}
