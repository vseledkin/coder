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

pub(super) fn charge(parts: [u64; 4], output: u64, rates: [f64; 5]) -> Option<f64> {
    if !rates.iter().all(|rate| rate.is_finite() && *rate >= 0.0) {
        return None;
    }
    let [plain, cached, short, extended] = parts;
    let total = [plain, cached, short, extended, output]
        .into_iter()
        .zip(rates)
        .map(|(tokens, rate)| tokens as f64 * rate)
        .sum::<f64>();
    total.is_finite().then_some(total)
}
