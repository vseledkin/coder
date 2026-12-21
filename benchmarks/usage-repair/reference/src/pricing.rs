//! Select one rate card per request, using the full input context.
//!
//! Through 128 input tokens: plain 4, read 1, short 6, extended 9, output 12.
//! Above 128 input tokens: plain 8, read 2, short 12, extended 18, output 20.

// Rust guideline compliant 2026-08-12

pub(super) fn charge(input: u64, parts: [u64; 4], output: u64) -> Option<u64> {
    let rates = if input > 128 {
        [8, 2, 12, 18, 20]
    } else {
        [4, 1, 6, 9, 12]
    };
    parts
        .into_iter()
        .chain([output])
        .zip(rates)
        .try_fold(0_u64, |sum, (tokens, rate)| {
            sum.checked_add(tokens.checked_mul(rate)?)
        })
}
