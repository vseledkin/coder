//! Emit actual public API results only, without access to expected values.

// Rust guideline compliant 2026-08-12

use usage_accounting::{Snapshot, Usage, estimate, restore};

fn cost(input: u64, cached: Option<u64>, written: u64, extended: u64, output: u64) -> Option<u64> {
    estimate(Usage {
        input,
        cached,
        written,
        extended,
        output,
    })
}

fn replay(total: u64, covered: usize, journal: &[u64]) -> Option<u64> {
    restore(Snapshot { total, covered }, journal)
}

fn main() {
    let rows = [
        cost(10, Some(6), 0, 0, 2),
        cost(12, Some(0), 8, 3, 1),
        cost(9, None, 0, 0, 1),
        cost(128, Some(0), 0, 0, 1),
        replay(18, 2, &[11, 7, 13]),
        cost(129, Some(80), 25, 5, 2),
        cost(0, Some(0), 0, 0, 0),
        cost(4, Some(3), 2, 0, 0),
        cost(5, Some(0), 2, 3, 0),
        replay(0, 0, &[11, 7]),
        replay(18, 2, &[11, 7]),
        cost(9, Some(0), 0, 0, 1),
        cost(127, Some(0), 0, 0, 1),
        cost(14, Some(4), 8, 8, 3),
    ];
    println!("{:?}", rows.map(|v| v.into_iter().collect::<Vec<_>>()));
}
