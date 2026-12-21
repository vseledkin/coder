//! Recover a metered session across a restart.

// Rust guideline compliant 2026-08-12

use usage_accounting::{Snapshot, Usage, estimate, restore};

#[test]
fn resume_after_first_charge() {
    let usage = Usage {
        input: 1,
        cached: Some(0),
        written: 0,
        extended: 0,
        output: 1,
    };
    let amount = estimate(usage).expect("complete counters");
    let snap = Snapshot {
        covered: 1,
        total: amount,
    };
    assert_eq!(restore(snap, &[amount, 15]), Some(31));
}
