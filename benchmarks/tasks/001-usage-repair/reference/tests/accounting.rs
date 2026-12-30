//! Customer-visible pricing examples.

// Rust guideline compliant 2026-08-12

use usage_accounting::{Usage, estimate};

#[test]
fn cold_input_and_output() {
    let usage = Usage {
        input: 10,
        cached: Some(0),
        written: 0,
        extended: 0,
        output: 1,
    };
    assert_eq!(estimate(usage), Some(52));
}

#[test]
fn mixed_cache_request() {
    let usage = Usage {
        input: 20,
        cached: Some(7),
        written: 6,
        extended: 2,
        output: 1,
    };
    assert_eq!(estimate(usage), Some(89));
}
