//! Migration rollout: each intermediate submission has a versioned acceptance test.

// Rust guideline compliant 2026-08-12

use super::task::{Driver, Milestone};
const LAYER: &str = "src/layer.rs";
// The third final-state regression is the intended temporary bridge behavior.
const BRIDGE: Option<usize> = Some(2);
pub(super) static MIGRATION: Driver = Driver {
    earlier: &[
        Milestone {
            prompt: include_str!("milestones/1.txt"),
            test: include_str!("milestones/1.rs"),
            mutation: None,
        },
        Milestone {
            prompt: include_str!("milestones/2.txt"),
            test: include_str!("milestones/2.rs"),
            mutation: BRIDGE,
        },
        Milestone {
            prompt: include_str!("milestones/3.txt"),
            test: include_str!("milestones/3.rs"),
            mutation: BRIDGE,
        },
        Milestone {
            prompt: include_str!("milestones/4.txt"),
            test: include_str!("milestones/4.rs"),
            mutation: None,
        },
    ],
    prompt: include_str!("prompt.txt"),
    probe: include_str!("probe.rs"),
    files: &[
        ("Cargo.toml", include_str!("reference/Cargo.toml")),
        ("Cargo.lock", include_str!("reference/Cargo.lock")),
        (
            "tests/compatibility.rs",
            include_str!("reference/tests/compatibility.rs"),
        ),
        ("src/lib.rs", include_str!("reference/src/lib.rs")),
        ("src/document.rs", include_str!("reference/src/document.rs")),
        (LAYER, include_str!("reference/src/layer.rs")),
    ],
    defects: &[
        (LAYER, "checked_mul(1000)", "checked_mul(100)"),
        (
            LAYER,
            "checked_add(u64::from(retries))",
            "checked_add(u64::from(retries) * 2)",
        ),
        (LAYER, "new.or(old)", "old.or(new)"),
        (
            LAYER,
            "if let Some((value, seconds))",
            "if !profile && let Some((value, seconds))",
        ),
        (
            LAYER,
            "self.ttl = number(value)?;",
            "if self.enabled { self.ttl = number(value)?; }",
        ),
        (LAYER, "1..=86_400_000", "1..86_400_000"),
        (LAYER, "1..=10", "1..=11"),
        (
            LAYER,
            "self.enabled = value.parse().map_err(|_| Invalid)?;",
            "self.enabled = value.parse().map_err(|_| Invalid)?;\n            if profile { self.ttl = 300; }",
        ),
    ],
    expected: &[
        &[7000, 3, 1, 300],
        &[30000, 5, 1, 300],
        &[25, 3, 1, 300],
        &[3000, 3, 1, 300],
        &[30000, 3, 0, 91],
        &[86400000, 3, 1, 300],
        &[],
        &[30000, 3, 1, 9],
        &[30000, 3, 1, 300],
        &[30000, 10, 1, 300],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[30000, 2, 1, 300],
        &[30000, 1, 1, 75],
        &[9, 10, 1, 300],
        &[1, 1, 1, 86400],
        &[30000, 3, 0, 9],
    ],
};
