//! Usage repair: reference files, injected defects and held-out observations.

// Rust guideline compliant 2026-08-12

use super::Driver;
const PROMPT: &str = include_str!("prompt.txt");
const PROBE: &str = include_str!("probe.rs");
const FILES: &[(&str, &str)] = &[
    ("Cargo.toml", include_str!("reference/Cargo.toml")),
    ("Cargo.lock", include_str!("reference/Cargo.lock")),
    (
        "tests/accounting.rs",
        include_str!("reference/tests/accounting.rs"),
    ),
    (
        "tests/integration.rs",
        include_str!("reference/tests/integration.rs"),
    ),
    ("src/lib.rs", include_str!("reference/src/lib.rs")),
    (
        "src/partition.rs",
        include_str!("reference/src/partition.rs"),
    ),
    ("src/pricing.rs", include_str!("reference/src/pricing.rs")),
    ("src/ledger.rs", include_str!("reference/src/ledger.rs")),
    ("src/report.rs", include_str!("reference/src/report.rs")),
];

// The first five probes each isolate one of these mutations, in order.
const DEFECTS: &[(&str, &str, &str)] = &[
    ("src/partition.rs", "input.checked_sub(cached)?", "input"),
    (
        "src/partition.rs",
        "written.checked_sub(extended)?",
        "written",
    ),
    ("src/report.rs", "u.cached?", "u.cached.unwrap_or_default()"),
    ("src/pricing.rs", "input > 128", "input >= 128"),
    (
        "src/ledger.rs",
        "snapshot.covered;",
        "snapshot.covered.saturating_sub(1);",
    ),
];

// Independently checked against Coder.usageRepair in the conformance gate.
const EXPECTED: &[&[u64]] = &[
    &[46],
    &[85],
    &[],
    &[524],
    &[31],
    &[722],
    &[0],
    &[],
    &[],
    &[18],
    &[18],
    &[48],
    &[520],
    &[120],
];

pub(crate) static USAGE: Driver = Driver {
    earlier: &[],
    prompt: PROMPT,
    probe: PROBE,
    files: FILES,
    defects: DEFECTS,
    expected: EXPECTED,
};
