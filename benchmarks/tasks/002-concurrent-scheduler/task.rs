//! Pinned FIFO scheduler with eight independently detectable regressions.

// Rust guideline compliant 2026-08-12

use super::task::Driver;
const QUEUE: &str = "src/queue.rs";
const SETTLE: &str = "src/settlement.rs";

pub(super) static SCHEDULER: Driver = Driver {
    earlier: &[],
    prompt: include_str!("prompt.txt"),
    probe: include_str!("probe.rs"),
    files: &[
        ("Cargo.toml", include_str!("reference/Cargo.toml")),
        ("Cargo.lock", include_str!("reference/Cargo.lock")),
        (
            "tests/lifecycle.rs",
            include_str!("reference/tests/lifecycle.rs"),
        ),
        (
            "tests/concurrent.rs",
            include_str!("reference/tests/concurrent.rs"),
        ),
        ("src/lib.rs", include_str!("reference/src/lib.rs")),
        (QUEUE, include_str!("reference/src/queue.rs")),
        (SETTLE, include_str!("reference/src/settlement.rs")),
    ],
    defects: &[
        (QUEUE, "|| self.ready.iter().any(|job| job.id == id)", ""),
        (QUEUE, "pop_front()", "pop_back()"),
        (
            SETTLE,
            "self.ready.retain(|job| job.id != id);",
            "self.ready.clear();",
        ),
        (SETTLE, "!active && !queued", "active || !queued"),
        (
            SETTLE,
            "self.running.get(&lease.id) != Some(&lease.attempt)",
            "!self.running.contains_key(&lease.id)",
        ),
        (QUEUE, "push_back(next)", "push_front(next)"),
        (
            SETTLE,
            "self.retire(lease.id, Event::Finished(lease.id))",
            "self.events.push(Event::Finished(lease.id));\n        self.retire(lease.id, Event::Finished(lease.id))",
        ),
        (
            SETTLE,
            "std::mem::take(&mut self.events)",
            "self.events.clone()",
        ),
    ],
    expected: &[
        &[7],
        &[9],
        &[3, 8],
        &[42],
        &[],
        &[8, 4],
        &[41],
        &[1, 0],
        &[32, 91],
        &[],
        &[41],
        &[],
        &[],
        &[41],
        &[1],
        &[1, 1],
    ],
};
