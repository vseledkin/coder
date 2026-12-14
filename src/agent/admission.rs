//! Session spending policy checked against Coder.Spending in Lean.

// Rust guideline compliant 2026-08-12

pub(super) enum Decision {
    Allow,
    Unknown,
    Reached(f64),
}

pub(super) fn decide(cap: Option<f64>, spent: Option<f64>) -> Decision {
    match (cap, spent) {
        (None, _) => Decision::Allow,
        (Some(_), None) => Decision::Unknown,
        (Some(limit), Some(total)) if total < limit => Decision::Allow,
        (Some(limit), Some(_)) => Decision::Reached(limit),
    }
}
