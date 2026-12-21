//! Compute metered charges and restore settled sessions in integer microcredits.

// Rust guideline compliant 2026-08-12

mod ledger;
mod partition;
mod pricing;
mod report;

#[doc(inline)]
pub use ledger::{Snapshot, restore};
#[doc(inline)]
pub use report::{Usage, estimate};
