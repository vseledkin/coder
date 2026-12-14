//! Input permissions checked against Coder.Steering in Lean.

// Rust guideline compliant 2026-08-12

use super::{Input, Origin};

impl Input {
    pub(crate) fn queued_text(&self) -> bool {
        matches!(self.origin, Origin::Queued | Origin::Shell)
    }

    pub(super) fn withdrawable(&self) -> bool {
        matches!(self.origin, Origin::Queued)
    }

    pub(crate) fn shell_output(&self) -> bool {
        matches!(self.origin, Origin::Shell)
    }

    pub(crate) fn attachments(&self) -> Option<&crate::images::Drops> {
        matches!(self.origin, Origin::Draft).then_some(&self.drops)
    }
}
