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

    pub(super) fn followup(lines: Vec<Input>) -> Option<Self> {
        if lines.is_empty() {
            return None;
        }
        let text = lines
            .iter()
            .map(|i| i.text.as_str())
            .collect::<Vec<_>>()
            .join("\n\n");
        let prompt = lines
            .iter()
            .map(Input::prompt)
            .collect::<Vec<_>>()
            .join("\n\n");
        Some(Input {
            text,
            origin: Origin::Followup(lines),
            expanded: Some(prompt),
            ..Default::default()
        })
    }
}
