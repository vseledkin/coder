//! Compare already-priced checkpoint paths across paired stopping times.
//!
//! Charges use one common integer unit. The first demand includes all
//! one-time costs; each sample counts additional demands, not total calls.

// Rust guideline compliant 2026-08-12

#[derive(Clone, Copy)]
pub(crate) struct PathCost {
    pub(crate) first: u64,
    pub(crate) later: u64,
}

impl PathCost {
    fn total(self, tail: u64) -> Option<u128> {
        u128::from(self.first).checked_add(u128::from(tail) * u128::from(self.later))
    }
}

#[derive(Default)]
pub(crate) struct Score {
    pub(crate) keep: u128,
    pub(crate) reset: u128,
    pub(crate) downside: u128,
}

impl Score {
    pub(crate) fn compare(keep: PathCost, reset: PathCost, tails: &[u64]) -> Option<Self> {
        if tails.is_empty() {
            return None;
        }
        let mut score = Self::default();
        for &tail in tails {
            let a = keep.total(tail)?;
            let b = reset.total(tail)?;
            score.keep = score.keep.checked_add(a)?;
            score.reset = score.reset.checked_add(b)?;
            // Only the loss at this stopping time is truncated, never net gain.
            score.downside = score.downside.checked_add(b.saturating_sub(a))?;
        }
        Some(score)
    }

    pub(crate) fn wins(&self, weight: u32) -> Option<bool> {
        let penalty = self.downside.checked_mul(u128::from(weight))?;
        Some(self.reset.checked_add(penalty)? < self.keep)
    }
}
