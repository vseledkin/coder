//! Forecast capped remaining requests from previously completed attempts.
//!
//! Counts exclude the current certain request. The denominator includes one
//! fixed pseudo-observation. Convert to floating point only for diagnostics.

// Rust guideline compliant 2026-08-12

use super::{Action, Input, Mode, sample};
use anyhow::{Context, Result};
use serde_json::{Value, json};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Demand {
    pub(super) samples: u64,
    pub(super) future: u64,
}
impl Demand {
    pub(super) fn fixed(horizon: u32) -> Self {
        Self {
            samples: 1,
            future: u64::from(horizon - 1),
        }
    }
    pub(super) fn numerator(self, first: u64, repeated: u64) -> Result<u128> {
        let now = u128::from(self.samples) * u128::from(first);
        let later = u128::from(self.future) * u128::from(repeated);
        now.checked_add(later).context("Weighted charge overflow")
    }
    fn expected(self) -> f64 {
        1.0 + self.future as f64 / self.samples as f64
    }
}

#[derive(Default)]
struct Cohort {
    completed: Vec<u64>,
    age: u64,
}
impl Cohort {
    fn boundary(&mut self, success: bool) {
        if success && self.age > 0 {
            self.completed.push(self.age);
        }
        self.age = 0;
    }
    fn demand(&self, horizon: u32, prior: u32) -> Result<Demand> {
        let mut d = Demand::fixed(prior.min(horizon));
        for &length in &self.completed {
            if length > self.age {
                super::add(&mut d.samples, 1)?;
                super::add(
                    &mut d.future,
                    (length - self.age - 1).min(u64::from(horizon - 1)),
                )?;
            }
        }
        Ok(d)
    }
}

// Calibration runs after each observed result. The last attempt is censored
// at the replay cutoff; no label or fitted duration is inferred from the end.
#[derive(Default)]
pub(super) struct Tracker {
    history: Cohort,
    pending: Vec<(u64, Demand)>,
    predictions: usize,
    prior_only: usize,
    predicted_sum: f64,
    scored: usize,
    absolute_error: f64,
    fixed_error: f64,
    prior_error: f64,
}
impl Tracker {
    // next() already counted the pending call, but has not seen its outcome.
    pub(super) fn tails(&self, horizon: u32, prior: u32) -> Vec<u64> {
        let cap = u64::from(horizon - 1);
        std::iter::once(u64::from(prior - 1).min(cap))
            .chain(
                self.history
                    .completed
                    .iter()
                    .filter_map(|n| n.checked_sub(self.history.age).map(|x| x.min(cap))),
            )
            .collect()
    }
    pub(super) fn next(
        &mut self,
        boundary: Option<bool>,
        score: bool,
        horizon: u32,
        prior: u32,
    ) -> Result<Demand> {
        if let Some(success) = boundary {
            if success {
                for (age, d) in self.pending.drain(..) {
                    let realized = (self.history.age - age).min(u64::from(horizon)) as f64;
                    self.absolute_error += (realized - d.expected()).abs();
                    self.fixed_error += (realized - f64::from(horizon)).abs();
                    self.prior_error += (realized - f64::from(prior.min(horizon))).abs();
                    self.scored += 1;
                }
            } else {
                self.pending.clear();
            }
            self.history.boundary(success);
        }
        let demand = self.history.demand(horizon, prior)?;
        if score {
            self.predictions += 1;
            self.prior_only += usize::from(demand.samples == 1);
            self.predicted_sum += demand.expected();
            self.pending.push((self.history.age, demand));
        }
        super::add(&mut self.history.age, 1)?;
        Ok(demand)
    }
    pub(super) fn report(&self, prior: u32) -> Value {
        json!({"prior_calls":prior,"completed_samples":self.history.completed.len(),
            "prior_only":self.prior_only,"predictions":self.predictions,
            "mean_calls_including_current":(self.predictions>0).then(||self.predicted_sum/self.predictions as f64),
            "scored_calls":self.scored,
            "mae_calls":(self.scored>0).then(||self.absolute_error/self.scored as f64),
            "fixed_prior_mae_calls":(self.scored>0).then(||self.prior_error/self.scored as f64),
            "fixed_cap_mae_calls":(self.scored>0).then(||self.fixed_error/self.scored as f64)})
    }
}

pub(super) fn fixture() -> Result<Value> {
    let (mut c, h, _) = sample();
    let i = Input {
        growth: 0,
        spare: 0,
        pin: 0,
    };
    let mut result = Vec::new();
    let mut s = Cohort {
        completed: vec![1, 2, 3, 12],
        age: 2,
    };
    for n in 0..7 {
        let mut scenario = Cohort {
            completed: s.completed.clone(),
            age: s.age,
        };
        match n {
            2 => scenario.boundary(true),
            3 => scenario.boundary(false),
            4 => c.recovery = 1,
            5 => {
                c.recovery = 0;
                scenario = Cohort::default();
            }
            6 => {
                s.age = 2;
                scenario.age = s.age;
                c.horizon = 1;
            }
            _ => {}
        }
        let d = scenario.demand(c.horizon, 4)?;
        let keep = c.forecast(h, 0, Action::Keep, d)?;
        let change = c.forecast(h, 0, Action::Reset, d)?;
        result.push(json!([
            d.samples,
            d.future,
            keep,
            change,
            c.decide(Mode::Economic, h, i, d) as u8
        ]));
        if n == 0 {
            s.age += 1;
        }
    }
    Ok(json!(result))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_completed_attempts_affect_later_demand() -> Result<()> {
        let mut t = Tracker::default();
        for _ in 0..3 {
            assert_eq!(t.next(None, true, 32, 8)?, Demand::fixed(8));
        }
        assert_eq!(t.scored, 0);
        assert_eq!(t.next(Some(false), true, 32, 8)?, Demand::fixed(8));
        assert_eq!(t.scored, 0);
        assert_eq!(
            t.next(Some(true), true, 32, 8)?,
            Demand {
                samples: 2,
                future: 7
            }
        );
        assert_eq!(t.scored, 1);
        assert_eq!(t.next(None, true, 32, 8)?, Demand::fixed(8));
        assert_eq!(t.scored, 1);
        Ok(())
    }

    #[test]
    fn calibration_excludes_prefix_and_unfinished_tail() -> Result<()> {
        let mut t = Tracker::default();
        t.next(None, false, 10, 3)?;
        t.next(None, true, 10, 3)?;
        t.next(None, true, 10, 3)?;
        let next = t.next(Some(true), true, 10, 3)?;
        assert_eq!(
            next,
            Demand {
                samples: 2,
                future: 4
            }
        );
        assert_eq!(t.scored, 2);
        assert_eq!(t.absolute_error, 3.0);
        assert_eq!(t.fixed_error, 17.0);
        Ok(())
    }

    #[test]
    fn capped_survivors_equal_explicit_residual_prices() -> Result<()> {
        let cohort = Cohort {
            completed: vec![1, 3, 4, 100],
            age: 2,
        };
        let d = cohort.demand(6, 8)?;
        let (c, h, _) = sample();
        for a in [Action::Keep, Action::Reset] {
            let (size, first) = c.settle(h, 0, a, 0, h.last_output)?;
            let mut total = 0u128;
            for remaining in [1, 2, 6, 6] {
                total += u128::from(first.price);
                for _ in 1..remaining {
                    total += u128::from(c.charge(size, 0, size, h.last_output)?.price);
                }
            }
            assert_eq!(c.forecast(h, 0, a, d)?, total);
        }
        Ok(())
    }
}
