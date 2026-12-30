//! Replay bounded work choices without executing proposals or consulting a model.
//!
//! The caller supplies a common checkpoint, trusted eligibility and external
//! forecasts. A proposal cannot certify its own result. Prices are integers in
//! one common unit per token; times are milliseconds and quality is in bp.

// Rust guideline compliant 2026-08-12

use crate::usage::Input;
use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use std::io;

#[derive(Clone, Copy, Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    input: u32,
    reads: Option<u32>,
    writes: u32,
    extended: u32,
    output: u32,
    // The adapter selects this request's tariff tier before aggregation.
    rates: Option<[u32; 5]>,
}

impl Request {
    fn price(self) -> Option<u64> {
        Input::new(
            self.input.into(),
            self.reads?.into(),
            self.writes.into(),
            self.extended.into(),
        )?
        .quote_units(self.output, self.rates?)
    }
}

#[derive(Clone, Copy, Deserialize)]
#[serde(deny_unknown_fields)]
struct Call {
    request: Request,
    ms: u32,
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum Work {
    LocalCheck,
    Solo(Call),
    Advised(Call, Call),
    Parallel {
        workers: Vec<Call>,
        merge: Option<Call>,
    },
}

#[derive(Clone, Copy, Deserialize)]
#[serde(deny_unknown_fields)]
struct Forecast {
    overhead_ms: u32,
    quality_bp: u32,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Plan {
    work: Work,
    authorized: bool,
    forecast: Option<Forecast>,
}

#[derive(Clone, Copy, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Limits {
    money: u64,
    ms: u64,
    min_quality_bp: u32,
    slots: usize,
    // Nonnegative increments over unit weights keep all three axes strict.
    weights: [u32; 3],
}

#[derive(Clone, Copy, Serialize)]
struct Bid {
    index: usize,
    route: &'static str,
    calls: usize,
    cost: u64,
    ms: u64,
    risk_bp: u32,
}

impl Limits {
    fn quote(self, index: usize, plan: &Plan) -> Option<Bid> {
        let f = plan.forecast?;
        if !plan.authorized || f.quality_bp == 0 || f.quality_bp < self.min_quality_bp {
            return None;
        }
        let risk_bp = 10_000u32.checked_sub(f.quality_bp)?;
        let (route, calls, cost, duration) = match &plan.work {
            Work::LocalCheck => ("local_check", 0, 0, 0),
            _ if self.slots == 0 => return None,
            Work::Solo(a) => ("solo", 1, a.request.price()?, u64::from(a.ms)),
            Work::Advised(a, b) => (
                "advised",
                2,
                a.request.price()?.checked_add(b.request.price()?)?,
                u64::from(a.ms) + u64::from(b.ms),
            ),
            Work::Parallel { workers, merge } => {
                if !(2..=self.slots).contains(&workers.len()) {
                    return None;
                }
                let cost = workers
                    .iter()
                    .chain(merge)
                    .try_fold(0u64, |sum, c| sum.checked_add(c.request.price()?))?;
                let slowest = workers.iter().map(|w| w.ms).max()?;
                let duration = u64::from(slowest) + merge.map_or(0, |c| u64::from(c.ms));
                (
                    "parallel",
                    workers.len() + usize::from(merge.is_some()),
                    cost,
                    duration,
                )
            }
        };
        let ms = duration + u64::from(f.overhead_ms);
        (cost <= self.money && ms <= self.ms).then_some(Bid {
            index,
            route,
            calls,
            cost,
            ms,
            risk_bp,
        })
    }

    fn choose(self, plans: &[Plan]) -> Option<Bid> {
        plans
            .iter()
            .enumerate()
            .filter_map(|(i, p)| self.quote(i, p))
            .min_by_key(|b| {
                // Each term has at most 96 bits; the three-term sum fits in u128.
                [b.cost, b.ms, u64::from(b.risk_bp)]
                    .into_iter()
                    .zip(self.weights)
                    .map(|(v, w)| u128::from(v) * (1 + u128::from(w)))
                    .sum::<u128>()
            })
    }

    fn deduct(mut self, calls: &[Request], elapsed_ms: u64) -> Option<Self> {
        self.ms = self.ms.checked_sub(elapsed_ms)?;
        for q in calls {
            self.money = self.money.checked_sub(q.price()?)?;
        }
        Some(self)
    }
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum Event {
    Propose(Vec<Plan>),
    Settle {
        ticket: u32,
        calls: Vec<Request>,
        elapsed_ms: u64,
    },
    Verdict {
        ticket: u32,
        accepted: bool,
    },
}

#[derive(Serialize, Clone, Copy)]
#[serde(tag = "phase", rename_all = "snake_case")]
enum State {
    Ready {
        limits: Limits,
        tickets: u32,
    },
    Running {
        limits: Limits,
        ticket: u32,
        bid: Bid,
    },
    Checking {
        limits: Limits,
        ticket: u32,
    },
    Passed,
    Stopped,
}

impl State {
    fn step(self, event: Event) -> Self {
        match (self, event) {
            (Self::Passed, _) => Self::Passed,
            (Self::Ready { limits, tickets }, Event::Propose(ps)) if tickets > 0 => {
                match limits.choose(&ps) {
                    Some(bid) => Self::Running {
                        limits,
                        ticket: tickets - 1,
                        bid,
                    },
                    None => Self::Stopped,
                }
            }
            (
                Self::Running {
                    limits,
                    ticket,
                    bid,
                },
                Event::Settle {
                    ticket: id,
                    calls,
                    elapsed_ms,
                },
            ) if id == ticket && calls.len() == bid.calls => {
                match limits.deduct(&calls, elapsed_ms) {
                    Some(limits) => Self::Checking { limits, ticket },
                    None => Self::Stopped,
                }
            }
            (
                Self::Checking { limits, ticket },
                Event::Verdict {
                    ticket: id,
                    accepted,
                },
            ) if id == ticket => {
                if accepted {
                    Self::Passed
                } else {
                    Self::Ready {
                        limits,
                        tickets: ticket,
                    }
                }
            }
            _ => Self::Stopped,
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Scenario {
    limits: Limits,
    tickets: u32,
    events: Vec<Event>,
}

impl Scenario {
    fn replay(self) -> Vec<State> {
        let mut s = State::Ready {
            limits: self.limits,
            tickets: self.tickets,
        };
        self.events
            .into_iter()
            .map(|e| {
                s = s.step(e);
                s
            })
            .collect()
    }
}

/// Interpret numeric scenarios only. Never evaluate commands or print input data.
pub(crate) fn run() -> Result<()> {
    let cases: Vec<Scenario> = serde_json::from_reader(io::stdin().lock())
        .map_err(|_| anyhow::anyhow!("Invalid plan-work scenarios"))?;
    let traces: Vec<_> = cases.into_iter().map(Scenario::replay).collect();
    serde_json::to_writer(io::stdout().lock(), &traces).context("Write planner traces")?;
    println!();
    Ok(())
}
