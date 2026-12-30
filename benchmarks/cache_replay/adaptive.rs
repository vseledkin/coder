//! Compare causal projections with a separate hindsight optimizer.
//!
//! Only prior demand and the current growth enter the controller. Outcomes
//! are used after dispatch, and the optimizer never supplies controller state.

// Rust guideline compliant 2026-08-12

#[path = "adaptive/continuation.rs"]
mod continuation;
use super::checkpoint::{PathCost, Score};
use super::{Call, Policy, Prices, State, add};
use anyhow::{Context, Result, ensure};
use clap::Args;
use continuation::{Demand, Tracker};
use serde_json::{Value, json};
use std::{collections::BTreeMap, path::PathBuf, time::Instant};

pub(super) fn continuation_fixture() -> Result<Value> {
    continuation::fixture()
}

#[derive(Args)]
pub(super) struct Experiment {
    #[arg(long)]
    journal: PathBuf,
    #[arg(long)]
    model: String,
    /// Use event K as the common already-paid anchor.
    #[arg(long)]
    after: usize,
    /// Last included usage event (not available to the controller).
    #[arg(long)]
    limit: usize,
    /// Assumed paid output, separate from protected evidence.
    #[arg(long, default_value_t = 4096)]
    summary_tokens: u64,
    #[arg(long, default_value_t = 128)]
    summary_overhead: u64,
    /// Independent cold recovery input charged after each checkpoint.
    #[arg(long, default_value_t = 0)]
    recovery: u64,
    /// Scenario input ceiling, after reserving space for outputs.
    #[arg(long, default_value_t = 272000)]
    capacity: u64,
    /// Learn remaining calls from past completed attempts instead of using a fixed horizon.
    #[arg(long)]
    continuation: bool,
    /// Integer downside multiplier. Requires the empirical stopping distribution.
    #[arg(long, default_value_t = 0, requires = "continuation")]
    risk: u32,
    /// One pseudo-observation of this many calls including the current call.
    #[arg(long,default_value_t=8,requires="continuation",value_parser=clap::value_parser!(u32).range(1..=4096))]
    prior_calls: u32,
    /// Fixed demand count, or the cap with --continuation. Includes this call.
    #[arg(long,default_value_t=32, value_parser=clap::value_parser!(u32).range(1..=4096))]
    horizon: u32,
    /// Protected tokens within the common anchor.
    #[arg(long, default_value_t = 0)]
    pinned: u64,
    /// Hypothetical protected share of each fresh delta, never summarized.
    #[arg(long,default_value_t=0,value_parser=clap::value_parser!(u8).range(0..=100))]
    pin_percent: u8,
    /// Hypothetical redundant share, not a measurement of the journal.
    #[arg(long,default_value_t=0,value_parser=clap::value_parser!(u8).range(0..=100))]
    spare_percent: u8,
    #[arg(long, default_value_t = 1800)]
    ttl: u64,
    #[arg(long, default_value_t = 1024)]
    minimum: u64,
    #[arg(long, default_value_t = 128)]
    block: u64,
}

struct Config {
    risk: u32,
    prices: Option<Prices>,
    policy: Policy,
    cap: u64,
    summary: u64,
    overhead: u64,
    recovery: u64,
    horizon: u32,
}
#[derive(Clone, Copy)]
enum Mode {
    Full,
    First,
    Economic,
    Hybrid,
}
const MODES: [Mode; 4] = [Mode::Full, Mode::First, Mode::Economic, Mode::Hybrid];
impl Mode {
    fn names(self) -> &'static str {
        match self {
            Self::Full => "full",
            Self::First => "cache_first",
            Self::Economic => "economic",
            Self::Hybrid => "hybrid",
        }
    }
    fn delta(self, i: Input) -> u64 {
        match self {
            Self::First | Self::Hybrid => i.growth - i.spare.min(i.growth.saturating_sub(i.pin)),
            _ => i.growth,
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Action {
    Keep = 0,
    Reset = 1,
    Stop = 2,
}
#[derive(Clone, Copy)]
struct History {
    size: u64,
    pinned: u64,
    last_output: u64,
    measured: bool,
}
#[derive(Clone, Copy)]
struct Input {
    growth: u64,
    spare: u64,
    pin: u64,
}
#[derive(Clone)]
struct Row {
    tails: Vec<u64>,
    demand: Option<Demand>,
    now: Input,
    output: u64,
    age: u64,
}

fn sum(a: u64, b: u64) -> Result<u64> {
    a.checked_add(b).context("Replay arithmetic overflow")
}

#[derive(Clone, Copy, Default)]
struct Bill {
    price: u64,
    reads: u64,
    input: u64,
    output: u64,
    setup: u64,
    recovery: u64,
    peak: u64,
}
impl Bill {
    fn merge(&mut self, b: Self) -> Result<()> {
        add(&mut self.price, b.price)?;
        add(&mut self.reads, b.reads)?;
        add(&mut self.input, b.input)?;
        add(&mut self.output, b.output)?;
        add(&mut self.setup, b.setup)?;
        add(&mut self.recovery, b.recovery)?;
        self.peak = self.peak.max(b.peak);
        Ok(())
    }
}

impl Config {
    fn fits(&self, m: Mode, h: History, d: u64) -> bool {
        matches!(m, Mode::Economic | Mode::Hybrid)
            && self.recovery <= self.cap
            && h.size
                .checked_add(self.overhead)
                .is_some_and(|n| n <= self.cap)
            && h.pinned
                .checked_add(self.summary)
                .is_some_and(|n| n < h.size && n.checked_add(d).is_some_and(|x| x <= self.cap))
    }
    fn charge(&self, prior: u64, age: u64, n: u64, out: u64) -> Result<Bill> {
        let prices = self.prices.as_ref().context("Missing scenario tariff")?;
        let (reads, price) = State {
            scope: 1,
            reusable: prior,
        }
        .submit(&self.policy, prices, 1, age, prior, Call::plain(n, out))?;
        Ok(Bill {
            price,
            reads,
            input: n,
            output: out,
            peak: n,
            ..Bill::default()
        })
    }
    fn settle(&self, h: History, d: u64, a: Action, age: u64, out: u64) -> Result<(u64, Bill)> {
        if a == Action::Keep {
            let n = sum(h.size, d)?;
            return Ok((n, self.charge(h.size, age, n, out)?));
        }
        ensure!(a == Action::Reset, "Cannot charge a stopped schedule");
        let n = sum(sum(h.pinned, self.summary)?, d)?;
        let mut b = self.charge(h.size, age, sum(h.size, self.overhead)?, self.summary)?;
        b.setup = b.price;
        b.merge(self.charge(0, age, n, out)?)?;
        if self.recovery > 0 {
            let fee = self.charge(0, 0, self.recovery, 0)?;
            b.recovery = fee.price;
            b.merge(fee)?;
        }
        Ok((n, b))
    }
    // The suffix repeats one identical projected call. Price once, including
    // its block rounding and tier, then multiply this already-billed amount.
    fn path(&self, h: History, d: u64, a: Action, future: bool) -> Result<PathCost> {
        let (n, first) = self.settle(h, d, a, 0, h.last_output)?;
        let later = if future {
            self.charge(n, 0, n, h.last_output)?.price
        } else {
            0
        };
        Ok(PathCost {
            first: first.price,
            later,
        })
    }
    fn forecast(&self, h: History, d: u64, a: Action, demand: Demand) -> Result<u128> {
        let path = self.path(h, d, a, demand.future != 0)?;
        demand.numerator(path.first, path.later)
    }
    fn choose(&self, m: Mode, h: History, i: Input) -> Action {
        self.decide(m, h, i, Demand::fixed(self.horizon))
    }
    fn decide(&self, m: Mode, h: History, i: Input, demand: Demand) -> Action {
        self.evaluate(m, h, i, || {
            let d = m.delta(i);
            Some(
                self.forecast(h, d, Action::Reset, demand).ok()?
                    < self.forecast(h, d, Action::Keep, demand).ok()?,
            )
        })
    }
    fn priced(&self, m: Mode, h: History, i: Input, tails: &[u64]) -> Action {
        self.evaluate(m, h, i, || {
            let d = m.delta(i);
            let future = tails.iter().any(|n| *n > 0);
            Score::compare(
                self.path(h, d, Action::Keep, future).ok()?,
                self.path(h, d, Action::Reset, future).ok()?,
                tails,
            )?
            .wins(self.risk)
        })
    }
    fn evaluate(
        &self,
        m: Mode,
        h: History,
        i: Input,
        win: impl FnOnce() -> Option<bool>,
    ) -> Action {
        if h.pinned > h.size || i.pin > i.growth {
            return Action::Stop;
        }
        let d = m.delta(i);
        let room = h.size.checked_add(d).is_some_and(|n| n <= self.cap);
        if self.fits(m, h, d) && (!room || (h.measured && win() == Some(true))) {
            return Action::Reset;
        }
        if room { Action::Keep } else { Action::Stop }
    }
}

#[derive(Default)]
struct Run {
    bill: Bill,
    actions: Vec<Action>,
    resets: usize,
    forced: usize,
    trimmed: u64,
    decision_ns: u128,
}
impl Run {
    fn complete(&self) -> bool {
        self.actions.last() != Some(&Action::Stop)
    }
}
fn online(c: &Config, m: Mode, mut h: History, rows: &[Row]) -> Result<Run> {
    let mut run = Run::default();
    for r in rows {
        let start = Instant::now();
        let a = match r.demand {
            Some(_) if c.risk > 0 => c.priced(m, h, r.now, &r.tails),
            Some(d) => c.decide(m, h, r.now, d),
            None => c.choose(m, h, r.now),
        };
        run.decision_ns += start.elapsed().as_nanos();
        run.actions.push(a);
        if a == Action::Stop {
            break;
        }
        let d = m.delta(r.now);
        add(&mut run.trimmed, r.now.growth - d)?;
        if a == Action::Reset {
            run.resets += 1;
            run.forced += usize::from(h.size.checked_add(d).is_none_or(|x| x > c.cap));
        }
        let (size, bill) = c.settle(h, d, a, r.age, r.output)?;
        run.bill.merge(bill)?;
        h = History {
            size,
            pinned: sum(h.pinned, r.now.pin)?,
            last_output: r.output,
            measured: true,
        };
    }
    Ok(run)
}

// At a fixed event boundary every path has the same pinned count, scope,
// timestamp, and observed output. Only the previous input size affects the next
// charge. Merge equal sizes by minimum (price, number of checkpoints).
fn oracle(c: &Config, m: Mode, anchor: History, rows: &[Row]) -> Result<Option<(u64, usize)>> {
    let mut states = BTreeMap::from([(anchor.size, (0u64, 0usize))]);
    let mut pinned = anchor.pinned;
    for r in rows {
        let d = m.delta(r.now);
        let mut next = BTreeMap::new();
        for (size, (price, resets)) in states {
            let h = History {
                size,
                pinned,
                ..anchor
            };
            if pinned > size || r.now.pin > r.now.growth {
                continue;
            }
            for a in [Action::Keep, Action::Reset] {
                if (a == Action::Keep && size.checked_add(d).is_none_or(|v| v > c.cap))
                    || (a == Action::Reset && !c.fits(m, h, d))
                {
                    continue;
                }
                let (n, bill) = c.settle(h, d, a, r.age, r.output)?;
                let candidate = (
                    sum(price, bill.price)?,
                    resets + usize::from(a == Action::Reset),
                );
                let slot = next.entry(n).or_insert(candidate);
                *slot = (*slot).min(candidate);
            }
        }
        if next.is_empty() {
            return Ok(None);
        }
        states = next;
        add(&mut pinned, r.now.pin)?;
    }
    Ok(states.into_values().min())
}

fn share(tokens: u64, percent: u8) -> u64 {
    (u128::from(tokens) * u128::from(percent) / 100) as u64
}

pub(super) fn compare(o: Experiment) -> Result<Value> {
    ensure!(
        o.after > 0 && o.after < o.limit && o.block > 0 && o.summary_tokens > 0,
        "Invalid anchor, horizon, or token sizes"
    );
    let c = Config {
        risk: o.risk,
        prices: Some(Prices::for_model(&o.model)?),
        policy: Policy {
            ttl: o.ttl,
            minimum: o.minimum,
            block: o.block,
        },
        cap: o.capacity,
        summary: o.summary_tokens,
        overhead: o.summary_overhead,
        recovery: o.recovery,
        horizon: o.horizon,
    };
    let mut anchor = None;
    let mut rows = Vec::new();
    let mut observed = super::Totals::default();
    let mut previous: Option<(u64, f64)> = None;
    let mut tracker = Tracker::default();
    super::visit(&o.journal, &o.model, Some(o.limit), |n, u, boundary| {
        let demand = if o.continuation {
            Some(tracker.next(boundary, n > o.after, c.horizon, o.prior_calls)?)
        } else {
            None
        };
        if n < o.after {
            return Ok(());
        }
        let call = u.call()?;
        ensure!(
            call.writes == 0 && u.purpose.is_none(),
            "Unmodeled writes or compaction in window"
        );
        let price = c
            .prices
            .as_ref()
            .context("Missing prices")?
            .cost(call, u.cached_tokens)?;
        if let Some((size, ts)) = previous {
            ensure!(u.ts >= ts, "Reversed event timestamp");
            let growth = call
                .input
                .checked_sub(size)
                .context("Decreasing input; split the window at this boundary")?;
            rows.push(Row {
                tails: if c.risk > 0 {
                    tracker.tails(c.horizon, o.prior_calls)
                } else {
                    Vec::new()
                },
                demand,
                now: Input {
                    growth,
                    pin: share(growth, o.pin_percent),
                    spare: share(growth, o.spare_percent),
                },
                output: call.output,
                age: (u.ts - ts).floor() as u64,
            });
            observed.record(&u, call, price)?;
        } else {
            ensure!(
                o.pinned <= call.input && call.input <= c.cap,
                "Anchor exceeds capacity or pinned count exceeds anchor"
            );
            anchor = Some(History {
                size: call.input,
                pinned: o.pinned,
                last_output: call.output,
                measured: u.cache_measured,
            });
        }
        previous = Some((call.input, u.ts));
        Ok(())
    })?;
    let h = anchor.context("No anchor")?;
    let mut results = json!({});
    for m in MODES {
        let run = online(&c, m, h, &rows)?;
        let best = oracle(&c, m, h, &rows)?;
        let b = &run.bill;
        let complete = run.complete();
        let regret = if complete {
            let (min, _) = best.context("Missing feasible oracle path")?;
            Some(
                b.price
                    .checked_sub(min)
                    .context("Online cost below hindsight optimum")?,
            )
        } else {
            None
        };
        results[m.names()] = json!({
            "complete":complete,"calls_completed":run.actions.len()-usize::from(!complete),
            "cost_nusd":complete.then_some(b.price),"spent_nusd":b.price,"oracle_nusd":best.map(|x|x.0),
            "oracle_checkpoints":best.map(|x|x.1),"regret_nusd":regret,
            "checkpoints":run.resets,"capacity_checkpoints":run.forced,"summary_nusd":b.setup,
            "recovery_nusd":b.recovery,"input":b.input,"reads":b.reads,"writes":0,"output":b.output,
            "peak_input":b.peak,"trimmed_growth":run.trimmed,"decision_ns":run.decision_ns
        });
    }
    Ok(
        json!({"observed_suffix":observed.report(),"simulated":results,
        "continuation":o.continuation.then(||tracker.report(o.prior_calls)),
        "assumptions":{"risk":c.risk,"ttl_s":o.ttl,"minimum":o.minimum,"block":o.block,"capacity":o.capacity,
            "anchor_pinned":o.pinned,"pin_percent":o.pin_percent,"synthetic_spare_percent":o.spare_percent,
            "summary_tokens":c.summary,"summary_overhead":c.overhead,"recovery_input":c.recovery,"horizon":c.horizon}}),
    )
}

fn sample() -> (Config, History, Vec<Row>) {
    let c = Config {
        risk: 0,
        prices: Some(Prices {
            threshold: 100,
            base: [2, 1, 2, 4, 1],
            long: [0; 5],
        }),
        policy: Policy {
            ttl: 10,
            minimum: 1,
            block: 1,
        },
        cap: 100,
        summary: 2,
        overhead: 0,
        recovery: 0,
        horizon: 5,
    };
    let h = History {
        size: 4,
        pinned: 0,
        last_output: 0,
        measured: true,
    };
    let rows = vec![
        Row {
            demand: None,
            tails: Vec::new(),
            now: Input {
                growth: 2,
                spare: 1,
                pin: 1,
            },
            output: 1,
            age: 1,
        },
        Row {
            demand: None,
            tails: Vec::new(),
            now: Input {
                growth: 1,
                spare: 1,
                pin: 0,
            },
            output: 3,
            age: 10,
        },
    ];
    (c, h, rows)
}

pub(super) fn fixture() -> Result<Value> {
    let (mut c, h, rows) = sample();
    let mut comparisons = Vec::new();
    for m in MODES {
        let run = online(&c, m, h, &rows)?;
        let mut row: Vec<_> = run.actions.iter().map(|a| *a as u64).collect();
        row.extend([
            run.bill.price,
            oracle(&c, m, h, &rows)?.context("No synthetic optimum")?.0,
        ]);
        comparisons.push(row);
    }
    let i = Input {
        growth: 0,
        pin: 0,
        spare: 0,
    };
    let unknown = History {
        measured: false,
        ..h
    };
    c.horizon = 4;
    let mut edges = vec![c.choose(Mode::Economic, h, i)];
    c.horizon = 5;
    edges.extend([
        c.choose(Mode::Economic, h, i),
        c.choose(Mode::Economic, unknown, i),
    ]);
    c.cap = 4;
    for growth in [2, 3] {
        edges.push(c.choose(Mode::Hybrid, unknown, Input { growth, ..i }));
    }
    c.cap = 100;
    edges.push(c.choose(
        Mode::Hybrid,
        h,
        Input {
            growth: 1,
            spare: 1,
            pin: 2,
        },
    ));
    c.recovery = 2;
    edges.push(c.choose(Mode::Economic, h, i));
    c.recovery = 0;
    c.prices = None;
    edges.push(c.choose(Mode::Economic, h, i));
    comparisons.insert(0, edges.into_iter().map(|a| a as u64).collect());
    Ok(json!(comparisons))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shared_prefix_ignores_current_outcome_and_future_demand() -> Result<()> {
        let (c, h, mut rows) = sample();
        let first = online(&c, Mode::Hybrid, h, &rows[..1])?;
        rows[0].output = 1234;
        rows[0].age = 1000;
        rows.extend_from_within(..);
        let other = online(&c, Mode::Hybrid, h, &rows)?;
        assert_eq!(first.actions, other.actions[..1]);
        assert_ne!(first.bill.price, other.bill.price);
        Ok(())
    }

    #[test]
    fn no_spare_evidence_means_no_cache_first_credit() -> Result<()> {
        let (c, h, mut rows) = sample();
        for row in &mut rows {
            row.now.spare = 0;
        }
        for (a, b) in [(Mode::Full, Mode::First), (Mode::Economic, Mode::Hybrid)] {
            let left = online(&c, a, h, &rows)?;
            let right = online(&c, b, h, &rows)?;
            assert_eq!(left.actions, right.actions);
            assert_eq!(left.bill.price, right.bill.price);
        }
        Ok(())
    }

    #[test]
    fn protected_evidence_can_make_all_paths_infeasible() -> Result<()> {
        let (mut c, mut h, rows) = sample();
        c.cap = 4;
        h.pinned = 4;
        let run = online(&c, Mode::Hybrid, h, &rows)?;
        assert!(!run.complete());
        assert_eq!(oracle(&c, Mode::Hybrid, h, &rows)?, None);
        Ok(())
    }

    #[test]
    fn merged_states_match_exhaustive_schedules() -> Result<()> {
        let (mut c, h, mut rows) = sample();
        rows.extend_from_within(..);
        rows.extend_from_within(..2);
        for (cap, fee) in [(5, 0), (9, 1), (100, 0), (100, 4)] {
            c.cap = cap;
            c.recovery = fee;
            for m in MODES {
                let mut best = None;
                'path: for mask in 0u32..1 << rows.len() {
                    let mut state = h;
                    let mut price = 0;
                    for (n, r) in rows.iter().enumerate() {
                        let d = m.delta(r.now);
                        let a = if mask & (1 << n) != 0 {
                            if !c.fits(m, state, d) {
                                continue 'path;
                            }
                            Action::Reset
                        } else {
                            if state.size + d > cap {
                                continue 'path;
                            }
                            Action::Keep
                        };
                        let (size, b) = c.settle(state, d, a, r.age, r.output)?;
                        price += b.price;
                        state.size = size;
                        state.pinned += r.now.pin;
                    }
                    let pair = (price, mask.count_ones() as usize);
                    best = Some(best.map_or(pair, |old| pair.min(old)));
                }
                assert_eq!(oracle(&c, m, h, &rows)?, best);
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod risk_tests {
    use super::*;
    #[test]
    fn distribution_matches_mean_at_zero_risk() -> Result<()> {
        let (c, h, rows) = sample();
        let mut tracker = Tracker::default();
        for n in 0..30 {
            let d = tracker.next((n % 5 == 4).then_some(true), true, c.horizon, 4)?;
            let tails = tracker.tails(c.horizon, 4);
            assert_eq!(d.samples, tails.len() as u64);
            assert_eq!(d.future, tails.iter().sum::<u64>());
            for m in MODES {
                for r in &rows {
                    assert_eq!(c.decide(m, h, r.now, d), c.priced(m, h, r.now, &tails));
                }
            }
        }
        Ok(())
    }
}
