//! Reprice a local Coder journal and simulate a single optional checkpoint.
//!
//! `cargo run --example cache_replay -- fixture` emits numeric Lean receipts.
//! `analyze --journal PATH --model MODEL` reads only local data, prints aggregate
//! counters, and makes no provider requests. See the verification guide for
//! assumptions about the request prefix, rates, and checkpoint latency.

// Rust guideline compliant 2026-08-12

use anyhow::{Context, Result, ensure};
use clap::{Args, Parser};
use serde::Deserialize;
use serde_json::{Value, json};
use std::{
    fs::File,
    io::{BufRead, BufReader},
    path::PathBuf,
};

#[path = "cache_replay/adaptive.rs"]
mod adaptive;
#[path = "../src/usage/checkpoint.rs"]
mod checkpoint;
#[path = "../src/usage/partition.rs"]
mod partition;

#[derive(Parser)]
enum Command {
    /// Run deterministic cross-language checks without reading a session.
    Fixture,
    /// Analyze normalized Coder usage events, never prompt or tool content.
    Analyze(Options),
    /// Compare causal policies with hindsight on a single append-only window.
    Compete(adaptive::Experiment),
    /// Emit synthetic controller and hindsight receipts for Lean.
    AdaptiveFixture,
    /// Emit capped continuation and weighted price receipts for Lean.
    ContinuationFixture,
}

#[derive(Args)]
struct Options {
    /// Check each normalized numeric charge through Lean on stdin. Run from repository root.
    #[arg(long)]
    verify_lean: bool,
    #[arg(long)]
    journal: PathBuf,
    /// Require an exact model and its bundled OpenAI rate table.
    #[arg(long)]
    model: String,
    /// Freeze the first N usage events of an active session.
    #[arg(long)]
    limit: Option<usize>,
    /// Replace the history after this many usage events, not a journal line number.
    #[arg(long, requires = "summary_tokens")]
    after: Option<usize>,
    /// Assumed generated summary length and replacement prefix size.
    #[arg(long, requires = "after")]
    summary_tokens: Option<u64>,
    /// Additional input for the summary instructions, beyond the old prompt.
    #[arg(long, default_value_t = 128)]
    summary_overhead: u64,
    /// Scenario lifetime in seconds, using completion timestamps as a proxy.
    #[arg(long, default_value_t = 300)]
    ttl: u64,
    /// Scenario minimum prefix, not an assertion about this provider.
    #[arg(long, default_value_t = 1024)]
    minimum: u64,
    /// Scenario cache granularity in tokens.
    #[arg(long, default_value_t = 128)]
    block: u64,
}

// Five categories in nanodollars per token. Keep observed and synthetic
// requests on the same price kernel, selecting tiers on whole input size.
type Rates = [u64; 5];
struct Prices {
    threshold: u64,
    base: Rates,
    long: Rates,
}
impl Prices {
    fn for_model(model: &str) -> Result<Self> {
        let catalog: Value = serde_json::from_str(include_str!("../src/catalog/openai.json"))?;
        let entry = catalog
            .get(model)
            .context("Model absent from bundled OpenAI catalog")?;
        let rates = |v: &Value| -> Result<Rates> {
            let values: [f64; 4] =
                serde_json::from_value(v.clone()).context("Missing per-million tariff")?;
            let mut converted = [0; 4];
            for (dst, rate) in converted.iter_mut().zip(values) {
                let n = rate * 1000.;
                ensure!(
                    (0.0..1e9).contains(&n) && (n.round() - n).abs() < 1e-6,
                    "Unrepresentable tariff"
                );
                *dst = n.round() as u64;
            }
            let [plain, read, write, out] = converted;
            // Same extended-duration convention as usage/pricing.rs.
            Ok([plain, read, write, 2 * write, out])
        };
        let base = rates(&entry["per_million"])?;
        if entry["long"].is_null() {
            return Ok(Self {
                threshold: u64::MAX,
                base,
                long: base,
            });
        }
        Ok(Self {
            threshold: entry["long_above"]
                .as_u64()
                .context("Missing tier boundary")?,
            base,
            long: rates(&entry["long"])?,
        })
    }
    fn tier(&self, input: u64) -> Rates {
        if input > self.threshold {
            self.long
        } else {
            self.base
        }
    }
    fn cost(&self, call: Call, hits: u64) -> Result<u64> {
        let parts = partition::split(call.input, hits, call.writes, call.extended)
            .context("Overlapping cache counters")?;
        let n = partition::charge(parts, call.output, self.tier(call.input).map(|n| n as f64))
            .context("Invalid price")?;
        ensure!(
            n < (1u64 << 53) as f64,
            "Charge exceeds exact integer range"
        );
        Ok(n as u64)
    }
}

#[derive(Clone, Copy)]
struct Call {
    input: u64,
    output: u64,
    writes: u64,
    extended: u64,
}
impl Call {
    fn plain(input: u64, output: u64) -> Self {
        Self {
            input,
            output,
            writes: 0,
            extended: 0,
        }
    }
}

struct Policy {
    ttl: u64,
    minimum: u64,
    block: u64,
}
#[derive(Clone, Copy)]
struct State {
    scope: u64,
    reusable: u64,
}
impl State {
    fn submit(
        &mut self,
        policy: &Policy,
        prices: &Prices,
        scope: u64,
        age: u64,
        shared: u64,
        call: Call,
    ) -> Result<(u64, u64)> {
        let available = call
            .input
            .checked_sub(call.writes)
            .context("Invalid write count")?;
        let common = self.reusable.min(shared).min(available);
        let hits = if self.scope == scope
            && age < policy.ttl
            && common >= policy.minimum
            && policy.block != 0
        {
            common / policy.block * policy.block
        } else {
            0
        };
        let cost = prices.cost(call, hits)?;
        *self = Self {
            scope,
            reusable: call.input,
        };
        Ok((hits, cost))
    }
}

struct Replay<'a> {
    policy: &'a Policy,
    prices: &'a Prices,
    keep: State,
    reset: State,
    removed: u64,
    setup: u64,
    keep_total: u64,
    observed_cost: u64,
    observed_hits: u64,
    keep_hits: u64,
    gap: u64,
    reset_total: u64,
    calls: usize,
    first_win: Option<usize>,
}
impl<'a> Replay<'a> {
    fn new(
        policy: &'a Policy,
        prices: &'a Prices,
        prior: u64,
        summary: u64,
        overhead: u64,
    ) -> Result<Self> {
        ensure!(
            summary > 0 && summary < prior,
            "Summary must be shorter than prior input"
        );
        let keep = State {
            scope: 1,
            reusable: prior,
        };
        let mut setup_state = keep;
        let input = prior
            .checked_add(overhead)
            .context("Summary input overflow")?;
        let (_, setup) =
            setup_state.submit(policy, prices, 1, 0, prior, Call::plain(input, summary))?;
        Ok(Self {
            policy,
            prices,
            keep,
            reset: State {
                scope: 1,
                reusable: 0,
            },
            removed: prior - summary,
            setup,
            keep_total: 0,
            observed_cost: 0,
            observed_hits: 0,
            keep_hits: 0,
            gap: 0,
            reset_total: setup,
            calls: 0,
            first_win: None,
        })
    }
    fn next(&mut self, age: u64, call: Call) -> Result<u64> {
        ensure!(
            call.input >= self.keep.reusable && call.writes == 0,
            "Scenario needs nondecreasing input and no unmodeled cache writes"
        );
        let shorter = Call {
            input: call.input - self.removed,
            ..call
        };
        let (hits, keep) =
            self.keep
                .submit(self.policy, self.prices, 1, age, self.keep.reusable, call)?;
        let (_, reset) = self.reset.submit(
            self.policy,
            self.prices,
            1,
            age,
            self.reset.reusable,
            shorter,
        )?;
        add(&mut self.keep_total, keep)?;
        add(&mut self.reset_total, reset)?;
        self.calls += 1;
        if self.reset_total < self.keep_total {
            self.first_win.get_or_insert(self.calls);
        }
        add(&mut self.keep_hits, hits)?;
        Ok(hits)
    }
    fn report(&self) -> Value {
        json!({"calibration":{"observed_reads":self.observed_hits,"observed_catalog_nusd":self.observed_cost,"keep_predicted_reads":self.keep_hits,"sum_absolute_read_error":self.gap},"future_calls":self.calls,"first_strict_win_after_calls":self.first_win,
            "checkpoint_cheaper_at_end":self.reset_total<self.keep_total,
            "keep_nusd":self.keep_total,"summary_nusd":self.setup,"checkpoint_including_summary_nusd":self.reset_total,
            "removed_tokens_per_future_prompt":self.removed,"ttl_s":self.policy.ttl,"minimum":self.policy.minimum,"block":self.policy.block})
    }
}

fn add(to: &mut u64, x: u64) -> Result<()> {
    *to = to.checked_add(x).context("Aggregate overflow")?;
    Ok(())
}

fn fixture() -> Result<Value> {
    let p = Policy {
        ttl: 60,
        minimum: 128,
        block: 128,
    };
    let t = Prices {
        threshold: 512,
        base: [10, 1, 12, 20, 40],
        long: [20, 2, 24, 40, 60],
    };
    let mut s = State {
        scope: 0,
        reusable: 0,
    };
    let mut hits = Vec::new();
    let mut amounts = Vec::new();
    for (scope, age, shared, call) in [
        (1, 0, 0, Call::plain(256, 10)),
        (1, 1, 256, Call::plain(384, 5)),
        (
            1,
            1,
            127,
            Call {
                input: 384,
                output: 5,
                writes: 100,
                extended: 20,
            },
        ),
        (1, 60, 384, Call::plain(512, 5)),
        (2, 1, 512, Call::plain(640, 5)),
        (2, 1, 640, Call::plain(640, 5)),
    ] {
        let (read, cost) = s.submit(&p, &t, scope, age, shared, call)?;
        hits.push(read);
        amounts.push(cost);
    }
    let mut trial = Replay::new(&p, &t, 256, 32, 0)?;
    for input in [384, 512] {
        trial.next(1, Call::plain(input, 5))?;
    }
    // Test the first strict improvement, not just the final totals.
    let unit = Policy {
        ttl: 60,
        minimum: 1,
        block: 1,
    };
    let tariff = Prices {
        threshold: 100,
        base: [2, 1, 2, 4, 1],
        long: [0; 5],
    };
    let mut boundary = Replay::new(&unit, &tariff, 4, 2, 0)?;
    let mut records = Vec::new();
    for n in 1..=5 {
        boundary.next(1, Call::plain(4, 0))?;
        if n >= 4 {
            records.push([
                boundary.keep_total,
                boundary.reset_total,
                u64::from(boundary.first_win.is_some()),
            ]);
        }
    }
    Ok(json!([
        hits,
        amounts,
        [
            trial.keep_total,
            trial.reset_total,
            u8::from(trial.reset_total < trial.keep_total)
        ],
        records[0],
        records[1]
    ]))
}

// Do not include event text, route credentials, or paths in reports or errors.
#[derive(Deserialize)]
struct Usage {
    request_model: String,
    usage_complete: bool,
    cache_measured: bool,
    input_tokens: u64,
    cached_tokens: u64,
    cache_write_tokens: u64,
    cache_write_extended_tokens: Option<u64>,
    output_tokens: u64,
    cost_known: bool,
    cost_usd: Option<f64>,
    provider_cost_usd: Option<f64>,
    ts: f64,
    purpose: Option<String>,
}
impl Usage {
    fn call(&self) -> Result<Call> {
        ensure!(
            self.usage_complete && self.cache_measured,
            "Incomplete counters or unknown reads; cannot reprice"
        );
        let extended = match (self.cache_write_tokens, self.cache_write_extended_tokens) {
            (0, None) => 0,
            (_, Some(n)) => n,
            (_, None) => anyhow::bail!("Unknown cache write duration; cannot reprice"),
        };
        Ok(Call {
            input: self.input_tokens,
            output: self.output_tokens,
            writes: self.cache_write_tokens,
            extended,
        })
    }
}

#[derive(Default)]
struct Totals {
    calls: usize,
    input: u64,
    hits: u64,
    writes: u64,
    extended: u64,
    output: u64,
    priced: u64,
    logged: f64,
    logged_calls: usize,
    provider_quotes: usize,
    error_sum: f64,
    largest_error: f64,
    cold: usize,
    decreased: usize,
}
impl Totals {
    fn record(&mut self, u: &Usage, call: Call, cost: u64) -> Result<()> {
        self.calls += 1;
        self.cold += usize::from(u.cached_tokens == 0);
        add(&mut self.input, call.input)?;
        add(&mut self.hits, u.cached_tokens)?;
        add(&mut self.writes, call.writes)?;
        add(&mut self.extended, call.extended)?;
        add(&mut self.output, call.output)?;
        add(&mut self.priced, cost)?;
        self.provider_quotes += usize::from(u.provider_cost_usd.is_some());
        if u.cost_known
            && let Some(price) = u.cost_usd
        {
            ensure!(price >= 0. && price.is_finite(), "Invalid journal charge");
            self.logged += price;
            self.logged_calls += 1;
            let diff = (price - cost as f64 / 1e9).abs();
            self.error_sum += diff;
            self.largest_error = self.largest_error.max(diff);
        }
        Ok(())
    }
    fn report(&self) -> Value {
        json!({"calls":self.calls,"input":self.input,"reads":self.hits,"writes":self.writes,"extended_writes":self.extended,
        "output":self.output,"zero_read_calls":self.cold,"input_decreases":self.decreased,
        "read_fraction":(self.input!=0).then(|| self.hits as f64/self.input as f64),
        "catalog_nusd":self.priced,"provider_quotes":self.provider_quotes,"logged_calls":self.logged_calls,
        "logged_usd":(self.calls==self.logged_calls).then_some(self.logged),
        "sum_abs_error_usd":(self.logged_calls>0).then_some(self.error_sum),
        "largest_abs_error_usd":(self.logged_calls>0).then_some(self.largest_error)})
    }
}

fn analyze(opts: Options) -> Result<Value> {
    let prices = Prices::for_model(&opts.model)?;
    let policy = Policy {
        ttl: opts.ttl,
        minimum: opts.minimum,
        block: opts.block,
    };
    ensure!(policy.block != 0, "Block size must be positive");
    let mut scenario = None;
    let mut totals = Totals::default();
    let mut previous: Option<(u64, f64)> = None;
    let mut numeric = String::new();
    visit(&opts.journal, &opts.model, opts.limit, |_, u, _| {
        let call = u.call()?;
        let cost = prices.cost(call, u.cached_tokens)?;
        if opts.verify_lean {
            use std::fmt::Write;
            let [p, r, w, e, o] = prices.tier(call.input);
            writeln!(
                numeric,
                "{} {} {} {} {} {p} {r} {w} {e} {o} {cost}",
                call.input, u.cached_tokens, call.writes, call.extended, call.output
            )?;
        }
        totals.record(&u, call, cost)?;
        if let Some((prior, ts)) = previous {
            totals.decreased += usize::from(prior > call.input);
            if let Some(sim) = &mut scenario {
                ensure!(
                    u.ts >= ts && u.purpose.is_none(),
                    "Cannot assume stable append-only history across timestamp or compaction boundaries"
                );
                let predicted = Replay::next(sim, (u.ts - ts).floor() as u64, call)?;
                add(&mut sim.observed_cost, cost)?;
                add(&mut sim.observed_hits, u.cached_tokens)?;
                add(&mut sim.gap, predicted.abs_diff(u.cached_tokens))?;
            }
        }
        previous = Some((call.input, u.ts));
        if opts.after == Some(totals.calls) {
            ensure!(
                call.writes == 0 && u.purpose.is_none(),
                "Checkpoint anchor requires a normal request without write uncertainty"
            );
            scenario = Some(Replay::new(
                &policy,
                &prices,
                call.input,
                opts.summary_tokens.context("Missing summary size")?,
                opts.summary_overhead,
            )?);
        }
        Ok(())
    })?;
    ensure!(
        opts.after.is_none_or(|n| n > 0 && n < totals.calls),
        "Checkpoint needs an anchor and at least one subsequent call"
    );
    if opts.verify_lean {
        verify(&numeric, totals.calls, totals.priced)?;
    }
    Ok(
        json!({"observed":totals.report(),"lean_repriced":opts.verify_lean,"simulated":scenario.as_ref().map(Replay::report)}),
    )
}

fn verify(numeric: &str, calls: usize, total: u64) -> Result<()> {
    use std::{
        io::Write,
        process::{Command, Stdio},
    };
    let mut child = Command::new("lake")
        .current_dir("verification")
        .args(["env", "lean", "--run", "VerifyUsage.lean"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()?;
    let sent = child
        .stdin
        .take()
        .context("No Lean input")?
        .write_all(numeric.as_bytes());
    let result = child.wait_with_output()?;
    sent?;
    ensure!(
        result.status.success() && result.stdout == format!("{calls} {total}\n").as_bytes(),
        "Lean rejected the numeric replay or the aggregate mismatched"
    );
    Ok(())
}

fn main() -> Result<()> {
    let report = match Command::parse() {
        Command::Fixture => fixture()?,
        Command::Analyze(opts) => analyze(opts)?,
        Command::Compete(opts) => adaptive::compare(opts)?,
        Command::AdaptiveFixture => adaptive::fixture()?,
        Command::ContinuationFixture => adaptive::continuation_fixture()?,
    };
    println!("{report}");
    Ok(())
}

fn visit(
    path: &std::path::Path,
    model: &str,
    limit: Option<usize>,
    mut visit: impl FnMut(usize, Usage, Option<bool>) -> Result<()>,
) -> Result<()> {
    let file = File::open(path).map_err(|_| anyhow::anyhow!("Cannot open local journal"))?;
    let mut count = 0;
    let mut boundary = None;
    for line in BufReader::new(file).lines() {
        let line = line.map_err(|_| anyhow::anyhow!("Unreadable journal line"))?;
        let event: Value =
            serde_json::from_str(&line).map_err(|_| anyhow::anyhow!("Invalid journal JSON"))?;
        if event["type"] == "result" && boundary.is_none() {
            boundary = Some(matches!(event["status"].as_str(), Some("done" | "replied")));
        }
        if event["type"] != "usage" {
            continue;
        }
        let u: Usage =
            serde_json::from_value(event).map_err(|_| anyhow::anyhow!("Invalid usage schema"))?;
        ensure!(
            u.request_model == model,
            "Mixed or unexpected model; analyze a single-model window"
        );
        count += 1;
        visit(count, u, boundary.take())?;
        if limit == Some(count) {
            break;
        }
    }
    ensure!(
        count > 0 && limit.is_none_or(|n| n == count),
        "Empty or incomplete requested sample"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Write;
    #[test]
    fn journal_results_are_visible_only_to_the_next_call() -> Result<()> {
        let mut file = tempfile::NamedTempFile::new()?;
        let row = evidence();
        for event in [
            row.clone(),
            json!({"type":"user"}),
            row.clone(),
            json!({"type":"result","status":"interrupted"}),
            row.clone(),
            json!({"type":"result","status":"replied"}),
            row,
            json!({"type":"result","status":"done"}),
        ] {
            writeln!(file, "{event}")?;
        }
        for n in 1..=4 {
            let mut boundaries = Vec::new();
            visit(file.path(), "gpt-6.3-astra", Some(n), |_, _, b| {
                boundaries.push(b);
                Ok(())
            })?;
            assert_eq!(boundaries, [None, None, Some(false), Some(true)][..n]);
        }
        Ok(())
    }

    fn evidence() -> Value {
        json!({"type":"usage","request_model":"gpt-6.3-astra","cache_measured":true,
            "usage_complete":true,"input_tokens":10000,"cached_tokens":9000,
            "cache_write_tokens":0,"output_tokens":4,"cost_known":false,"ts":10})
    }

    fn replay(rows: &[Value], scenario: bool) -> Result<Value> {
        let mut file = tempfile::NamedTempFile::new()?;
        for row in rows {
            writeln!(file, "{row}")?;
        }
        analyze(Options {
            journal: file.path().into(),
            model: "gpt-6.3-astra".into(),
            verify_lean: false,
            limit: None,
            after: scenario.then_some(1),
            summary_tokens: scenario.then_some(1000),
            summary_overhead: 128,
            ttl: 300,
            minimum: 1024,
            block: 128,
        })
    }

    #[test]
    fn rejects_ambiguous_usage_without_converting_it_to_free_input() {
        for (field, value) in [
            ("cache_measured", json!(false)),
            ("usage_complete", json!(false)),
            ("cache_write_tokens", json!(10)),
            ("request_model", json!("other")),
            ("cached_tokens", json!(10001)),
            ("cached_tokens", Value::Null),
        ] {
            let mut row = evidence();
            row[field] = value;
            assert!(
                replay(&[row], false).is_err(),
                "unexpected acceptance of {field}"
            );
        }
    }

    #[test]
    fn normalized_writes_are_priced_but_not_forecast() -> Result<()> {
        let mut row = evidence();
        row["cache_write_tokens"] = json!(100);
        row["cache_write_extended_tokens"] = json!(50);
        let report = replay(&[row.clone()], false)?;
        assert_eq!(report["observed"]["extended_writes"], 50);
        assert!(report["observed"]["logged_usd"].is_null());
        assert!(replay(&[evidence(), row], true).is_err());
        Ok(())
    }

    #[test]
    fn disallows_resets_and_backward_clocks() {
        for (field, value) in [
            ("input_tokens", json!(9999)),
            ("ts", json!(9)),
            ("purpose", json!("compaction")),
        ] {
            let mut next = evidence();
            next[field] = value;
            assert!(replay(&[evidence(), next], true).is_err());
        }
    }

    #[test]
    fn observed_reads_survive_expired_scenario() -> Result<()> {
        let mut second = evidence();
        second["ts"] = json!(310);
        let report = replay(&[evidence(), second], true)?;
        let calibration = &report["simulated"]["calibration"];
        assert_eq!(calibration["observed_reads"], 9000);
        assert_eq!(calibration["keep_predicted_reads"], 0);
        assert_eq!(calibration["sum_absolute_read_error"], 9000);
        Ok(())
    }
}
