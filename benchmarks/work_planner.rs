//! Exercise the installed interface of the Rust work planner with synthetic inputs.
//!
//! No linkage to the planner, provider, Lean, credentials or private trials.
//! Run `work_planner PATH_TO_CODER` for numeric conformance observations.

// Rust guideline compliant 2026-08-12

use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    env,
    io::Write,
    path::Path,
    process::{Command, Stdio},
};

fn call(input: u64, reads: Option<u64>, ms: u32, writes: u64, extended: u64) -> Value {
    let rates = if input > 10 {
        [8, 2, 12, 18, 24]
    } else {
        [4, 1, 6, 9, 12]
    };
    json!({"request":{"input":input,"reads":reads,"writes":writes,"extended":extended,"output":1,"rates":rates},"ms":ms})
}
fn plan(work: Value, overhead: u32, quality: u32) -> Value {
    json!({"work":work,"authorized":true,"forecast":{"overhead_ms":overhead,"quality_bp":quality}})
}
fn limits() -> Value {
    json!({"money":200,"ms":20,"min_quality_bp":9000,"slots":2,"weights":[1,1,1]})
}
fn proposal(plans: Value) -> Value {
    json!({"propose":plans})
}
fn scenario(limits: &Value, tickets: u32, events: Vec<Value>) -> Value {
    json!({"limits":limits,"tickets":tickets,"events":events})
}
fn change(base: &Value, key: &str, value: Value) -> Value {
    let mut x = base.clone();
    x[key] = value;
    x
}
fn bid(l: &Value, plans: Value) -> Value {
    scenario(l, 2, vec![proposal(plans)])
}

fn fixtures() -> Vec<Value> {
    let l = limits();
    let cold = call(10, Some(0), 8, 0, 0);
    let warm = call(10, Some(8), 6, 0, 0);
    let miss = call(10, None, 1, 0, 0);
    let solo = |a: &Value| plan(json!({"solo":a}), 2, 9500);
    let pair = |overhead| {
        plan(
            json!({"parallel":{"workers":[warm,cold],"merge":null}}),
            overhead,
            9600,
        )
    };
    let advice = json!({"advised":[warm,cold]});
    let plans = json!([
        plan(json!("local_check"), 2, 8500),
        plan(json!({"solo":cold}), 2, 9200),
        plan(advice.clone(), 2, 9700),
        pair(3)
    ]);
    let scale = change(&l, "slots", json!(4));
    let team = |workers: Value, merge: &Value| {
        json!([plan(
            json!({"parallel":{"workers":workers,"merge":merge}}),
            1,
            9700
        )])
    };
    let four = |merge: &Value| team(json!([warm, cold, warm, cold]), merge);
    let none = Value::Null;
    let no_slots = change(&l, "slots", json!(0));
    let mut cases = vec![
        bid(&l, four(&none)),
        bid(&scale, four(&warm)),
        bid(&change(&scale, "money", json!(187)), four(&warm)),
        bid(&scale, team(json!([warm]), &none)),
        bid(&scale, team(json!([warm, cold, miss]), &none)),
        bid(&scale, four(&miss)),
        bid(&no_slots, plans.clone()),
        bid(
            &change(&no_slots, "min_quality_bp", json!(8000)),
            plans.clone(),
        ),
        bid(&change(&scale, "ms", json!(14)), four(&warm)),
        bid(&scale, four(&none)),
        bid(&l, plans.clone()),
    ];
    for (key, val) in [
        ("min_quality_bp", json!(8000)),
        ("ms", json!(11)),
        ("money", json!(52)),
        ("money", json!(51)),
        ("ms", json!(9)),
        ("weights", json!([1, 100, 1])),
        ("weights", json!([100, 1, 1])),
        ("min_quality_bp", json!(9800)),
    ] {
        cases.push(bid(&change(&l, key, val), plans.clone()));
    }
    for c in [
        cold.clone(),
        warm.clone(),
        miss.clone(),
        call(10, Some(11), 1, 0, 0),
        call(10, Some(5), 2, 4, 2),
        call(10, Some(5), 2, 4, 5),
        call(11, Some(1), 3, 0, 0),
        call(10, Some(8), 3, 3, 0),
    ] {
        cases.push(bid(&l, json!([solo(&c)])));
    }
    for offers in [
        json!([]),
        json!([change(
            &plan(json!({"solo":warm}), 0, 9999),
            "authorized",
            json!(false)
        )]),
        json!([change(&solo(&warm), "forecast", Value::Null)]),
        json!([plan(json!({"solo":warm}), 0, 10001)]),
        json!([plan(json!({"solo":miss}), 0, 10000), solo(&warm)]),
        json!([pair(3), plan(advice, 0, 9600)]),
    ] {
        cases.push(bid(&l, offers));
    }
    let settle = |ticket, calls: Value, elapsed| json!({"settle":{"ticket":ticket,"calls":calls,"elapsed_ms":elapsed}});
    let verdict = |ticket, accepted| json!({"verdict":{"ticket":ticket,"accepted":accepted}});
    let actual = settle(1, json!([cold["request"]]), 12);
    for follow in [
        vec![actual.clone()],
        vec![actual.clone(), verdict(1, true)],
        vec![actual.clone(), verdict(1, false)],
        vec![actual.clone(), verdict(1, false), proposal(plans.clone())],
        vec![actual.clone(), verdict(1, true), verdict(1, false)],
        vec![actual, verdict(0, true)],
        vec![verdict(1, true)],
        vec![settle(1, json!([]), 8)],
        vec![settle(0, json!([warm["request"]]), 8)],
        vec![settle(1, json!([warm["request"]]), 21)],
        vec![settle(1, json!([miss["request"]]), 8)],
        vec![settle(1, json!([call(40, Some(0), 1, 0, 0)["request"]]), 8)],
    ] {
        let mut events = vec![proposal(json!([solo(&warm)]))];
        events.extend(follow);
        cases.push(scenario(&l, 2, events));
    }
    cases.push(scenario(&l, 0, vec![proposal(plans.clone())]));
    cases.push(scenario(
        &l,
        2,
        vec![proposal(json!([])), proposal(plans.clone())],
    ));
    cases.push(scenario(
        &l,
        2,
        vec![
            proposal(plans),
            settle(1, json!([warm["request"], cold["request"]]), 16),
        ],
    ));
    cases
}

fn replay(binary: &Path, cases: &[Value]) -> Result<Vec<Vec<Value>>> {
    let mut process = Command::new(binary.canonicalize()?)
        .arg("plan-work")
        .env_clear()
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    process
        .stdin
        .take()
        .context("Planner stdin")?
        .write_all(&serde_json::to_vec(cases)?)?;
    let output = process.wait_with_output()?;
    ensure!(output.status.success(), "Planner exited unsuccessfully");
    let traces: Vec<Vec<Value>> = serde_json::from_slice(&output.stdout)?;
    ensure!(
        traces.len() == cases.len()
            && traces
                .iter()
                .zip(cases)
                .all(|(t, c)| Some(t.len()) == c["events"].as_array().map(Vec::len)),
        "Incomplete state trace"
    );
    Ok(traces)
}
fn row(trace: &[Value]) -> Result<Value> {
    let s = trace.last().context("No state")?;
    let b = &s["bid"];
    let l = &s["limits"];
    Ok(match s["phase"].as_str() {
        Some("ready") => json!([0, s["tickets"], l["money"], l["ms"]]),
        Some("running") => {
            let id = match b["route"].as_str() {
                Some("local_check") => 1,
                Some("solo") => 2,
                Some("advised") => 3,
                Some("parallel") => 4,
                _ => anyhow::bail!("Unexpected route"),
            };
            json!([id, s["ticket"], b["cost"], b["ms"], b["risk_bp"]])
        }
        Some("checking") => json!([5, s["ticket"], l["money"], l["ms"]]),
        Some("passed") => json!([6]),
        Some("stopped") => json!([7]),
        _ => anyhow::bail!("Unknown phase"),
    })
}

fn main() -> Result<()> {
    let binary = env::args_os()
        .nth(1)
        .context("Supply the path to the Rust Coder binary")?;
    let cases = fixtures();
    let traces = replay(Path::new(&binary), &cases)?;
    let rows = traces.iter().map(|t| row(t)).collect::<Result<Vec<_>>>()?;
    println!("{}", serde_json::to_string(&rows)?);
    Ok(())
}
