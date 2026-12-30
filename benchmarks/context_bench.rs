//! Replay small Rust repair tasks through Coder's Responses request builder offline.

// Rust guideline compliant 2026-08-12

use super::{OpenAi, RESPONSES, Route, Store, Transport, responses_body};
use crate::compaction::tokens;
use serde_json::{Value, json};
use std::{hint::black_box, time::Instant};

// Adapted from HumanEval/26 and /158. See benchmarks/HumanEval.LICENSE.
// Each fixed script has a user request, then a read, a failed test and a repair.
// An annotation belongs to the input just observed, never to the outgoing call.
struct Task {
    name: &'static str,
    prompt: &'static str,
    source: &'static str,
    failures: String,
    fix: &'static str,
    notes: [&'static str; 3],
}

fn duplicates() -> Task {
    let mut failures = String::new();
    for (input, expected) in [
        (vec![8, 2, 8, 3], vec![2, 3]),
        (vec![9, 2, 9, 9, 0, -2], vec![2, 0, -2]),
        (vec![1, 1], vec![]),
    ] {
        let mut actual = input.clone();
        actual.dedup();
        let fixed: Vec<_> = input
            .iter()
            .copied()
            .filter(|x| input.iter().filter(|y| *y == x).count() == 1)
            .collect();
        assert_eq!(fixed, expected);
        assert_ne!(actual, expected);
        failures.push_str(&format!(
            "FAIL input={input:?} expected={expected:?} actual={actual:?}\n"
        ));
    }
    Task {
        name: "duplicates",
        prompt: "Fix solve: discard every occurrence of repeated integers. Keep original order, including negatives.",
        source: "fn solve(mut xs: Vec<i32>) -> Vec<i32> { xs.dedup(); xs }",
        failures,
        fix: "fn solve(xs: Vec<i32>) -> Vec<i32> { xs.iter().copied().filter(|x| xs.iter().filter(|y| *y == x).count() == 1).collect() }",
        notes: [
            "⏮Keep only singleton integers in original order.⏭",
            "⏮Vec::dedup only merges adjacent equals.⏭",
            "⏮Filter by total frequency == 1, including negatives.⏭",
        ],
    }
}

fn words() -> Task {
    let mut failures = String::new();
    for (input, expected) in [
        (vec!["zzz", "zy", "xy"], "xy"),
        (vec!["abc", "cba"], "abc"),
        (vec!["éééé", "世界"], "世界"),
    ] {
        let actual = *input.iter().max_by_key(|w| w.len()).unwrap();
        let fixed = input.iter().copied().min_by_key(|w| {
            (
                std::cmp::Reverse(w.chars().collect::<std::collections::HashSet<_>>().len()),
                *w,
            )
        });
        assert_eq!(fixed, Some(expected));
        assert_ne!(actual, expected);
        failures.push_str(&format!(
            "FAIL input={input:?} expected={expected:?} actual={actual:?}\n"
        ));
    }
    Task {
        name: "words",
        prompt: "Fix solve for a nonempty list: most distinct Unicode characters wins; break ties lexicographically smallest.",
        source: "fn solve<'a>(xs: &[&'a str]) -> &'a str { xs.iter().max_by_key(|w| w.len()).unwrap() }",
        failures,
        fix: "fn solve<'a>(xs: &[&'a str]) -> &'a str { xs.iter().copied().min_by_key(|w| (std::cmp::Reverse(w.chars().collect::<std::collections::HashSet<_>>().len()), *w)).unwrap() }",
        notes: [
            "⏮Max distinct Unicode chars; lexicographically first tie.⏭",
            "⏮Current max_by_key counts bytes, last tie.⏭",
            "⏮Use min_by_key on (Reverse(distinct chars), word).⏭",
        ],
    }
}

#[derive(Clone, Copy, Debug)]
enum Policy {
    Full,
    Marked,
}

fn project(annotation: &str, group: &[Value]) -> Option<Value> {
    let text = annotation.strip_prefix('⏮')?.strip_suffix('⏭')?;
    if text.trim().is_empty() || text.contains(['⏮', '⏭']) {
        return None;
    }
    let note = json!({"role":"assistant", "content":text});
    (tokens(std::slice::from_ref(&note)) < tokens(group)).then_some(note)
}

#[derive(Default)]
struct Trace {
    requests: Vec<Vec<u8>>,
    output: Vec<Value>,
}

fn replay(http: &Transport, tools: &[Value], task: &Task, policy: Policy) -> Trace {
    let instructions = match policy {
        Policy::Full => "Repair the Rust function. Run tests.",
        Policy::Marked => {
            "Repair the Rust function. Run tests. Add one short ⏮memory⏭ per observation."
        }
    };
    let mut trace = Trace::default();
    let mut history = vec![json!({"role":"user", "content":task.prompt})];
    let commands = [
        "cat solve.rs".to_owned(),
        "rustc --test tests.rs && ./tests".to_owned(),
        format!(
            "cat > solve.rs <<'RS'\n{}\nRS\nrustc --test tests.rs && ./tests",
            task.fix
        ),
    ];
    let descriptions = [
        "Read the current Rust function",
        "Run the small regression suite",
        "Replace the function and rerun tests",
    ];
    let results = [
        task.source,
        &task.failures,
        "test result: ok. 3 passed; 0 failed",
    ];
    let mut start = 0;
    for i in 0..=commands.len() {
        let body = responses_body(http, &history, instructions, tools, false);
        trace.requests.push(serde_json::to_vec(&body).unwrap());
        if i == commands.len() {
            break;
        }
        if let Policy::Marked = policy {
            trace.output.push(json!(task.notes[i]));
            if let Some(note) = project(task.notes[i], &history[start..]) {
                history.truncate(start);
                history.push(note);
            }
        }
        start = history.len();
        let call = json!({"type":"function_call", "call_id":i.to_string(), "name":"bash",
            "arguments":json!({"command":commands[i],"description":descriptions[i]}).to_string()});
        trace.output.push(call.clone());
        history.push(call);
        history.push(
            json!({"type":"function_call_output", "call_id":i.to_string(), "output":results[i]}),
        );
    }
    trace.output.push(json!("Fixed; all three tests passed."));
    trace
}

#[test]
fn marked_replay() -> anyhow::Result<()> {
    let group = [json!({"role":"user", "content":"012345678901234567890123456789"})];
    let observations = [
        "⏮ok⏭",
        "",
        "⏮missing",
        "⏮  ⏭",
        "⏮a⏭⏮b⏭",
        "⏮a⏮b⏭⏭",
        "⏭a⏮",
        "⏮012345678901234567890123456789⏭",
    ]
    .map(|s| u8::from(project(s, &group).is_some()));
    assert_eq!(observations, [1, 0, 0, 0, 0, 0, 0, 0]);
    crate::receipts::observe("markedProjection.json", &[observations]);
    let dir = tempfile::tempdir()?;
    let store = Store(dir.path().to_owned());
    let client = reqwest::blocking::Client::new();
    let auth = OpenAi::new(&client);
    let route = Route {
        provider: RESPONSES.into(),
        model: "offline".into(),
        base: "http://127.0.0.1".into(),
        effort: "high".into(),
        mode: "none".into(),
        key: None,
        gateway: Value::Null,
    };
    let http = Transport::new(&store, &route, &auth, None)?;
    let tools = [crate::shell::spec()];
    for task in [duplicates(), words()] {
        for policy in [Policy::Full, Policy::Marked] {
            let trace = replay(&http, &tools, &task, policy);
            let mut input = 0;
            for (i, wire) in trace.requests.iter().enumerate() {
                let body: Value = serde_json::from_slice(wire)?;
                let items = body["input"].as_array().unwrap();
                if i > 0 {
                    let n = items.len();
                    assert_eq!(items[n - 1]["type"], "function_call_output");
                    assert_eq!(items[n - 2]["type"], "function_call");
                    assert_eq!(items[n - 1]["call_id"], items[n - 2]["call_id"]);
                    let pairs = items
                        .iter()
                        .filter(|v| v["type"] == "function_call")
                        .count();
                    assert_eq!(
                        pairs,
                        if matches!(policy, Policy::Marked) {
                            1
                        } else {
                            i
                        }
                    );
                }
                input += tokens(std::slice::from_ref(&body));
            }
            let output = tokens(&trace.output);
            let bytes: usize = trace.requests.iter().map(Vec::len).sum();
            println!(
                "{} {policy:?} bytes={bytes} input~{input} output~{output} total~{}",
                task.name,
                input + output
            );
        }
        if cfg!(debug_assertions) {
            continue;
        }
        // Alternate order; report a median per four-request replay, never assert speed.
        let mut samples = [Vec::new(), Vec::new()];
        for cycle in 0..31 {
            for slot in 0..2 {
                let index = (cycle + slot) % 2;
                let policy = [Policy::Full, Policy::Marked][index];
                let start = Instant::now();
                for _ in 0..20 {
                    black_box(replay(&http, &tools, &task, policy));
                }
                samples[index].push(start.elapsed().as_nanos() / 20);
            }
        }
        for times in &mut samples {
            times.sort_unstable();
        }
        println!(
            "{} median_ns full={} marked={}",
            task.name, samples[0][15], samples[1][15]
        );
    }
    Ok(())
}
