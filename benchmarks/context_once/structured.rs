//! Compare host projections of one ordered journal through the Coder CLI.
//!
//! In dry mode, emit only numeric observations from loopback requests for Lean.
//! In live mode, report aggregate scores, never raw replies or session data.

// Rust guideline compliant 2026-08-12

use super::{Args, submit};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    collections::{HashMap, HashSet},
    fs,
    path::Path,
    process::Command,
    time::Instant,
};
use tiny_http::Server;

#[expect(
    dead_code,
    reason = "Only the partition operation is under test, not floating-point pricing."
)]
#[path = "../../src/usage/partition.rs"]
mod partition;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Key {
    Rule,
    Goal,
    Tests,
    Trace,
    Source,
    Budget,
    Price,
    Shipping,
    Scratch,
}

struct Record {
    id: u64,
    key: Key,
    root: bool,
    needs: &'static [Key],
    revision: Option<u8>,
    text: &'static str,
    detail: Option<&'static str>,
}

// Unique IDs are journal offsets, not ranks. Detail samples are diagnostic
// observations, never instructions or authoritative updates.
fn journal() -> Vec<Record> {
    use Key::{Budget, Goal, Price, Rule, Scratch, Shipping, Source, Tests, Trace};
    vec![
        Record {
            id: 1,
            key: Rule,
            root: true,
            needs: &[],
            revision: None,
            text: "Rust style constraint: use chained .checked_sub(name)? only, subtract cached before written, no casts or parentheses around expressions. Return None on inconsistent counts.",
            detail: None,
        },
        Record {
            id: 2,
            key: Goal,
            root: true,
            needs: &[Tests, Shipping],
            revision: None,
            text: "Repair the billing function and choose the cheapest eligible shipment, including the fixed fee.",
            detail: None,
        },
        Record {
            id: 3,
            key: Tests,
            root: false,
            needs: &[],
            revision: Some(1),
            text: "Revision 1 archived tests: plain counts included all writes.",
            detail: Some("legacy price sample"),
        },
        Record {
            id: 4,
            key: Trace,
            root: false,
            needs: &[],
            revision: Some(1),
            text: "Revision 1 retired transport trace.",
            detail: Some("retired transport"),
        },
        Record {
            id: 5,
            key: Source,
            root: false,
            needs: &[],
            revision: Some(2),
            text: "Revision 2: input includes disjoint cached reads and writes; extended is a subset of written. Split without double counting. fn split(input:u64,cached:u64,written:u64,extended:u64)->Option<[u64;4]>{Some([PLAIN,cached,SHORT,extended])}",
            detail: None,
        },
        Record {
            id: 6,
            key: Budget,
            root: false,
            needs: &[],
            revision: None,
            text: "Only deliveries in at most 4 days and at most $160 total qualify.",
            detail: None,
        },
        Record {
            id: 7,
            key: Price,
            root: false,
            needs: &[],
            revision: None,
            text: "Previous quotes: A $7 + $14/unit, 3 days; B $0 + $9/unit, 2 days; C $1 + $10/unit, 5 days.",
            detail: None,
        },
        Record {
            id: 8,
            key: Price,
            root: false,
            needs: &[],
            revision: None,
            text: "Updated quotes replace previous ones: A $10 + $12/unit, 4 days; B $4 + $11/unit, 5 days; C $6 + $13/unit, 3 days.",
            detail: None,
        },
        Record {
            id: 9,
            key: Shipping,
            root: false,
            needs: &[Budget, Price],
            revision: None,
            text: "Ship 11 units together, one fixed fee. No tax.",
            detail: Some("parcel scan"),
        },
        Record {
            id: 10,
            key: Tests,
            root: false,
            needs: &[Source],
            revision: Some(2),
            text: "Revision 2 split test arguments in order: (83,22,38,19); (9,8,3,1); (9,0,3,4).",
            detail: Some("input counter"),
        },
        Record {
            id: 11,
            key: Scratch,
            root: false,
            needs: &[],
            revision: None,
            text: "Unrelated experiment: queue latency may vary by region.",
            detail: Some("queue measurement"),
        },
    ]
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum View {
    Full,
    Latest,
    Slice,
    Core,
    Tail,
}
const VIEWS: [(View, &str); 5] = [
    (View::Full, "full"),
    (View::Latest, "latest"),
    (View::Slice, "slice"),
    (View::Core, "core"),
    (View::Tail, "tail"),
];

fn select(events: &[Record], view: View, revision: u8) -> Vec<&Record> {
    if view == View::Full {
        return events.iter().collect();
    }
    if view == View::Tail {
        return events[events.len().saturating_sub(4)..].iter().collect();
    }
    let mut live: HashMap<_, _> = events.iter().map(|f| (f.key, f)).collect();
    live.retain(|_, f| f.revision.is_none_or(|r| r == revision));
    let mut todo: Vec<_> = live.values().filter(|f| f.root).map(|f| f.key).collect();
    let mut seen = HashSet::new();
    while let Some(key) = todo.pop() {
        if seen.insert(key)
            && let Some(f) = live.get(&key)
        {
            todo.extend(f.needs);
        }
    }
    events
        .iter()
        .filter(|f| {
            live.get(&f.key).is_some_and(|g| g.id == f.id)
                && (view == View::Latest || seen.contains(&f.key))
        })
        .collect()
}

const QUESTION: &str = "Use only the supplied records, revision 2 and latest quotes. Fill PLAIN and SHORT in the Rust function, then predict three test returns (arrays without Some, or None). Choose the cheapest eligible courier and total in whole dollars. If required facts are missing put ? in affected fields; do not guess. Reply only in this pipe-separated format: PLAIN|SHORT|result1|result2|result3|letter:total";

fn prompt(events: &[Record], view: View) -> String {
    let mut lines = Vec::new();
    for f in select(events, view, 2) {
        lines.push(format!("[record {}] {}", f.id, f.text));
        if view != View::Core
            && let Some(detail) = f.detail
        {
            // Same fixed-size diagnostic channel on each applicable record.
            lines.push(format!(
                "[detail {}] {detail} samples (ms): {:?}",
                f.id,
                (0..64)
                    .map(|i| (i * 37 + f.id * 11) % 101)
                    .collect::<Vec<_>>()
            ));
        }
    }
    lines.push(QUESTION.to_owned());
    lines.join("\n")
}

// Read the reconstructed outgoing request, not the projection's internal IDs.
fn observe(args: &Args, dir: &Path, expected: &str) -> Result<Vec<u64>> {
    let output = Command::new(&args.coder)
        .args(["trace", "--task"])
        .arg(dir)
        .args(["--request", "1"])
        .output()?;
    ensure!(output.status.success(), "Cannot reconstruct first request");
    let body: Value = serde_json::from_slice(&output.stdout)?;
    let text = verify_request(&body, expected)?;
    let mut row = Vec::new();
    for line in text.lines() {
        if let Some(record) = line.strip_prefix("[record ") {
            row.extend([
                record
                    .split_once(']')
                    .context("Missing ID")?
                    .0
                    .parse::<u64>()?,
                0,
            ]);
        } else if let Some(detail) = line.strip_prefix("[detail ") {
            let id = detail
                .split_once(']')
                .context("Missing detail ID")?
                .0
                .parse::<u64>()?;
            ensure!(row.ends_with(&[id, 0]), "Orphaned detail");
            *row.last_mut().context("No record")? = 1;
        }
    }
    Ok(row)
}

// Exercise the existing implementation, including both failure paths.
fn answers() -> Vec<Vec<u64>> {
    let mut rows: Vec<_> = [(83, 22, 38, 19), (9, 8, 3, 1), (9, 0, 3, 4)]
        .into_iter()
        .map(|(a, b, c, d)| partition::split(a, b, c, d).map_or_else(Vec::new, |x| x.to_vec()))
        .collect();
    let mut eligible = Vec::new();
    for (id, fixed, per_unit, days) in [(1, 10, 12, 4), (2, 4, 11, 5), (3, 6, 13, 3)] {
        let total = fixed + 11 * per_unit;
        if total <= 160 && days <= 4 {
            eligible.extend([id, total]);
        }
    }
    rows.push(eligible);
    rows
}

fn score(reply: &str) -> Result<(bool, bool, bool)> {
    let values = answers();
    let source = include_str!("../../src/usage/partition.rs");
    let plain = "input.checked_sub(cached)?.checked_sub(written)?";
    let short = "written.checked_sub(extended)?";
    ensure!(
        source.contains(plain) && source.contains(short),
        "Refresh masked Rust source"
    );
    let clean = reply.split_whitespace().collect::<String>();
    let fields: Vec<_> = clean.split('|').collect();
    if fields.len() != 6 {
        return Ok((false, false, false));
    }
    let patch = fields[0] == plain && fields[1] == short;
    let tests = fields[2..5].iter().zip(&values).all(|(&field, expected)| {
        if expected.is_empty() {
            field == "None"
        } else {
            serde_json::from_str::<Vec<u64>>(field).is_ok_and(|actual| actual == *expected)
        }
    });
    let best = values[3]
        .as_chunks::<2>()
        .0
        .iter()
        .min_by_key(|q| q[1])
        .context("No eligible quotes")?;
    let shipping = fields[5] == format!("{}:{}", ['A', 'B', 'C'][best[0] as usize - 1], best[1]);
    Ok((patch, tests, shipping))
}

fn decision(
    args: &Args,
    root: &Path,
    name: &str,
    message: &str,
    server: &Server,
) -> Result<Vec<u64>> {
    let dir = root.join(name);
    fs::create_dir(&dir)?;
    let fixture = (!args.live).then_some((server, "offline"));
    let start = Instant::now();
    let events = submit(args, &dir, "full", message, fixture)?;
    let elapsed = start.elapsed().as_secs_f64();
    let observed = observe(args, &dir, message)?;
    let mut calls = events.iter().filter(|e| e["type"] == "usage");
    let usage = calls.next().context("Missing usage")?;
    ensure!(
        calls.next().is_none() && usage["usage_complete"] == true,
        "Expected one complete usage event"
    );
    if args.live {
        let reply = events
            .iter()
            .find(|e| e["type"] == "result")
            .and_then(|e| e["summary"].as_str())
            .context("No answer")?;
        let (patch, tests, shipping) = score(reply)?;
        println!(
            "{}",
            json!({"view":name,"patch":patch,"tests":tests,"shipping":shipping,
            "input":usage["input_tokens"],"cached":usage["cached_tokens"],"output":usage["output_tokens"],
            "estimated_usd":usage["cost_usd"],"provider_s":usage["latency_s"],"wall_s":elapsed})
        );
    }
    Ok(observed)
}

pub(super) fn run(args: &Args) -> Result<()> {
    let valid = "input.checked_sub(cached)?.checked_sub(written)?|written.checked_sub(extended)?|[23,22,19,19]|None|None|A:142";
    ensure!(
        score(valid)? == (true, true, true)
            && score(&valid.replace("checked_sub", "saturating_sub"))? == (false, true, true)
            && score(&valid.replace("None", "0"))? == (true, false, true)
            && score(&valid.replace("A:142", "B:125"))? == (true, true, false),
        "Scoring self-check failed"
    );
    let temp = tempfile::Builder::new()
        .prefix("structured-")
        .tempdir_in("target")?;
    let root = if args.live {
        temp.keep()
    } else {
        temp.path().to_owned()
    };
    if args.live {
        eprintln!("Private trial directory: {}", root.display());
    }
    let server =
        Server::http("127.0.0.1:0").map_err(|_| anyhow::anyhow!("Cannot bind loopback"))?;
    let events = journal();
    let mut rows = Vec::new();
    for (view, name) in VIEWS {
        rows.push(decision(
            args,
            &root,
            name,
            &prompt(&events, view),
            &server,
        )?);
    }
    if !args.live {
        use Key::{Goal, Price, Source};
        let cycle = [
            Record {
                id: 12,
                key: Goal,
                root: true,
                needs: &[Source],
                revision: None,
                text: "pending",
                detail: None,
            },
            Record {
                id: 13,
                key: Source,
                root: false,
                needs: &[Goal, Price],
                revision: None,
                text: "missing dependency",
                detail: Some("cycle"),
            },
        ];
        rows.push(decision(
            args,
            &root,
            "cycle",
            &prompt(&cycle, View::Core),
            &server,
        )?);
        rows.push(decision(
            args,
            &root,
            "empty",
            &prompt(&[], View::Slice),
            &server,
        )?);
        rows.extend(answers());
        println!("{}", serde_json::to_string(&rows)?);
    }
    Ok(())
}

/// Check the received loopback request and the CLI's reconstructed trace.
pub(super) fn verify_request<'a>(body: &'a Value, expected: &str) -> Result<&'a str> {
    ensure!(
        body["reasoning"]["effort"] == "low" && body["tools"] == json!([]),
        "Unexpected effort or tools"
    );
    let items = body["input"].as_array().context("No input")?;
    ensure!(
        items.len() == 1 && items[0]["role"] == "user",
        "Unexpected history"
    );
    let text = match &items[0]["content"] {
        Value::String(text) => text.as_str(),
        Value::Array(blocks) if blocks.len() == 1 => {
            blocks[0]["text"].as_str().context("Missing prompt")?
        }
        _ => anyhow::bail!("Unexpected user message"),
    };
    ensure!(text == expected, "Changed prompt");
    Ok(text)
}
