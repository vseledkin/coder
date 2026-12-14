//! Exercise statistics with synthetic Coder journals and external usage logs.

// Rust guideline compliant 2026-08-12

use super::{Fixture, success};
use serde_json::{Value, json};
use std::{
    fs,
    path::PathBuf,
    time::{Duration, SystemTime, UNIX_EPOCH},
};

fn log(f: &Fixture, path: &str, events: &[Value]) -> PathBuf {
    let path = f.home.path().join(path);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(
        &path,
        events
            .iter()
            .map(Value::to_string)
            .collect::<Vec<_>>()
            .join("\n"),
    )
    .unwrap();
    path
}

fn context(model: &str) -> Value {
    json!({"type":"turn_context","payload":{"model":model}})
}

fn snapshot(total: Value) -> Value {
    json!({"type":"event_msg","payload":{"type":"token_count","info":{"total_token_usage":total}}})
}

fn stats(f: &Fixture, args: &[&str]) -> String {
    success(f.cmd(&["stats"]).args(args).spawn().unwrap())
}

#[test]
fn codex_deltas_follow_the_model_at_each_snapshot() {
    let f = Fixture::new();
    log(
        &f,
        ".codex/sessions/2026/rollout-live.jsonl",
        &[
            context("first"),
            snapshot(json!({"input_tokens":10,"cached_input_tokens":5,"output_tokens":1})),
            context("second\nmodel"),
            snapshot(json!({"input_tokens":40,"cached_input_tokens":8,"output_tokens":4})),
            context("first"),
            snapshot(json!({"input_tokens":50,"cached_input_tokens":15,"output_tokens":6})),
            context("unused"),
        ],
    );
    let grouped = stats(&f, &["--by-model"]);
    let rows = grouped.lines().collect::<Vec<_>>();
    assert_eq!(rows.len(), 2, "{grouped}");
    assert!(rows[0].contains("Codex · second model · 7 days · 1 call · 30 input · 3 output"));
    assert!(rows[0].ends_with("1 session · 10% cached"));
    assert!(rows[1].contains("Codex · first · 7 days · 2 calls · 20 input · 3 output"));
    assert!(rows[1].ends_with("1 session · 60% cached"));
    let total = stats(&f, &[]);
    assert!(total.contains("3 calls · 50 input · 6 output"), "{total}");
    assert!(total.trim().ends_with("1 session · 30% cached"));
}

#[test]
fn imported_counts_require_evidence_and_real_deduplication_keys() {
    let f = Fixture::new();
    let model = "gpt-6-astra";
    let anonymous = |n| json!({"type":"assistant","message":{"model":model,"usage":{"input_tokens":n,"output_tokens":2}}});
    let mut identified = anonymous(json!(3));
    identified["requestId"] = json!("request");
    identified["message"]["id"] = json!("message");
    log(
        &f,
        ".claude/projects/work/one.jsonl",
        &[
            anonymous(json!(1)),
            anonymous(json!(2)),
            identified.clone(),
            identified,
            json!({"type":"assistant","message":{"model":model,"usage":{"input_tokens":0}}}),
            anonymous(json!("bad")),
        ],
    );
    log(
        &f,
        ".codex/sessions/rollout-invalid.jsonl",
        &[
            context(model),
            snapshot(json!({"input_tokens":10,"cached_input_tokens":15,"output_tokens":2})),
        ],
    );
    log(
        &f,
        ".codex/sessions/rollout-reset.jsonl",
        &[
            context("old"),
            snapshot(json!({"input_tokens":60,"output_tokens":4})),
            context("new"),
            snapshot(json!({"input_tokens":20,"output_tokens":2})),
        ],
    );
    let grouped = stats(&f, &["--by-model"]);
    let row = |prefix: &str| {
        grouped
            .lines()
            .find(|line| line.starts_with(prefix))
            .unwrap_or_else(|| panic!("{grouped}"))
    };
    let claude = row("Claude Code");
    assert!(
        claude.contains("5 calls · partial token counts (6 input · 8 output)"),
        "{claude}"
    );
    assert!(
        claude.contains("$0.000360 known cost · 2 unpriced"),
        "{claude}"
    );
    let invalid = row("Codex · gpt-6-astra");
    assert!(
        invalid.contains("partial token counts (10 input · 2 output)"),
        "{invalid}"
    );
    assert!(invalid.contains("$0.000000 known cost · 1 unpriced"));
    let reset = row("Codex · unknown");
    assert!(
        reset.contains("2 calls · partial token counts (20 input · 2 output)"),
        "{reset}"
    );
    assert!(!grouped.contains("% cached"));
}

#[test]
fn statistics_apply_fractional_windows_to_events_and_external_files() {
    let f = Fixture::new();
    let now = SystemTime::now();
    let recent = now.duration_since(UNIX_EPOCH).unwrap().as_secs();
    let older = recent - 18 * 3600;
    let dir = f.home.path().join("sessions/example");
    fs::create_dir_all(&dir).unwrap();
    fs::write(
        dir.join("session.json"),
        json!({"id":"example","cwd":f.home.path()}).to_string(),
    )
    .unwrap();
    fs::write(dir.join("config.json"), r#"{"model":"default"}"#).unwrap();
    fs::write(
        dir.join("messages.json"),
        json!([{"time":older}]).to_string(),
    )
    .unwrap();
    let call = |model: &str, time| json!({"kind":"model_call","ts":time,"request_model":model,"input_tokens":4,"output_tokens":1,"cost_usd":0.1});
    log(
        &f,
        "sessions/example/log/journal.jsonl",
        &[
            call("inherited", recent),
            json!({"type":"fork_origin"}),
            call("expired", older),
            call("recent", recent),
        ],
    );
    let rollout = log(
        &f,
        ".codex/sessions/rollout-old.jsonl",
        &[
            context("external"),
            snapshot(json!({"input_tokens":1,"output_tokens":1})),
        ],
    );
    fs::File::open(rollout)
        .unwrap()
        .set_modified(now - Duration::from_secs(18 * 3600))
        .unwrap();
    let half = stats(&f, &["--by-model", "--days", "0.5"]);
    assert_eq!(half.lines().count(), 1, "{half}");
    assert!(
        half.contains("Coder · recent · 0.5 days · 1 call · 4 input · 1 output"),
        "{half}"
    );
    let day = stats(&f, &["--by-model", "--days", "1"]);
    assert_eq!(day.lines().count(), 3, "{day}");
    assert!(day.contains("Coder · expired") && day.contains("Codex · external"));
    assert!(!day.contains("inherited"));
}

#[test]
fn repeated_snapshots_and_revised_messages_count_once() {
    let f = Fixture::new();
    let count = |input, read, write, output| {
        snapshot(json!({
            "input_tokens":input, "cached_input_tokens":read, "cache_write_input_tokens":write, "output_tokens":output
        }))
    };
    let a = count(20, 3, 2, 1);
    let b = count(30, 5, 4, 3);
    log(
        &f,
        ".codex/sessions/rollout-one.jsonl",
        &[
            context("first"),
            a.clone(),
            a.clone(),
            context("unused"),
            a,
            context("second"),
            b.clone(),
            b,
            count(30, 5, 4, 4),
        ],
    );
    let msg = |id: &str, input: Value, output: Value| {
        json!({
            "type":"assistant","requestId":"req","message":{
                "id":id,"model":"streamed","usage":{"input_tokens":input,"output_tokens":output}
            }
        })
    };
    log(
        &f,
        ".claude/projects/p/chat.jsonl",
        &[
            msg("a", json!(20), json!(1)),
            msg("b", json!(4), Value::Null),
            msg("a", json!(20), json!(7)),
            msg("b", json!(4), json!(2)),
            msg("a", json!(20), json!(7)),
            msg("a", Value::Null, json!(0)),
        ],
    );
    let grouped = stats(&f, &["--by-model"]);
    assert!(!grouped.contains("unused"), "{grouped}");
    assert_eq!(grouped.lines().count(), 3, "{grouped}");
    let parse = |label: &str| {
        let line = grouped
            .lines()
            .find(|line| line.starts_with(label))
            .unwrap();
        assert!(!line.contains("partial"), "{grouped}");
        let fields: Vec<_> = line.split(" · ").collect();
        [3, 4, 5, 7, 8]
            .map(|i: usize| {
                fields[i]
                    .split_whitespace()
                    .next()
                    .unwrap()
                    .parse::<u64>()
                    .unwrap()
            })
            .to_vec()
    };
    let rows = vec![
        parse("Codex · first"),
        parse("Codex · second"),
        parse("Claude Code · streamed"),
    ];
    assert_eq!(rows, [[1, 20, 1, 1, 1], [2, 10, 3, 2, 1], [2, 24, 9, 2, 1]]);
    let total = stats(&f, &[]);
    assert!(
        total.contains("Codex · 7 days · 3 calls · 30 input · 4 output"),
        "{total}"
    );
    super::design::observe("uniqueUsage.json", &rows);
}

#[test]
fn repeated_snapshots_do_not_hide_a_counter_reset() {
    let f = Fixture::new();
    let a = snapshot(json!({"input_tokens":10, "output_tokens":2}));
    let b = snapshot(json!({"input_tokens":4, "output_tokens":1}));
    log(
        &f,
        ".codex/sessions/rollout-one.jsonl",
        &[
            context("real"),
            a.clone(),
            context("unused"),
            a,
            context("real"),
            b.clone(),
            b,
        ],
    );
    let grouped = stats(&f, &["--by-model"]);
    assert!(
        grouped.contains(
            "Codex · real · 7 days · 2 calls · partial token counts (4 input · 1 output)"
        ),
        "{grouped}"
    );
}
