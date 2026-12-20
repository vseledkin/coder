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
fn stats_read_usage_even_when_the_provider_config_cannot_resume() {
    let f = Fixture::new();
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs();
    for (id, calls) in [("legacy", 2), ("partial", 1)] {
        let dir = f.home.path().join("sessions").join(id);
        fs::create_dir_all(dir.join(".state")).unwrap();
        fs::write(
            dir.join("session.json"),
            json!({"id":id,"cwd":f.home.path()}).to_string(),
        )
        .unwrap();
        fs::write(dir.join("config.json"), "broken").unwrap();
        fs::write(
            dir.join(".state/meta.json"),
            json!({
                "turn":calls,"model_calls":calls,"input_tokens":40,"output_tokens":8,"cost_usd":0.05
            })
            .to_string(),
        )
        .unwrap();
    }
    log(
        &f,
        "sessions/legacy/log/journal.jsonl",
        &[
            json!({"kind":"model_call","ts":now,"request_model":"first","input_tokens":4,"output_tokens":3,"cost_usd":0.01}),
            json!({"kind":"model_call","ts":now,"request_model":"second","input_tokens":36,"output_tokens":5,"cost_usd":0.04}),
        ],
    );
    let by_model = stats(&f, &["--by-model"]);
    for row in [
        "first · 7 days · 1 call · 4 input · 3 output",
        "second · 7 days · 1 call · 36 input · 5 output",
        "unknown · 7 days · 1 call · 40 input · 8 output",
    ] {
        assert!(by_model.contains(row), "{by_model}");
    }
    assert!(
        by_model.lines().all(|line| !line.contains("% cached")),
        "{by_model}"
    );
    let total = stats(&f, &[]);
    assert!(
        total.contains(
            "3 calls · 80 input · 16 output · $0.100000 known cost · 0 unpriced · 2 sessions"
        ),
        "{total}"
    );
    // Older model_call records do not carry their own billing mode.
    let path = f.home.path().join("sessions/legacy/.state/meta.json");
    let mut meta: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    meta["auth"] = json!("chatgpt");
    fs::write(path, meta.to_string()).unwrap();
    let by_model = stats(&f, &["--by-model"]);
    assert!(by_model.contains("≈$0.010000 at API prices"), "{by_model}");
    assert!(by_model.contains("≈$0.040000 at API prices"), "{by_model}");
    assert!(by_model.contains("$0.050000 known cost"), "{by_model}");
}

#[test]
fn invalid_saved_cache_counts_preserve_cost_but_hide_percentages() {
    use std::{io::Write, process::Stdio};
    let f = Fixture::new();
    let child = f.task(&[]);
    super::reply(f.request("/responses"), 200, super::text("done"));
    success(child);
    let dir = super::runtime::session(&f);
    let id = dir.file_name().unwrap().to_str().unwrap();
    fs::write(dir.join("log/journal.jsonl"), "").unwrap();
    let path = dir.join(".state/meta.json");
    let mut meta: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    meta["input_tokens"] = json!(10);
    meta["output_tokens"] = json!(2);
    meta["cost_usd"] = json!(0.42);
    meta["cost_known"] = json!(true);
    for (read, write, valid) in [
        (json!(15), json!(0), false),
        (json!(9), json!(2), false),
        (json!(-1), json!(0), false),
        (json!(1), json!("invalid"), false),
        (json!(9), json!(1), true),
    ] {
        meta["usage_complete"] = json!(true);
        meta["cached_tokens"] = read;
        meta["cache_write_tokens"] = write;
        fs::write(&path, meta.to_string()).unwrap();
        let report = stats(&f, &[]);
        assert_eq!(report.contains("partial token counts"), !valid, "{report}");
        assert_eq!(report.contains("% cached"), valid, "{report}");
        assert!(
            report.contains("$0.420000 known cost · 0 unpriced"),
            "{report}"
        );
        let exported = success(f.cmd(&["sessions", "export", id]).spawn().unwrap());
        assert_eq!(
            exported.contains("total tokens unknown"),
            !valid,
            "{exported}"
        );
        assert!(exported.contains("$0.42"), "{exported}");
        let mut child = f
            .cmd(&["-c", "--plain"])
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        writeln!(child.stdin.take().unwrap(), "/usage\n/quit").unwrap();
        let usage = success(child);
        assert_eq!(usage.contains("total tokens unknown"), !valid, "{usage}");
        assert!(usage.contains("$0.42"), "{usage}");
    }
}

#[test]
fn external_usage_applies_long_context_prices_to_individual_calls() {
    let f = Fixture::new();
    log(
        &f,
        ".codex/sessions/rollout-long.jsonl",
        &[
            context("gw-gpt-6-astra"),
            snapshot(
                json!({"input_tokens":300000,"cached_input_tokens":200000,"output_tokens":1000}),
            ),
            snapshot(
                json!({"input_tokens":310000,"cached_input_tokens":200000,"output_tokens":1100}),
            ),
        ],
    );
    log(
        &f,
        ".claude/projects/work/session.jsonl",
        &[json!({
            "type":"assistant","message":{"model":"gpt-6.1-sol","usage":{
                "input_tokens":5000,"cache_read_input_tokens":80000,"cache_creation_input_tokens":15000,"output_tokens":2000
            }}
        })],
    );
    let report = stats(&f, &["--by-model"]);
    assert!(
        report.contains("310000 input · 1100 output · ≈$2.580000 at API prices"),
        "{report}"
    );
    assert!(
        report.contains("100000 input · 2000 output · ≈$0.075500 at API prices"),
        "{report}"
    );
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
        claude.contains("≈$0.000360 at API prices · 2 unpriced"),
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

#[test]
fn recovered_receipts_keep_original_day_and_count_once_across_forks() {
    let f = Fixture::new();
    let child = f.task(&[]);
    let mut response = super::text("done");
    response["usage"] = json!({"input_tokens":10,"output_tokens":1,"cost_usd":0.01});
    super::reply(f.request("/responses"), 200, response);
    success(child);
    let dir = super::runtime::session(&f);
    let id = dir.file_name().unwrap().to_str().unwrap();
    let meta_path = dir.join(".state/meta.json");
    let mut meta: Value = serde_json::from_slice(&fs::read(&meta_path).unwrap()).unwrap();
    let ts = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs()
        - 2 * 86400;
    // An already debited summary, interrupted before journal append.
    meta["billing_receipt"] = json!({"type":"usage","purpose":"compaction","billing_id":"shared-summary",
        "model":"summary-model","ts":ts,"cost_usd":0.12,"input_tokens":50,"output_tokens":3});
    meta["model_calls"] = json!(2);
    meta["cost_usd"] = json!(0.13);
    meta["input_tokens"] = json!(60);
    meta["output_tokens"] = json!(4);
    fs::write(&meta_path, meta.to_string()).unwrap();
    let mut rows = vec![];
    for stage in 0..4 {
        if stage > 0 {
            let mut cmd = f.cmd(&["--resume", id, "--plain"]);
            if stage == 1 {
                cmd.arg("--fork");
            }
            success(cmd.spawn().unwrap());
        }
        let all = stats(&f, &[]);
        let day = stats(&f, &["--days", "1"]);
        let by_model = stats(&f, &["--by-model"]);
        assert!(
            all.contains("2 calls · 60 input · 4 output · $0.130000"),
            "stage {stage}: {all}"
        );
        assert!(
            day.contains("1 call · 10 input · 1 output · $0.010000"),
            "stage {stage}: {day}"
        );
        assert!(
            by_model.contains("summary-model · 7 days · 1 call"),
            "{by_model}"
        );
        let mut charges = vec![];
        for entry in fs::read_dir(dir.parent().unwrap()).unwrap() {
            let journal =
                fs::read_to_string(entry.unwrap().path().join("log/journal.jsonl")).unwrap();
            charges.extend(
                journal
                    .lines()
                    .filter_map(|s| serde_json::from_str::<Value>(s).ok())
                    .filter(|v| v["billing_id"] == "shared-summary"),
            );
        }
        let calls = |s: &str| {
            s.split(" · ")
                .nth(2)
                .unwrap()
                .split_whitespace()
                .next()
                .unwrap()
                .parse::<u64>()
                .unwrap()
        };
        rows.push(vec![
            stage,
            charges.len() as u64,
            calls(&all),
            calls(&day),
            charges
                .iter()
                .filter(|v| v["ts"].as_f64() == Some(ts as f64))
                .count() as u64,
        ]);
    }
    super::design::observe("forkBilling.json", &rows);
}
