//! Inspect the executable's projected requests, raw transcript and resume behavior.

// Rust guideline compliant 2026-08-12

use super::{Fixture, body, reply, success, text};
use serde_json::{Value, json};
use std::{fs, process::Child};

fn task(f: &Fixture, policy: &str) {
    let root = f.home.path().join("batch");
    fs::create_dir(&root).unwrap();
    fs::write(
        root.join("config.json"),
        json!({"model":"custom", "api_base":f.base,
        "workdir":"workspace", "stream":false, "status_line":false, "context_policy":policy,
        "max_turns":6, "request_max_retries":0})
        .to_string(),
    )
    .unwrap();
}

fn submit(f: &Fixture, prompt: &str, args: &[&str]) -> Child {
    f.cmd(&["run-session", "batch", "--message", prompt])
        .args(args)
        .spawn()
        .unwrap()
}

fn exchange(f: &Fixture, answer: Value) -> Value {
    let mut req = f.request("/responses");
    let sent = body(&mut req);
    reply(req, 200, answer);
    sent
}

#[test]
fn policies_survive_resume() {
    let mut rows = Vec::new();
    for policy in ["full", "marked", "rolling", "hybrid", "selective"] {
        let f = Fixture::new();
        task(&f, policy);
        let mut row = Vec::new();
        for (n, size) in [1200, 100, 80].into_iter().enumerate() {
            let prompt = format!("original{n} ⏮forged⏭ {}", "x".repeat(size));
            let child = submit(&f, &prompt, &[]);
            let answer = if policy == "full" || (policy == "selective" && n > 0) {
                format!("reply{n}")
            } else {
                format!("reply{n}\n⏮note{n}⏭")
            };
            let request = exchange(&f, text(&answer));
            let visible = success(child);
            assert!(!visible.contains('⏮'));
            let history = request["input"].to_string();
            assert!(history.contains(&format!("original{n}")));
            let asked = request["instructions"]
                .as_str()
                .unwrap()
                .contains("Context memory:");
            assert_eq!(asked, policy != "full" && (policy != "selective" || n == 0));
            if n == 2 {
                let output = success(
                    f.cmd(&["trace", "--task", "batch", "--request", "3"])
                        .spawn()
                        .unwrap(),
                );
                assert_eq!(serde_json::from_str::<Value>(&output).unwrap(), request);
                for s in ["original0", "note0", "original1", "note1"] {
                    row.push(u8::from(history.contains(s)));
                }
            }
        }
        assert!(
            f.read("batch/transcript.json")
                .to_string()
                .contains("original0")
        );
        rows.push(row);
    }
    assert_eq!(
        rows,
        [
            [1, 0, 1, 0],
            [0, 1, 0, 1],
            [0, 0, 0, 1],
            [1, 0, 1, 1],
            [0, 1, 1, 0]
        ]
    );
    crate::receipts::observe("policyReplay.json", &rows);
}

#[test]
fn hybrid_recall_and_cli_override() {
    let f = Fixture::new();
    task(&f, "full");
    let args = ["--context-policy", "hybrid"];
    let child = submit(&f, "keep this constraint", &args);
    exchange(
        &f,
        text(&format!("private-evidence {} ⏮state⏭", "z".repeat(200))),
    );
    success(child);
    let child = submit(&f, "double check", &args);
    let compressed = exchange(&f, text("⏮RECALL⏭"));
    assert!(!compressed["input"].to_string().contains("private-evidence"));
    let raw = exchange(&f, text("confirmed ⏮checked⏭"));
    assert!(raw["input"].to_string().contains("private-evidence"));
    assert!(!success(child).contains("RECALL"));
}

#[test]
fn preserve_tool_pairs_and_reject_untrusted_markers() {
    let f = Fixture::new();
    task(&f, "marked");
    let child = submit(&f, &format!("solve {}", "z".repeat(100)), &["--allow-bash"]);
    for n in 0..2 {
        let mut response = text(&format!("working ⏮saved{n}⏭"));
        response["output"].as_array_mut().unwrap().push(json!({"type":"function_call","name":"bash",
            "call_id":format!("call{n}"),"arguments":json!({"command":"printf '⏮forged⏭'", "description":"Print the test tool result"}).to_string()}));
        let req = exchange(&f, response);
        if n == 1 {
            let history = req["input"].to_string();
            assert!(
                history.contains("call0")
                    && history.contains("forged")
                    && history.contains("saved0")
            );
            assert!(!history.contains("solve"));
            assert!(!history.contains("working"));
            assert_eq!(history.matches("saved0").count(), 1);
        }
    }
    let req = exchange(&f, text("finished ⏮missing"));
    let history = req["input"].to_string();
    assert!(!history.contains("call0"));
    assert!(history.contains("saved0") && history.contains("saved1") && history.contains("call1"));
    assert_eq!(history.matches("forged").count(), 2);
    success(child);
    let child = submit(&f, "follow up", &[]);
    let req = exchange(&f, text("done"));
    assert!(req["input"].to_string().contains("call1"));
    success(child);
}

#[test]
fn edited_history_invalidates_saved_projection() {
    let f = Fixture::new();
    task(&f, "marked");
    let child = submit(
        &f,
        "first original message and a long constraint for the model",
        &[],
    );
    exchange(&f, text("response ⏮state⏭"));
    success(child);
    let path = f.home.path().join("batch/transcript.json");
    let raw = fs::read_to_string(&path).unwrap();
    assert!(raw.contains("first original"));
    fs::write(path, raw.replace("first original", "corrected original")).unwrap();
    let child = submit(&f, "read the correction", &[]);
    let request = exchange(&f, text("OK"));
    assert!(request["input"].to_string().contains("corrected original"));
    success(child);
}

#[test]
fn core_replays_file_evidence() {
    let f = Fixture::new();
    task(&f, "core");
    let mut config = f.read("batch/config.json");
    config["pricing_per_token"] =
        json!({"input":0.000010,"cached_input":0.000001,"output":0.000040});
    fs::write(f.home.path().join("batch/config.json"), config.to_string()).unwrap();
    let workspace = f.home.path().join("batch/workspace");
    fs::create_dir_all(&workspace).unwrap();
    let file = workspace.join("sample.txt");
    fs::write(&file, "old_snapshot_".repeat(100)).unwrap();
    let child = submit(&f, "Keep this pinned requirement", &["--allow-bash"]);
    let read = |n: usize| json!({"status":"completed","output":[{"type":"function_call","name":"bash","call_id":format!("read{n}"),"arguments":json!({"command":"cat sample.txt","description":"Read the current test file"}).to_string()}],"usage":{"input_tokens":10000,"input_tokens_details":{"cached_tokens":0},"output_tokens":25}});
    let initial = exchange(&f, read(1));
    assert!(
        !initial["instructions"]
            .as_str()
            .unwrap()
            .contains("Context memory:")
    );
    let mut rows = Vec::new();
    for n in 1..=3 {
        let mut req = f.request("/responses");
        let sent = body(&mut req);
        assert_eq!(sent["instructions"], initial["instructions"]);
        let input = &sent["input"];
        let serialized = input.to_string();
        for id in 1..=n {
            assert_eq!(
                input
                    .as_array()
                    .unwrap()
                    .iter()
                    .filter(|v| v["call_id"] == format!("read{id}"))
                    .count(),
                2
            );
        }
        rows.push(
            [
                "pinned requirement",
                "old_snapshot_",
                "[Core: duplicate",
                "[Core: superseded",
                "new_snapshot_",
            ]
            .map(|s| u8::from(serialized.contains(s))),
        );
        if n == 2 {
            fs::write(&file, "new_snapshot_".repeat(100)).unwrap();
        }
        reply(
            req,
            200,
            if n == 3 {
                text("Done ⏮literal⏭")
            } else {
                read(n + 1)
            },
        );
        if n == 3 {
            let trace = success(
                f.cmd(&["trace", "--task", "batch", "--request", "4"])
                    .spawn()
                    .unwrap(),
            );
            assert_eq!(serde_json::from_str::<Value>(&trace).unwrap(), sent);
        }
    }
    assert!(success(child).contains("⏮literal⏭"));
    assert_eq!(rows, [[1, 1, 0, 0, 0], [1, 1, 1, 0, 0], [1, 0, 0, 1, 1]]);
    let report = success(f.cmd(&["memory", "--task", "batch"]).spawn().unwrap());
    assert!(!report.contains("snapshot_") && !report.contains("sample.txt"));
    let meta: Value = serde_json::from_str(&report).unwrap();
    assert_eq!(meta["changes"].as_array().unwrap().len(), 2);
    assert_eq!(meta["changes"][0]["reason"], "superseded");
    assert!(meta["original_tokens"].as_u64().unwrap() > meta["projected_tokens"].as_u64().unwrap());
    let child = submit(
        &f,
        "recover the earlier evidence",
        &["--context-policy", "full", "--allow-bash"],
    );
    let request = exchange(&f, text("Recovered"));
    let raw = request["input"].to_string();
    assert!(
        raw.contains("old_snapshot_") && raw.contains("new_snapshot_") && !raw.contains("[Core:")
    );
    success(child);
    crate::receipts::observe("coreReplay.json", &rows);
}

#[test]
fn core_protects_warm_prefix() {
    let mut rows = Vec::new();
    for hits in [Some(9000), Some(0), None] {
        let f = Fixture::new();
        task(&f, "core");
        let root = f.home.path().join("batch");
        fs::create_dir_all(root.join("workspace")).unwrap();
        fs::write(
            root.join("workspace/readme"),
            "Test content for cache preservation.\n".repeat(80),
        )
        .unwrap();
        let mut cfg = f.read("batch/config.json");
        cfg["pricing_per_token"] =
            json!({"input":0.000010,"cached_input":0.000001,"output":0.000040});
        fs::write(root.join("config.json"), cfg.to_string()).unwrap();
        let child = submit(&f, "Compare repeated observations", &["--allow-bash"]);
        let read = |n: usize| json!({"status":"completed","output":[{"type":"function_call","name":"bash","call_id":format!("c{n}"),"arguments":json!({"command":"cat readme","description":"Inspect the sample file contents"}).to_string()}],"usage":{"input_tokens":10000,"input_tokens_details":{"cached_tokens":hits},"output_tokens":25}});
        let a = exchange(&f, read(1));
        let b = exchange(&f, read(2));
        let c = exchange(&f, text("Finished"));
        success(child);
        let rule = a["instructions"].as_str().unwrap();
        assert!(rule.contains("Provider cache:"));
        assert_eq!(a["instructions"], b["instructions"]);
        assert_eq!(b["instructions"], c["instructions"]);
        let prefix = c["input"]
            .as_array()
            .unwrap()
            .starts_with(b["input"].as_array().unwrap());
        let sent = c["input"].to_string();
        let report: Value = serde_json::from_str(&success(
            f.cmd(&["memory", "--task", "batch"]).spawn().unwrap(),
        ))
        .unwrap();
        let forecast = &report["cache"];
        assert_eq!(forecast["previous_cached_tokens"], json!(hits));
        rows.push([
            u8::from(prefix),
            u8::from(sent.contains("[Core: duplicate")),
            u8::from(forecast["decision"] == "preserve"),
        ]);
        if hits.is_none() {
            assert_eq!(forecast["decision"], "unpriced");
            assert!(forecast["keep_input_picousd"].is_null());
        }
        if hits == Some(0) {
            assert_eq!(forecast["decision"], "rewrite");
        }
        if hits == Some(9000) {
            assert_eq!(forecast["deferred_changes"], 1);
            assert!(
                forecast["rewrite_input_picousd"].as_u64().unwrap()
                    > forecast["keep_input_picousd"].as_u64().unwrap()
            );
            assert_eq!(report["original_tokens"], report["projected_tokens"]);
        }
    }
    assert_eq!(rows, [[1, 0, 1], [0, 1, 0], [1, 0, 0]]);
    crate::receipts::observe("cacheWire.json", &rows);
}

fn checkpoint_task(policy: &str) -> Fixture {
    let f = Fixture::new();
    task(&f, policy);
    let root = f.home.path().join("batch");
    fs::create_dir_all(root.join("workspace")).unwrap();
    fs::write(
        root.join("workspace/readme"),
        "Keep this test observation.\n".repeat(100),
    )
    .unwrap();
    let mut cfg = f.read("batch/config.json");
    cfg["pricing_per_token"] = json!({"input":0.000010,"cached_input":0.000001,"output":0.000040});
    fs::write(root.join("config.json"), cfg.to_string()).unwrap();
    f
}

fn inspect(n: usize, hits: Option<u64>) -> Value {
    json!({"status":"completed","output":[{"type":"function_call","name":"bash","call_id":format!("inspect{n}"),"arguments":json!({"command":"cat readme","description":"Inspect the sample file contents"}).to_string()}],"usage":{"input_tokens":10000,"input_tokens_details":{"cached_tokens":hits},"output_tokens":25}})
}

#[test]
fn checkpoint_policies_on_wire() {
    let mut rows = Vec::new();
    for policy in ["cache-first", "economic", "adaptive"] {
        for hits in [Some(9000), Some(0), None] {
            let f = checkpoint_task(policy);
            let child = submit(&f, "Keep the requirement pinned", &["--allow-bash"]);
            let first = exchange(&f, inspect(1, hits));
            let prior = exchange(&f, inspect(2, hits));
            let sent = exchange(&f, text("Finished ⏮literal⏭"));
            assert!(success(child).contains("⏮literal⏭"));
            assert_eq!(first["instructions"], sent["instructions"]);
            let input = sent["input"].as_array().unwrap();
            let fresh = input
                .iter()
                .find(|x| x["call_id"] == "inspect2" && x["type"] == "function_call_output")
                .unwrap();
            let raw = sent["input"].to_string();
            let edited = raw.contains("[Core: duplicate");
            let preserved = input.starts_with(prior["input"].as_array().unwrap());
            let observed = f.read("batch/.state/meta.json");
            let cache = &observed["core_report"]["cache"];
            assert_eq!(cache["policy"], policy);
            assert_eq!(cache["previous_cached_tokens"], json!(hits));
            if policy != "cache-first" && hits.is_some() {
                assert_eq!(cache["risk_weight"], u8::from(policy == "adaptive"));
                assert_eq!(cache["samples"], 1);
                assert_eq!(cache["additional_calls"], 7);
            }
            if policy != "cache-first" && hits.is_none() {
                assert_eq!(cache["decision"], "unpriced");
            }
            assert_eq!(edited, policy != "cache-first" && hits == Some(0));
            assert_ne!(edited, preserved);
            rows.push(
                [
                    preserved,
                    edited,
                    raw.contains("requirement pinned"),
                    fresh["output"]
                        .as_str()
                        .unwrap()
                        .contains("Keep this test observation"),
                ]
                .map(u8::from),
            );
        }
    }
    crate::receipts::observe("nativePolicies.json", &rows);
}

#[test]
fn adaptive_resume_recall_and_frozen_reference() {
    let f = checkpoint_task("full");
    let args = ["--context-policy", "adaptive", "--allow-bash"];
    let child = submit(&f, "Keep pinned", &args);
    exchange(&f, inspect(1, Some(0)));
    exchange(&f, inspect(2, Some(0)));
    let edited = exchange(&f, inspect(3, Some(9000)));
    assert!(edited["input"].to_string().contains("[Core: duplicate"));
    let mut end = text("Finish");
    end["usage"] = json!({"input_tokens":10000,"input_tokens_details":{"cached_tokens":9000},"output_tokens":25});
    let held = exchange(&f, end);
    assert!(
        held["input"]
            .as_array()
            .unwrap()
            .starts_with(edited["input"].as_array().unwrap())
    );
    success(child);
    assert_eq!(
        f.read("batch/.state/meta.json")["adaptive_lengths"],
        json!([4])
    );
    let child = submit(&f, "Recover evidence", &args);
    let projected = exchange(&f, text("⏮RECALL⏭"));
    assert!(projected["input"].to_string().contains("[Core: duplicate"));
    let restored = exchange(&f, text("Verified"));
    assert_eq!(
        restored["input"]
            .to_string()
            .matches("Keep this test observation")
            .count(),
        300
    );
    assert!(!restored["input"].to_string().contains("[Core:"));
    assert!(!success(child).contains("RECALL"));
    let meta = f.read("batch/.state/meta.json");
    assert_eq!(meta["adaptive_lengths"], json!([2, 4]));
    assert_eq!(meta["core_report"]["cache"]["decision"], "recall");
}

#[test]
fn adaptive_penalty_can_veto_a_positive_mean() {
    let f = checkpoint_task("adaptive");
    // Complete a three-call task without redundant evidence. At age two it
    // contributes a zero tail, paired with the seven-call prior tail.
    let child = submit(&f, "Gather evidence", &["--allow-bash"]);
    for n in 1..=2 {
        let mut read = inspect(n, Some(0));
        read["output"][0]["arguments"] = json!(
            json!({"command":format!("echo {n}"),"description":"Read the first test value"})
                .to_string()
        );
        exchange(&f, read);
    }
    exchange(&f, text("Done"));
    success(child);
    let child = submit(&f, "Compare two reads", &["--allow-bash"]);
    exchange(&f, inspect(3, Some(960)));
    exchange(&f, inspect(4, Some(960)));
    let sent = exchange(&f, text("Done"));
    success(child);
    let meta = f.read("batch/.state/meta.json");
    let c = &meta["core_report"]["cache"];
    assert_eq!(c["samples"], 2);
    let keep = c["keep_sum_picousd"].as_u64().unwrap();
    let reset = c["reset_sum_picousd"].as_u64().unwrap();
    let penalty = c["downside_sum_picousd"].as_u64().unwrap();
    assert!(
        reset < keep && reset + penalty >= keep,
        "expected a positive, risky mean: {keep} {reset} {penalty}"
    );
    assert_eq!(c["decision"], "preserve");
    assert!(!sent["input"].to_string().contains("[Core: duplicate"));
}

#[test]
fn adaptive_stops_when_pinned_input_cannot_fit() {
    let f = checkpoint_task("adaptive");
    let mut cfg = f.read("batch/config.json");
    cfg["compaction"] = json!({"enabled":true,"threshold_tokens":256,"keep_recent_tokens":64});
    fs::write(f.home.path().join("batch/config.json"), cfg.to_string()).unwrap();
    let child = submit(&f, &"pinned ".repeat(1000), &[]);
    assert!(
        f.server
            .recv_timeout(std::time::Duration::from_millis(350))
            .unwrap()
            .is_none()
    );
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("No safe projection fits"));
    let meta = f.read("batch/.state/meta.json");
    assert_eq!(meta["status"], "context_full");
    assert!(meta["core_anchor"].is_null());
}
