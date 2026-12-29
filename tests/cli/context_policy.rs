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
fn hybrid_recall_overflow_declines_without_buying_a_summary() {
    use std::time::{Duration, Instant};

    const OPEN: &str = "Record the exact sample designation.";
    const FACT: &str = "iris-482";
    const RECALL: &str = "⏮RECALL⏭";
    const BASE: &str = "You are Coder. No tools are available. Answer the user's request directly.";
    const REPLAY: &str = "This request uses the current unprojected session history. Prior edits and summaries still apply. Continue without another recall.";
    const RESTORED: &str = "Original evidence restored";
    const META: &str = "batch/.state/meta.json";
    const TRANSCRIPT: &str = "batch/transcript.json";

    let f = Fixture::new();
    task(&f, "hybrid");
    let mut cfg = f.read("batch/config.json");
    cfg["model"] = json!("unpriced-local");
    cfg["context_window"] = json!(20000);
    cfg["compaction"] = json!({"enabled":true, "threshold_tokens":16000,
        "reserve_tokens":0, "keep_recent_tokens":64});
    fs::write(f.home.path().join("batch/config.json"), cfg.to_string()).unwrap();

    // The marker alone is below keep_recent_tokens; the follow-up exceeds it.
    // A forced cut would summarize precisely the old user/assistant pair.
    let original = format!("{FACT} {} ⏮sample recorded⏭", "x".repeat(2048));
    let follow = format!(
        "Verify the exact designation against this list: {}",
        "y".repeat(512)
    );
    let paid = |s: &str, input: u64, reads: u64, output: u64, cost: f64| {
        let mut v = text(s);
        v["usage"] = json!({"input_tokens":input,"input_tokens_details":{
            "cached_tokens":reads,"cache_write_tokens":1},"output_tokens":output,"cost_usd":cost});
        v
    };
    let summary = |p: &Value| {
        p["input"][0]["content"][0]["text"]
            .as_str()
            .is_some_and(|s| s.starts_with("<conversation>"))
    };
    let restored = |p: &Value| p["instructions"].as_str().unwrap().contains(RESTORED);
    let run = |prompt: &str, first: Value| {
        let mut child = submit(&f, prompt, &[]);
        let start = Instant::now();
        let mut posts = Vec::new();
        let mut checkpoint = None;
        while child.try_wait().unwrap().is_none() {
            if start.elapsed() >= Duration::from_secs(10) {
                let _ = child.kill();
                let _ = child.wait();
                panic!("Hybrid recall fixture stalled");
            }
            let Some(mut req) = f.server.recv_timeout(Duration::from_millis(15)).unwrap() else {
                continue;
            };
            assert!(req.method() == &tiny_http::Method::Post && req.url() == "/responses");
            let p = body(&mut req);
            // Keep serving through exit, including the forbidden path. A valid
            // paid summary deliberately omits FACT; do not mask a stale retry
            // by disconnecting the peer or making the summary fail.
            if summary(&p) {
                reply(req, 200, paid("sample reviewed", 660, 12, 3, 0.04));
            } else if posts.is_empty() {
                reply(req, 200, first.clone());
            } else if posts.len() == 1 {
                checkpoint = Some((f.read(TRANSCRIPT), f.read(META)["last_billing_id"].clone()));
                reply(req, 413, json!({}));
            } else {
                reply(req, 200, paid("unsupported answer", 220, 0, 2, 0.08));
            }
            posts.push(p);
        }
        let out = child.wait_with_output().unwrap();
        assert!(out.status.success() && f.server.try_recv().unwrap().is_none());
        (posts, checkpoint, out)
    };
    let user = |s: &str| json!({"type":"message","role":"user","content":[{"type":"input_text","text":s}]});
    let assistant = |s: &str| text(s)["output"][0].clone();
    let (seed, _, out) = run(OPEN, paid(&original, 48, 0, 520, 0.01));
    assert!(seed.len() == 1 && seed[0]["input"] == json!([user(OPEN)]));
    assert!(String::from_utf8_lossy(&out.stdout).contains(FACT));
    let seeded = f.read(META);
    let seed_id = seeded["last_billing_id"].clone();

    let (posts, checkpoint, out) = run(&follow, paid(RECALL, 320, 16, 4, 0.02));
    let (saved, marker_id) = checkpoint.expect("missing recall request");
    assert!(posts[0]["input"] == json!([user(OPEN), assistant("sample recorded"), user(&follow)]));
    assert!(posts[0]["instructions"].as_str().unwrap().contains(RECALL));
    let invitations =
        |p: &Value| p["instructions"].as_str().unwrap().matches(RECALL).count() as u64;
    for p in [&seed[0], &posts[0]] {
        assert_eq!(invitations(p), 1);
        assert!(
            p["instructions"]
                .as_str()
                .unwrap()
                .contains("reply only ⏮RECALL⏭ without tools.")
        );
        assert!(!restored(p));
    }
    let note = seeded["context_memory"]["spans"][0]["body"]
        .as_str()
        .unwrap();
    assert!(posts[0]["input"][1] == assistant(note));
    let raw = json!([
        user(OPEN),
        assistant(&original),
        user(&follow),
        assistant(RECALL)
    ]);
    assert!(posts[1]["input"] == raw);
    // Include every unexpected POST in the failure without dumping the bodies.
    let wire: Vec<_> = posts
        .iter()
        .map(|p| {
            (
                summary(p),
                restored(p),
                p["input"].to_string().contains(FACT),
            )
        })
        .collect();
    assert_eq!(
        wire,
        [(false, false, false), (false, false, true)],
        "follow-up POSTs: (summary, claims restoration, contains original fact)"
    );
    // The marker belongs in the replayed assistant item, never in a second invitation.
    let replay = posts[1]["instructions"].as_str().unwrap();
    let exact = replay == format!("{BASE}\n{REPLAY}");
    assert!(exact && !restored(&posts[1]));
    assert_eq!(invitations(&posts[1]), 0);
    let final_history = f.read(TRANSCRIPT);
    assert!(final_history == saved);
    let mut items = saved["items"].clone();
    // The native transcript retains local message IDs, unlike store=false POSTs.
    for item in items.as_array_mut().unwrap() {
        item.as_object_mut().unwrap().remove("id");
    }
    assert!(items == raw);

    let m = f.read(META);
    assert_eq!(m["status"], "context_full");
    let reason = m["finish_summary"].as_str().unwrap();
    let lower = reason.to_ascii_lowercase();
    let specific = lower.contains("recall") || lower.contains("evidence");
    let fit = ["fit", "context", "limit", "overflow"]
        .into_iter()
        .any(|word| lower.contains(word));
    assert!(specific);
    assert!(fit);
    assert!(!lower.contains("evidence restored") && !reason.contains(RECALL));
    assert!(String::from_utf8_lossy(&out.stderr).contains(reason));
    assert!(out.stdout.is_empty());

    let journal = fs::read_to_string(f.home.path().join("batch/log/journal.jsonl")).unwrap();
    let events: Vec<Value> = journal
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    let kind = |name: &str| {
        events
            .iter()
            .filter(|e| e["type"] == name)
            .collect::<Vec<_>>()
    };
    assert_eq!(kind("context_recall").len(), 1);
    assert_eq!(kind("model_call").len(), 3);
    assert_eq!(kind("assistant").len(), 1);
    assert!(kind("compaction_start").is_empty() && kind("compaction").is_empty());
    let results = kind("result");
    assert_eq!(results.len(), 2);
    assert_eq!(results[1]["status"], "context_full");
    assert_eq!(results[1]["summary"], reason);
    let charges = kind("usage");
    assert_eq!(charges.len(), 2);
    assert!(seed_id.is_string() && marker_id.is_string() && seed_id != marker_id);
    assert!(charges[0]["billing_id"] == seed_id && charges[1]["billing_id"] == marker_id);
    assert!(
        charges
            .iter()
            .all(|e| e["purpose"] != "compaction" && e["cache_measured"] == true)
    );
    assert_eq!(charges[1]["provider_cost_usd"], 0.02);
    assert!(m["last_billing_id"] == marker_id && m["summary_submission"].is_null());
    assert_eq!(m["economics"]["summary_calls"], 0);
    assert!(m["cost_known"] == true && m["usage_complete"] == true);
    assert_eq!(m["model_calls"], 2);
    assert_eq!(m["turn"], 2);
    assert_eq!(m["input_tokens"], 368);
    assert_eq!(m["cached_tokens"], 16);
    assert_eq!(m["cache_write_tokens"], 2);
    assert_eq!(m["output_tokens"], 524);
    assert!((m["cost_usd"].as_f64().unwrap() - 0.03).abs() < 1e-9);

    let projections = kind("context_projection");
    assert_eq!(projections.len(), 1);
    let accepted = projections.iter().filter(|e| e["accepted"] == true).count();
    assert_eq!(accepted, 1);
    assert!(projections[0]["policy"] == "hybrid" && projections[0]["asked"] == true);
    assert!(kind("compaction_failed").is_empty());
    let micros = |v: &Value| {
        let n = v.as_f64().unwrap() * 1e6;
        assert!(n >= 0.0 && (n - n.round()).abs() < 1e-6);
        n.round() as u64
    };
    let counters = |v: &Value| {
        [
            "input_tokens",
            "cached_tokens",
            "cache_write_tokens",
            "output_tokens",
        ]
        .map(|key| v[key].as_u64().unwrap())
    };
    let mut totals = [0u64; 4];
    let mut expense = 0;
    for (i, e) in charges.iter().enumerate() {
        assert!(e["request"] == i + 1 && e["turn"] == i + 1);
        assert!(e["usage_complete"] == true && e["cost_known"] == true);
        for (total, value) in totals.iter_mut().zip(counters(e)) {
            *total += value;
        }
        assert_eq!(micros(&e["cost_usd"]), micros(&e["provider_cost_usd"]));
        expense += micros(&e["cost_usd"]);
    }
    for ledger in [&m, &results[1]["usage"]] {
        assert_eq!(counters(ledger), totals);
        assert_eq!(micros(&ledger["cost_usd"]), expense);
    }

    // Record only after both processes exited and all checks passed. Use the
    // held transcript, not the scripted responses, as the source of identity.
    let count = |name: &str| kind(name).len() as u64;
    let packets = seed.iter().chain(&posts);
    let mut row = vec![
        packets.clone().count() as u64,
        packets.clone().filter(|p| summary(p)).count() as u64,
        count("model_call"),
        charges.len() as u64,
        m["turn"].as_u64().unwrap(),
        m["model_calls"].as_u64().unwrap(),
        m["economics"]["summary_calls"].as_u64().unwrap(),
        charges[0]["request"].as_u64().unwrap(),
        charges[1]["request"].as_u64().unwrap(),
    ];
    row.extend(totals);
    row.extend(charges.iter().map(|e| micros(&e["provider_cost_usd"])));
    row.push(micros(&m["cost_usd"]));
    let source = items.as_array().unwrap();
    for packet in packets.clone() {
        let input = packet["input"].as_array().unwrap();
        row.push(input.len() as u64);
        // One-based source position, or zero for a non-source item (the note).
        row.extend(input.iter().map(|v| {
            source
                .iter()
                .position(|item| item == v)
                .map_or(0, |i| i as u64 + 1)
        }));
        row.push(invitations(packet));
    }
    row.extend([
        u64::from(exact),
        packets.filter(|p| restored(p)).count() as u64,
        projections.len() as u64,
        accepted as u64,
        count("context_recall"),
        count("assistant"),
        count("compaction_start"),
        count("compaction"),
        count("compaction_failed"),
        u64::from(m["summary_submission"].is_object()),
        final_history["items"].as_array().unwrap().len() as u64,
        u64::from(final_history == saved),
        u64::from(m["status"] == "context_full"),
        u64::from(specific),
        u64::from(fit),
    ]);
    assert_eq!(row.len(), 45);
    super::design::observe("hybridOverflow.json", &[row]);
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
fn oversized_pending_hybrid_recall_stops_before_post() {
    use std::{collections::HashSet, process::Output, time::Duration};
    use wait_timeout::ChildExt;

    const META: &str = "batch/.state/meta.json";
    const MARKER: &str = "⏮RECALL⏭";
    const LIMIT: usize = 640;
    const RESERVE: usize = 128;
    const SMALL: usize = LIMIT + RESERVE;

    fn answer(s: &str, input: u64, reads: u64, writes: u64, output: u64, usd: f64) -> Value {
        let mut value = text(s);
        value["usage"] = json!({"input_tokens":input,"output_tokens":output,"cost_usd":usd,
            "input_tokens_details":{"cached_tokens":reads,"cache_write_tokens":writes}});
        value
    }

    // No provider rejection or quiet-time assumption. Answer even an erroneous
    // extra POST, then check the complete wire sequence after the child exits.
    fn serve(f: &Fixture, prompt: &str, answers: &[Value]) -> (Vec<Value>, Output) {
        let mut child = submit(f, prompt, &[]);
        let mut posts = Vec::new();
        std::thread::scope(|scope| {
            let waiter = scope.spawn(|| {
                let exit = child.wait_timeout(Duration::from_secs(12));
                f.server.unblock();
                if !matches!(exit, Ok(Some(_))) {
                    let _ = child.kill();
                    let _ = child.wait();
                    panic!("Hybrid task stalled");
                }
            });
            for mut req in f.server.incoming_requests() {
                assert!(req.method() == &tiny_http::Method::Post && req.url() == "/responses");
                let data = body(&mut req);
                let response = answers
                    .get(posts.len())
                    .cloned()
                    .unwrap_or_else(|| text("unexpected"));
                posts.push(data);
                reply(req, 200, response);
            }
            waiter.join().unwrap();
        });
        let out = child.wait_with_output().unwrap();
        assert!(out.status.success() && f.server.try_recv().unwrap().is_none());
        assert_eq!(posts.len(), answers.len());
        assert!(
            posts
                .iter()
                .all(|p| p["tools"] == json!([]) && p["parallel_tool_calls"] == false)
        );
        (posts, out)
    }

    let user = |s: &str| json!({"type":"message","role":"user","content":[{"type":"input_text","text":s}]});
    let assistant = |s: &str| text(s)["output"][0].clone();
    let evidence = format!("raw evidence {} ⏮state⏭", "x".repeat(3200));
    // Normal answer at the small limit, eligible recall with room, local veto.
    for (recall, window, total) in [
        (false, SMALL, 0.04),
        (true, 4096, 0.06),
        (true, SMALL, 0.03),
    ] {
        let f = Fixture::new();
        task(&f, "hybrid");
        let dir = f.home.path().join("batch");
        let mut cfg = f.read("batch/config.json");
        cfg["model"] = json!("unpriced-local");
        cfg["auth"] = json!("none");
        cfg["parallel_tool_calls"] = json!(false);
        cfg["mid_turn_steering"] = json!(false);
        cfg["context_window"] = json!(4096);
        cfg["compaction"] = json!({"reserve_tokens":RESERVE,"keep_recent_tokens":1});
        fs::write(dir.join("config.json"), cfg.to_string()).unwrap();
        let mut replies = vec![answer(&evidence, 124, 4, 1, 806, 0.01)];
        let (seed, _) = serve(&f, "remember", &replies);
        assert!(seed[0]["input"] == json!([user("remember")]));
        assert_eq!(f.read(META)["context_memory"]["spans"][0]["body"], "state");

        cfg["context_window"] = json!(window);
        fs::write(dir.join("config.json"), cfg.to_string()).unwrap();
        let blocked = recall && window == SMALL;
        if recall {
            replies.push(answer(MARKER, 173, 31, 2, 5, 0.02));
        }
        if !blocked {
            let input = if recall { 1051 } else { 173 };
            replies.push(answer("verified", input, 0, 3, 2, 0.03));
        }
        let (posts, out) = serve(&f, "verify", &replies[1..]);
        let projected = &posts[0];
        assert!(
            projected["input"] == json!([user("remember"), assistant("state"), user("verify")])
        );
        // Even with the marker appended, ordinary projection fits. JSON
        // bytes bound the counted characters for these tool-free text rows.
        let instructions = projected["instructions"].as_str().unwrap();
        assert!(instructions.contains(MARKER));
        let mut with_marker = projected["input"].clone();
        with_marker.as_array_mut().unwrap().push(assistant(MARKER));
        let bound = with_marker.to_string().len().div_ceil(4) + instructions.len().div_ceil(4);
        assert!(bound < LIMIT && evidence.chars().count() > 4 * LIMIT);
        let mut raw = vec![user("remember"), assistant(&evidence), user("verify")];
        if recall {
            raw.push(assistant(MARKER));
            if !blocked {
                assert!(posts[1]["input"] == Value::Array(raw.clone()));
            }
        }
        if !blocked {
            raw.push(assistant("verified"));
        }
        let mut saved = f.read("batch/transcript.json")["items"].take();
        for item in saved.as_array_mut().unwrap() {
            item.as_object_mut().unwrap().remove("id");
        }
        assert!(saved == Value::Array(raw));

        let log: Vec<Value> = fs::read_to_string(dir.join("log/journal.jsonl"))
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        assert!(
            !log.iter()
                .any(|e| e["type"].as_str().unwrap().starts_with("compaction"))
        );
        assert_eq!(
            log.iter().filter(|e| e["type"] == "context_recall").count(),
            usize::from(recall)
        );
        assert!(
            !log.iter()
                .any(|e| e["type"] == "assistant" && e["text"] == MARKER)
        );
        let bills: Vec<_> = log.iter().filter(|e| e["type"] == "usage").collect();
        assert_eq!(bills.len(), replies.len());
        let mut ids = HashSet::new();
        for (i, (bill, response)) in bills.iter().zip(&replies).enumerate() {
            let id = bill["billing_id"].as_str().unwrap();
            assert!(!id.is_empty() && ids.insert(id) && bill["purpose"].is_null());
            assert!(
                bill["request"] == i + 1 && bill["turn"] == i + 1 && bill["cache_measured"] == true
            );
            let u = &response["usage"];
            for k in ["input_tokens", "output_tokens", "cost_usd"] {
                assert_eq!(bill[k], u[k]);
            }
            for k in ["cached_tokens", "cache_write_tokens"] {
                assert_eq!(bill[k], u["input_tokens_details"][k]);
            }
        }
        let meta = f.read(META);
        let result = log.last().unwrap();
        assert!(result["type"] == "result" && meta["context_window"] == window);
        assert!(meta["last_billing_id"] == bills.last().unwrap()["billing_id"]);
        assert!(meta["billing_receipt"].is_null() && meta["summary_submission"].is_null());
        for m in [&meta, &result["usage"]] {
            assert!(m["turn"] == replies.len() && m["model_calls"] == replies.len());
            assert!(m["economics"]["attempts"] == 0 && m["economics"]["summary_calls"] == 0);
            assert_eq!(m["cost_usd"], total);
            if blocked {
                assert!(
                    m["last_context_tokens"] == 173
                        && m["input_tokens"] == 297
                        && m["output_tokens"] == 811
                );
                assert!(m["cached_tokens"] == 35 && m["cache_write_tokens"] == 3);
            }
        }
        if blocked {
            assert!(meta["status"] == "context_full" && result["status"] == "context_full");
            let reason = result["summary"].as_str().unwrap();
            assert!(
                meta["finish_summary"] == reason
                    && String::from_utf8_lossy(&out.stderr).contains(reason)
            );
            let lower = reason.to_ascii_lowercase();
            assert!(lower.contains("recall") && lower.contains("limit"));
            assert!(
                lower
                    .split(|ch: char| !ch.is_ascii_digit())
                    .any(|s| s.parse::<usize>() == Ok(LIMIT))
            );
        } else {
            assert!(
                result["status"] == "replied"
                    && result["summary"] == "verified"
                    && meta["status"] == "idle"
            );
            assert_eq!(String::from_utf8(out.stdout).unwrap().trim(), "verified");
        }
    }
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
