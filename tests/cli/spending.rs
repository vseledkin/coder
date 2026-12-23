//! Compare capped prompts through real ACP, task and print processes.

// Rust guideline compliant 2026-08-12

use super::{Fixture, acp::Peer, body, design::observe, reply, runtime::session, success, text};
use serde_json::{Value, json};
use std::{fs, path::Path};

#[derive(Clone, Copy, PartialEq, Debug)]
enum Client {
    Editor,
    Task,
    Print,
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Cap {
    Unlimited,
    Flag,
    Quoted,
    Override,
}

fn respond(f: &Fixture, charge: u64) {
    let mut answer = text("first answer");
    if charge > 0 {
        answer["usage"] =
            json!({"input_tokens":20,"output_tokens":3,"cost_usd":charge as f64 / 100.});
    }
    reply(f.request("/responses"), 200, answer);
}

fn next_request(f: &Fixture, editor: bool) -> u64 {
    let mut req = f.request("/responses");
    let data = body(&mut req)["input"].to_string();
    assert_eq!(data.matches("next prompt").count(), 1);
    assert_eq!(data.matches("input_image").count(), usize::from(editor));
    reply(req, 200, text("next answer"));
    1
}

fn record(dir: &Path, client: Client, cap: Cap, charge: u64, calls: u64, sent: bool) -> Vec<u64> {
    let transcript = fs::read_to_string(dir.join("transcript.json")).unwrap();
    let messages = fs::read_to_string(dir.join("messages.json")).unwrap_or_default();
    let log = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
    let parts = fs::read_dir(dir.join("images")).map_or(0, |files| files.count());
    let meta: Value =
        serde_json::from_slice(&fs::read(dir.join(".state/meta.json")).unwrap()).unwrap();
    let users = log
        .lines()
        .map(|s| serde_json::from_str::<Value>(s).unwrap())
        .filter(|e| {
            e["kind"] == "user"
                && e["text"]
                    .as_str()
                    .is_some_and(|s| s.contains("next prompt"))
        })
        .count();
    vec![
        client as u64,
        cap as u64,
        charge,
        calls,
        sent.into(),
        meta["model_calls"].as_u64().unwrap(),
        transcript.matches("next prompt").count() as u64,
        users as u64,
        messages.matches("next prompt").count() as u64,
        parts as u64,
    ]
}

fn run(client: Client, cap: Cap, charge: u64, graph: bool) -> Vec<u64> {
    let f = Fixture::new();
    let allow = cap == Cap::Unlimited || charge == 1;
    let setting = match cap {
        Cap::Quoted => json!("0.02"),
        Cap::Override => json!(0.005),
        _ => Value::Null,
    };
    if client != Client::Task {
        fs::write(
            f.home.path().join("config.json"),
            json!({"max_cost_usd":setting}).to_string(),
        )
        .unwrap();
    }
    let mut args = vec!["--timeout-s", "3"];
    if matches!(cap, Cap::Flag | Cap::Override) {
        args.extend(["--max-cost-usd", "0.02"]);
    }
    let mut calls = 0;
    let (dir, sent) = match client {
        Client::Editor => {
            let mut cmd = f.cmd(&args);
            cmd.args(["acp", "--api-base", &f.base, "--model", "unpriced-local"]);
            if graph {
                cmd.args([
                    "--program",
                    concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl"),
                ]);
            }
            let mut peer = Peer::start(cmd);
            peer.send(
                2,
                "session/new",
                json!({"cwd":f.home.path(),"mcpServers":[]}),
            );
            let sid = peer.until(2)["result"]["sessionId"].clone();
            let prompt = |s: &str| json!({"sessionId":sid,"prompt":[{"type":"text","text":s}]});
            peer.send(3, "session/prompt", prompt("initial"));
            respond(&f, charge);
            assert_eq!(peer.until(3)["result"]["stopReason"], "end_turn");
            let mut next = prompt("next prompt");
            next["prompt"]
                .as_array_mut()
                .unwrap()
                .push(json!({"type":"image","mimeType":"image/png","data":"iVBORw0KGgo="}));
            peer.send(4, "session/prompt", next);
            if allow {
                calls += next_request(&f, true);
            }
            let response = peer.until(4);
            if !allow {
                assert_eq!(response["error"]["code"], -32603, "{response}");
                let reason = response["error"]["message"].as_str().unwrap();
                assert!(
                    reason.contains(if charge == 0 {
                        "pricing"
                    } else {
                        "limit reached"
                    }),
                    "{response}"
                );
            }
            (session(&f), response["result"]["stopReason"] == "end_turn")
        }
        Client::Task => {
            let dir = f.home.path().join("task");
            fs::create_dir(&dir).unwrap();
            fs::write(
                dir.join("config.json"),
                json!({"api_base":f.base,"model":"unpriced-local","workdir":".","max_cost_usd":setting}).to_string(),
            )
            .unwrap();
            fs::write(dir.join("prompt.md"), "Answer briefly").unwrap();
            fs::write(dir.join("task.md"), "initial").unwrap();
            args.extend(["run-session", "task", "--json"]);
            let first = f.cmd(&args).spawn().unwrap();
            respond(&f, charge);
            assert!(success(first).contains("first answer"));
            let second = f
                .cmd(&args)
                .args(["--message", "next prompt"])
                .spawn()
                .unwrap();
            if allow {
                calls += next_request(&f, false);
            }
            let out = second.wait_with_output().unwrap();
            assert_eq!(out.status.success(), allow || charge > 0);
            let events = String::from_utf8(out.stdout).unwrap();
            let result: Value = serde_json::from_str(events.lines().last().unwrap()).unwrap();
            if !allow {
                assert_eq!(
                    result["status"],
                    if charge == 0 {
                        "error"
                    } else {
                        "stopped_max_cost"
                    },
                    "{events}"
                );
            }
            (dir, result["status"] == "replied")
        }
        Client::Print => {
            let first = f
                .cmd(&args)
                .args([
                    "-p",
                    "initial",
                    "--api-base",
                    &f.base,
                    "--model",
                    "unpriced-local",
                ])
                .spawn()
                .unwrap();
            respond(&f, charge);
            success(first);
            let second = f
                .cmd(&args)
                .args(["-c", "-p", "next prompt"])
                .spawn()
                .unwrap();
            if allow {
                calls += next_request(&f, false);
            }
            let out = second.wait_with_output().unwrap();
            if !allow {
                assert!(String::from_utf8_lossy(&out.stderr).contains("cost limit"));
            }
            (session(&f), out.status.success())
        }
    };
    assert!(f.server.try_recv().unwrap().is_none());
    if client == Client::Editor {
        let log = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
        let turns = log
            .lines()
            .map(|line| serde_json::from_str::<Value>(line).unwrap())
            .filter(|e| e["type"] == "sigil_graph")
            .count();
        assert_eq!(turns, if graph { 1 + usize::from(sent) } else { 0 });
    }
    let row = record(&dir, client, cap, charge, calls, sent);
    assert_eq!(sent, allow, "{row:?}");
    if !allow {
        assert_eq!(
            &row[6..],
            &[0, 0, 0, 0],
            "blocked {client:?} left input in the session: {row:?}"
        );
    }
    row
}

#[test]
fn session_cost_admission() {
    let mut rows = vec![];
    for client in [Client::Editor, Client::Task, Client::Print] {
        for (cap, charge) in [
            (Cap::Flag, 2),
            (Cap::Flag, 3),
            (Cap::Flag, 0),
            (Cap::Flag, 1),
            (Cap::Unlimited, 0),
            (Cap::Quoted, 2),
            (Cap::Override, 1),
        ] {
            let row = run(client, cap, charge, false);
            if client == Client::Editor {
                assert_eq!(run(client, cap, charge, true), row, "ACP graph spending");
            }
            rows.push(row);
        }
    }
    observe("spending.json", &rows);
}

#[test]
fn invalid_spending_data_fails_closed() {
    let mut rows = Vec::new();
    let f = Fixture::new();
    let config = f.home.path().join("config.json");
    for setting in [json!(true), json!("NaN"), json!("two"), json!(-1), json!(0)] {
        fs::write(&config, json!({"max_cost_usd":setting}).to_string()).unwrap();
        let out = f.task(&["--timeout-s", "2"]).wait_with_output().unwrap();
        assert!(!out.status.success());
        let reason = String::from_utf8_lossy(&out.stderr).contains("positive cost limit");
        let sent = f.server.try_recv().unwrap().is_some();
        assert!(reason && !sent);
        let denied = f
            .task(&[
                "--timeout-s",
                "2",
                "--session-program",
                concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl"),
            ])
            .wait_with_output()
            .unwrap();
        assert!(!denied.status.success());
        assert!(String::from_utf8_lossy(&denied.stderr).contains("positive cost limit"));
        assert!(f.server.try_recv().unwrap().is_none());
        rows.push(vec![
            rows.len() as u64,
            out.status.success().into(),
            sent.into(),
            reason.into(),
        ]);
    }

    let f = Fixture::new();
    let first = f.task(&["--max-cost-usd", "0.02", "--model", "unpriced-local"]);
    respond(&f, 2);
    success(first);
    let dir = session(&f);
    let file = dir.join(".state/meta.json");
    let original: Value = serde_json::from_slice(&fs::read(&file).unwrap()).unwrap();
    let before = fs::read(dir.join("transcript.json")).unwrap();
    let mut low = original.clone();
    low["cost_usd"] = json!(0.01);
    let mut negative = original.clone();
    negative["cost_usd"] = json!(-0.01);
    let mut discount = low.clone();
    discount["cost_limit_extra_usd"] = json!(-0.03);
    low["cost_known"] = json!("false");
    let mut no_turn = original;
    no_turn["turn"] = Value::Null;
    for meta in [negative, discount, low, no_turn, json!({})] {
        fs::write(&file, meta.to_string()).unwrap();
        let out = f
            .cmd(&[
                "-c",
                "--max-cost-usd",
                "0.02",
                "--timeout-s",
                "2",
                "-p",
                "blocked",
            ])
            .output()
            .unwrap();
        let sent = f.server.try_recv().unwrap().is_some();
        let reason = String::from_utf8_lossy(&out.stderr);
        let changed = fs::read(dir.join("transcript.json")).unwrap() != before;
        assert!(!sent && !out.status.success() && !changed, "{meta}");
        assert!(reason.contains("cost limit"));
        rows.push(vec![
            rows.len() as u64,
            out.status.success().into(),
            sent.into(),
            reason.contains("pricing").into(),
            changed.into(),
        ]);
    }
    observe("spendingData.json", &rows);
}

#[test]
fn cache_prices_and_counts_control_admission_after_resume() {
    let flat = json!({"input":0.01,"cached_input":0.001,"cache_write":0.001,"output":0.01});
    let counts = |read: u64, written: u64, extended: u64| {
        json!({"input_tokens":10,"output_tokens":1,"input_tokens_details":{
            "cached_tokens":read,"cache_write_tokens":written,
            "cache_write_tokens_details":{"ttl_12h_tokens":extended}}})
    };
    let chat = json!({"prompt_tokens":10,"completion_tokens":1,"prompt_cache_hit_tokens":5,
        "prompt_tokens_details":{"cached_tokens":0}});
    let claude = json!({"input_tokens":3,"cache_read_input_tokens":5,
        "cache_creation_input_tokens":2,"output_tokens":1});
    let mut quoted = counts(9, 2, 0);
    quoted["cost_usd"] = json!(0.03);
    let mut higher = counts(8, 2, 1);
    higher["cost_usd"] = json!(0.05);
    let mut rows = Vec::new();
    let cases = [
        (json!({}), counts(5, 0, 0)),
        (json!({"cached_input":-0.009}), counts(5, 0, 0)),
        (json!({"cache_write":-0.02}), counts(0, 3, 0)),
        (json!({}), counts(9, 2, 0)),
        (json!({}), counts(11, 0, 0)),
        (json!({}), counts(5, 2, 3)),
        (json!({}), counts(8, 2, 1)),
        (json!({}), quoted),
        (json!({}), higher),
        (json!({"input":-0.0001}), counts(0, 0, 0)),
        (json!({"output":-0.05}), counts(0, 0, 0)),
        (json!({"cached_input":"oops"}), counts(5, 0, 0)),
        (
            json!({"long_above":9,"long":[10000,-9000,1000,10000]}),
            counts(5, 0, 0),
        ),
        (json!({"cache_write_12h":-0.01}), counts(5, 2, 1)),
        (json!({"input":0,"output":0}), counts(0, 0, 0)),
        (json!({}), chat),
        (json!({}), claude),
        (
            json!({}),
            json!({"input_tokens":10,"output_tokens":1,"cache_creation_input_tokens":-1}),
        ),
        (
            json!({}),
            json!({"input_tokens":10,"output_tokens":1,"input_tokens_details":{"cached_tokens":"5"}}),
        ),
        (
            json!({}),
            json!({"input_tokens":u64::MAX,"cache_read_input_tokens":1,"output_tokens":1}),
        ),
    ];
    for (index, (patch, usage)) in cases.into_iter().enumerate() {
        let f = Fixture::new();
        let mut prices = flat.clone();
        prices
            .as_object_mut()
            .unwrap()
            .extend(patch.as_object().unwrap().clone());
        fs::write(
            f.home.path().join("config.json"),
            json!({"pricing_per_token":prices}).to_string(),
        )
        .unwrap();
        let (provider, path, mut response) = if usage.get("prompt_tokens").is_some() {
            (
                "openai-chat",
                "/chat/completions",
                json!({"choices":[{"finish_reason":"stop","message":{"role":"assistant","content":"ok"}}]}),
            )
        } else if usage.get("cache_creation_input_tokens").is_some()
            || usage.get("cache_read_input_tokens").is_some()
        {
            (
                "anthropic",
                "/v1/messages",
                json!({"stop_reason":"end_turn","content":[{"type":"text","text":"ok"}]}),
            )
        } else {
            ("openai-responses", "/responses", text("ok"))
        };
        response["usage"] = usage;
        let first = f.task(&[
            "--provider",
            provider,
            "--model",
            "metered",
            "--max-cost-usd",
            "0.04",
        ]);
        reply(f.request(path), 200, response.clone());
        success(first);
        let dir = session(&f);
        let meta: Value =
            serde_json::from_slice(&fs::read(dir.join(".state/meta.json")).unwrap()).unwrap();
        let transcript = dir.join("transcript.json");
        let before = fs::read(&transcript).unwrap();
        let mut child = f
            .cmd(&["-c", "--max-cost-usd", "0.04", "-p", "next prompt"])
            .spawn()
            .unwrap();
        let mut sent = 0;
        let start = std::time::Instant::now();
        while child.try_wait().unwrap().is_none() {
            assert!(start.elapsed().as_secs() < 10, "case {index}");
            if let Some(req) = f
                .server
                .recv_timeout(std::time::Duration::from_millis(15))
                .unwrap()
            {
                assert_eq!(req.url(), path);
                sent += 1;
                reply(req, 200, response.clone());
            }
        }
        let out = child.wait_with_output().unwrap();
        let reason = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success() || reason.contains("cost limit"),
            "{reason}"
        );
        assert_eq!(out.status.success(), sent == 1, "{index} {reason}");
        assert!(f.server.try_recv().unwrap().is_none());
        let micros = |field: &str| (meta[field].as_f64().unwrap() * 1e6).round() as u64;
        rows.push(vec![
            index as u64,
            meta["usage_complete"].as_bool().unwrap().into(),
            meta["cost_known"].as_bool().unwrap().into(),
            micros("cost_usd"),
            micros("cost_limit_extra_usd"),
            reason.contains("pricing").into(),
            out.status.success().into(),
            sent,
            (fs::read(&transcript).unwrap() != before).into(),
        ]);
    }
    observe("cachePrices.json", &rows);
}
