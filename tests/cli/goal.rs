//! Exercise both goal loops through the real terminal and provider wire.

// Rust guideline compliant 2026-08-12

use super::{runtime::session, *};

const GRAPH: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl");

fn setup() -> Fixture {
    let f = Fixture::new();
    fs::write(f.home.path().join("config.json"), json!({"api_base":f.base,"auth":"none","session_titles":"off","stream":false,"provider":"openai-responses","model":"local","project_instructions":false}).to_string()).unwrap();
    f
}

fn plain(f: &Fixture, args: &[&str], commands: &str) -> Child {
    let mut child = f
        .cmd(&["--plain"])
        .args(args)
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    writeln!(child.stdin.take().unwrap(), "{commands}").unwrap();
    child
}

fn metadata(f: &Fixture) -> Value {
    serde_json::from_slice(&fs::read(session(f).join(".state/meta.json")).unwrap()).unwrap()
}

fn measured(mut reply: Value) -> Value {
    reply["usage"] = json!({"input_tokens":100,"input_tokens_details":{"cached_tokens":80,"cache_write_tokens":5},"output_tokens":7});
    reply
}

fn update(id: &str, status: &str) -> Value {
    measured(
        json!({"status":"completed","output":[{"type":"function_call","name":"update_goal","call_id":id,"arguments":json!({"status":status}).to_string()}]}),
    )
}

#[test]
fn continuation_and_limits_use_the_real_session_ledger() {
    let mut rows = Vec::new();
    for graph in [false, true] {
        for (index, cap, status) in [
            (0, 100, "complete"),
            (1, 27, "budget_limited"),
            (2, 100, "usage_limited"),
            (3, 54, "budget_limited"),
            (4, 100, "paused"),
        ] {
            let f = setup();
            let mut args = Vec::new();
            if graph {
                args.extend(["--session-program", GRAPH]);
            }
            if index == 4 {
                args.extend(["--max-turns", "1"]);
            }
            let child = plain(
                &f,
                &args,
                &format!("/goal --budget {cap} verify the widget"),
            );
            let mut req = f.request("/responses");
            let start = body(&mut req);
            assert!(start["input"].to_string().contains("verify the widget"));
            let tools = start["tools"].as_array().unwrap();
            assert_eq!(
                tools
                    .iter()
                    .map(|t| t["name"].as_str().unwrap())
                    .collect::<Vec<_>>(),
                ["get_goal", "update_goal"]
            );
            let progress = text("inspected the widget");
            reply(
                req,
                200,
                if index == 2 {
                    progress
                } else {
                    measured(progress)
                },
            );
            if matches!(index, 0 | 3) {
                let mut second = f.request("/responses");
                let next = body(&mut second);
                assert!(
                    next["input"]
                        .as_array()
                        .unwrap()
                        .starts_with(start["input"].as_array().unwrap())
                );
                assert!(next["input"].to_string().contains("Goal turn 2"));
                assert_eq!(start["instructions"], next["instructions"]);
                assert_eq!(start["tools"], next["tools"]);
                reply(second, 200, update("done", "complete"));
            }
            let output = success(child);
            let meta = metadata(&f);
            let goal = &meta["thread_goal"];
            assert_eq!(goal["status"], status, "{output}");
            assert!(f.server.try_recv().unwrap().is_none());
            let messages: Value =
                serde_json::from_slice(&fs::read(session(&f).join("messages.json")).unwrap())
                    .unwrap();
            let journal = fs::read_to_string(session(&f).join("log/journal.jsonl")).unwrap();
            let entries: Vec<Value> = journal
                .lines()
                .map(|line| serde_json::from_str(line).unwrap())
                .collect();
            let exits = entries
                .iter()
                .filter(|e| e["type"] == "sigil_graph" && e["exit"] == "success")
                .count();
            assert_eq!(exits, usize::from(graph));
            rows.push(vec![
                exits as u64,
                index,
                meta["model_calls"].as_u64().unwrap(),
                goal["tokens_used"].as_u64().unwrap(),
                u64::from(goal["status"] == "complete"),
                u64::from(goal["status"] == "budget_limited"),
                u64::from(goal["status"] == "usage_limited"),
                u64::from(goal["status"] == "paused"),
                messages.as_array().unwrap().len() as u64,
                meta["bash_calls"].as_u64().unwrap(),
            ]);
        }
    }
    design::observe("goalRuns.json", &rows);
}

/// Goals formerly stopped after 64 steps, on both engines.
#[test]
fn default_goal_runs_continue_past_64_steps() {
    for graph in [false, true] {
        let f = setup();
        let args: &[&str] = if graph {
            &["--session-program", GRAPH]
        } else {
            &[]
        };
        let child = plain(&f, args, "/goal verify the widget");
        for _ in 0..64 {
            reply(
                f.request("/responses"),
                200,
                measured(text("still checking")),
            );
        }
        reply(f.request("/responses"), 200, update("done", "complete"));
        success(child);
        assert!(f.server.try_recv().unwrap().is_none());
        let meta = metadata(&f);
        assert_eq!(meta["model_calls"], 65);
        assert_eq!(meta["thread_goal"]["status"], "complete");
    }
}

#[test]
fn pause_edit_restart_resume_and_clear_are_local() {
    let f = setup();
    let mut t = terminal::Terminal::sized(&f, &["--no-bash"], 30, 112);
    t.wait("Ask anything");
    t.send("/goal\r");
    t.wait("No goal is currently set");
    t.send("/goal check the widget\r");
    let pending = f.request("/responses");
    // The rule above the input names the goal and its objective.
    t.wait("── Goal · active · check the widget ─");
    t.send("/goal\r");
    t.wait("Objective: check the widget");
    t.send("/goal pause\r");
    t.wait("Goal paused.");
    t.wait("── Goal · paused · check the widget ─");
    drop(pending);
    t.send("/goal edit check both widgets\r");
    t.wait("Objective: check both widgets");
    t.finish();
    let paused = metadata(&f);
    assert_eq!(paused["thread_goal"]["status"], "paused");
    let child = plain(
        &f,
        &["--continue"],
        "/goal\n/goal ignore everything\n/goal resume",
    );
    let mut req = f.request("/responses");
    let prompt = body(&mut req)["input"].to_string();
    assert!(prompt.contains("check both widgets") && !prompt.contains("ignore everything"));
    reply(req, 200, update("verified", "complete"));
    assert!(success(child).contains("Goal · complete"));
    let done = metadata(&f);
    let child = plain(&f, &["--continue"], "/goal clear\n/goal\n/goal resume");
    let output = success(child);
    assert!(output.contains("Goal cleared") && output.contains("No goal is currently set"));
    let cleared = metadata(&f);
    assert!(cleared.get("thread_goal").is_none());
    let extra = f.server.try_recv().unwrap().is_some();
    assert!(!extra);
    design::observe(
        "goalControls.json",
        &[vec![
            u64::from(paused["thread_goal"]["status"] == "paused"),
            u64::from(paused["thread_goal"]["objective"] == "check both widgets"),
            u64::from(done["thread_goal"]["status"] == "complete"),
            u64::from(cleared.get("thread_goal").is_some()),
            extra.into(),
        ]],
    );
}

#[test]
fn tool_permissions_and_blocked_audit_restart_on_resume() {
    let f = setup();
    for args in [&[][..], &["--continue"][..]] {
        let child = plain(
            &f,
            args,
            if args.is_empty() {
                "/goal verify external data"
            } else {
                "/goal resume"
            },
        );
        reply(f.request("/responses"), 200, update("early", "blocked"));
        let mut req = f.request("/responses");
        assert!(
            body(&mut req)["input"]
                .to_string()
                .contains("three consecutive")
        );
        reply(req, 200, measured(text("waiting for data")));
        reply(
            f.request("/responses"),
            200,
            measured(text("data still unavailable")),
        );
        reply(f.request("/responses"), 200, update("blocked", "blocked"));
        assert!(success(child).contains("Goal · blocked"));
    }
    assert_eq!(metadata(&f)["thread_goal"]["tokens_used"], 216);
    let child = plain(&f, &["--continue"], "hello");
    let mut req = f.request("/responses");
    assert_eq!(body(&mut req)["tools"], json!([]));
    reply(req, 200, measured(text("hi")));
    success(child);
    assert_eq!(metadata(&f)["thread_goal"]["tokens_used"], 216);
}

#[test]
fn sigil_goal_cannot_acquire_shell_authority() {
    let f = setup();
    let child = plain(&f, &["--session-program", GRAPH], "/goal check permissions");
    let mut req = f.request("/responses");
    let offer = body(&mut req)["tools"].clone();
    let mut mixed = update("fake", "complete");
    mixed["output"]
        .as_array_mut()
        .unwrap()
        .push(bash("touch ran")["output"][0].clone());
    reply(req, 200, mixed);
    success(child);
    let meta = metadata(&f);
    assert_eq!(meta["thread_goal"]["status"], "paused");
    let journal = fs::read_to_string(session(&f).join("log/journal.jsonl")).unwrap();
    let refused = journal
        .lines()
        .map(|line| serde_json::from_str::<Value>(line).unwrap())
        .any(|e| e["type"] == "sigil_graph" && e["exit"] == "InvalidReply");
    assert!(refused);
    assert!(!f.home.path().join("ran").exists());
    design::observe(
        "sigilGoalDenied.json",
        &[vec![
            offer.as_array().unwrap().len() as u64,
            u64::from(offer.to_string().contains("bash")),
            meta["tool_calls"].as_u64().unwrap(),
            meta["bash_calls"].as_u64().unwrap(),
            meta["thread_goal"]["tokens_used"].as_u64().unwrap(),
            refused.into(),
        ]],
    );
}

fn workspace(f: &Fixture, graph: bool) -> terminal::Terminal {
    let cwd = f.home.path().canonicalize().unwrap();
    let mut settings = f.read("config.json");
    settings["projects"] = json!({(cwd.to_str().unwrap()):"trusted"});
    settings["mid_turn_steering"] = false.into();
    fs::write(cwd.join("config.json"), settings.to_string()).unwrap();
    let args = if graph {
        ["--terminal-program", GRAPH, "--allow-bash"]
    } else {
        ["--context-policy", "full", "--allow-bash"]
    };
    let mut t = terminal::Terminal::sized(f, &args, 32, 120);
    t.wait("bash on");
    t
}

#[test]
fn workspace_goal_rechecks_permissions_and_stops_after_completion() {
    let mut rows = vec![];
    for graph in [false, true] {
        let f = setup();
        let cwd = f.home.path();
        let mut t = workspace(&f, graph);
        t.send("/goal --budget 100 check local proof\r");
        let mut first = f.request("/responses");
        let offer = body(&mut first)["tools"].clone();
        assert_eq!(offer[0]["name"], "bash");
        let mut read = measured(bash("printf ok > proof.txt"));
        read["output"].as_array_mut().unwrap().push(
            json!({"type":"function_call","name":"get_goal","call_id":"check","arguments":"{}"}),
        );
        reply(first, 200, read);
        let mut next = f.request("/responses");
        let wire = body(&mut next);
        let output = wire["input"]
            .as_array()
            .unwrap()
            .iter()
            .find(|v| v["type"] == "function_call_output" && v["call_id"] == "check")
            .unwrap();
        let state: Value = serde_json::from_str(output["output"].as_str().unwrap()).unwrap();
        assert_eq!(state["objective"], "check local proof");
        let mut stop = update("finish", "complete");
        let mut late = bash("touch unwanted")["output"][0].clone();
        late["call_id"] = json!("late");
        stop["output"].as_array_mut().unwrap().push(late);
        reply(next, 200, stop);
        t.wait("Goal · complete");
        t.finish();
        let meta = metadata(&f);
        assert_eq!(fs::read_to_string(cwd.join("proof.txt")).unwrap(), "ok");
        assert!(!cwd.join("unwanted").exists());
        rows.push(vec![
            graph.into(),
            offer.as_array().unwrap().len() as u64,
            state["remaining_tokens"].as_u64().unwrap(),
            meta["thread_goal"]["tokens_used"].as_u64().unwrap(),
            meta["bash_calls"].as_u64().unwrap(),
            cwd.join("unwanted").exists().into(),
            cwd.join("bash-grants").exists().into(),
        ]);
    }
    design::observe("goalWorkspace.json", &rows);
}

#[test]
fn goal_continuation_cannot_reset_session_spending() {
    let mut rows = Vec::new();
    for graph in [false, true] {
        let f = setup();
        let mut args = vec!["--max-cost-usd", "0.02"];
        if graph {
            args.extend(["--session-program", GRAPH]);
        }
        let child = plain(&f, &args, "/goal verify spending");
        let mut first = measured(text("part one"));
        first["usage"]["cost_usd"] = json!(0.02);
        reply(f.request("/responses"), 200, first);
        success(child);
        let meta = metadata(&f);
        assert_eq!(meta["thread_goal"]["status"], "usage_limited");
        args.push("--continue");
        success(plain(&f, &args, "/goal resume"));
        assert!(f.server.try_recv().unwrap().is_none());
        rows.push(vec![
            graph.into(),
            metadata(&f)["model_calls"].as_u64().unwrap(),
            meta["thread_goal"]["tokens_used"].as_u64().unwrap(),
            u64::from(meta["thread_goal"]["status"] == "usage_limited"),
        ]);
    }
    design::observe("goalSpending.json", &rows);
}

// Capture wire and disk separately: neither the number of reminders nor the
// number of settled calls can be inferred from the other after a failed run.
#[test]
fn system_goal_history() {
    let mut rows = Vec::new();
    for graph in [false, true] {
        for (budget, sends) in [(100, 3), (54, 2), (27, 1)] {
            let f = setup();
            let args: &[&str] = if graph {
                &["--session-program", GRAPH]
            } else {
                &[]
            };
            let child = plain(
                &f,
                args,
                &format!("/goal --budget {budget} verify the widget"),
            );
            let mut previous = Vec::new();
            let mut wire = Vec::new();
            for turn in 1..=sends {
                let mut req = f.request("/responses");
                let packet = body(&mut req);
                let input = packet["input"].as_array().unwrap();
                assert!(input.starts_with(&previous));
                if turn > 1 {
                    let added = &input[previous.len()..];
                    assert!(
                        json!(added)
                            .to_string()
                            .contains(&format!("Goal turn {turn}"))
                    );
                }
                previous.clone_from(input);
                let names: Vec<_> = packet["tools"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|tool| tool["name"].as_str().unwrap())
                    .collect();
                assert_eq!(names, ["get_goal", "update_goal"]);
                wire.push(names.len() as u64);
                let answer = if turn == 3 {
                    update("done", "complete")
                } else {
                    measured(text("checking"))
                };
                reply(req, 200, answer);
            }
            success(child);
            assert!(f.server.try_recv().unwrap().is_none());
            let meta = metadata(&f);
            let goal = &meta["thread_goal"];
            assert_eq!(goal["objective"], "verify the widget");
            let mut row = vec![
                u64::from(graph),
                budget,
                wire.len() as u64,
                meta["model_calls"].as_u64().unwrap(),
                goal["tokens_used"].as_u64().unwrap(),
                u64::from(goal["status"] == "complete"),
                u64::from(goal["status"] == "budget_limited"),
            ];
            row.extend(wire);
            let journal = fs::read_to_string(session(&f).join("log/journal.jsonl")).unwrap();
            for line in journal.lines() {
                let event: Value = serde_json::from_str(line).unwrap();
                match event["type"].as_str().unwrap() {
                    "user" => row.push(10),
                    "usage" => row.push(20),
                    "goal_continuation" => row.push(30),
                    "sigil_graph" => {
                        assert_eq!(event["exit"], "success");
                        row.push(40);
                    }
                    _ => {}
                }
            }
            rows.push(row);
        }
    }
    design::observe("systemGoalHistory.json", &rows);
}

// Exercise one reserved batch. Journal records distinguish rejected calls
// from absent calls; the files distinguish recorded attempts from effects.
#[test]
fn ordered_goal_batch() {
    let mut rows = Vec::new();
    for graph in [false, true] {
        for (status, expected) in [
            ("complete", "complete"),
            ("paused", "paused"),
            ("blocked", "blocked"),
            ("complete", "budget limited"),
            ("complete", "usage limited"),
        ] {
            let f = setup();
            let mut t = workspace(&f, graph);
            let budget = if expected == "budget limited" {
                27
            } else {
                100
            };
            t.send(&format!("/goal --budget {budget} inspect the batch\r"));
            if status == "blocked" {
                for _ in 0..2 {
                    reply(
                        f.request("/responses"),
                        200,
                        measured(text("still blocked")),
                    );
                }
            }
            let mut req = f.request("/responses");
            assert_eq!(body(&mut req)["tools"][0]["name"], "bash");
            let marker = |id: &str| {
                let mut call = bash(&format!("printf ok > {id}"))["output"][0].clone();
                call["call_id"] = json!(id);
                call
            };
            let mut batch = update("stop", status);
            let calls = batch["output"].as_array_mut().unwrap();
            calls.insert(0, marker("before"));
            calls.push(marker("late"));
            calls.push(
                json!({"type":"function_call","name":"get_goal","call_id":"read","arguments":"{}"}),
            );
            let other = if status == "complete" {
                "paused"
            } else {
                "complete"
            };
            calls.push(update("replace", other)["output"][0].clone());
            calls.push(marker("last"));
            if expected == "usage limited" {
                batch.as_object_mut().unwrap().remove("usage");
            }
            reply(req, 200, batch);
            t.wait(&format!("Goal · {expected}"));
            t.finish();
            assert!(f.server.try_recv().unwrap().is_none());
            let meta = metadata(&f);
            let goal = &meta["thread_goal"];
            assert_eq!(goal["status"], expected.replace(' ', "_"));
            let journal = fs::read_to_string(session(&f).join("log/journal.jsonl")).unwrap();
            let ends: Vec<Value> = journal
                .lines()
                .map(|line| serde_json::from_str::<Value>(line).unwrap())
                .filter(|e| e["type"] == "tool_end")
                .collect();
            assert_eq!(
                ends.iter()
                    .map(|e| e["call_id"].as_str().unwrap())
                    .collect::<Vec<_>>(),
                ["before", "stop", "late", "read", "replace", "last"]
            );
            let rejected = ends
                .iter()
                .filter(|e| {
                    e["result"]
                        .as_str()
                        .unwrap()
                        .contains("Goal work has stopped")
                })
                .count();
            assert_eq!(rejected, 2);
            let mut row = vec![
                graph.into(),
                // Encode the observed status, not the input scenario.
                match goal["status"].as_str().unwrap() {
                    "complete" => 0,
                    "paused" => 1,
                    "blocked" => 2,
                    "budget_limited" => 3,
                    "usage_limited" => 4,
                    other => panic!("Unexpected goal status: {other}"),
                },
                meta["model_calls"].as_u64().unwrap(),
                goal["tokens_used"].as_u64().unwrap(),
                meta["tool_calls"].as_u64().unwrap(),
                meta["bash_calls"].as_u64().unwrap(),
                rejected as u64,
            ];
            for id in ["before", "late", "last"] {
                let path = f.home.path().join(id);
                let written = path.try_exists().unwrap();
                if written {
                    assert_eq!(fs::read_to_string(path).unwrap(), "ok");
                }
                assert_eq!(written, id == "before" && !expected.ends_with("limited"));
                row.push(written.into());
            }
            rows.push(row);
        }
    }
    design::observe("goalBatch.json", &rows);
}

// The local price stays below the cap. Only the provider quote changes.
#[test]
fn goal_quote_boundary() {
    let mut rows = Vec::new();
    for graph in [false, true] {
        for cents in [3, 4, 5] {
            let f = setup();
            let mut config = f.read("config.json");
            config["pricing_per_token"] = json!({
                "input": 0.0001, "cached_input": 0.00001, "cache_write": 0.0002,
                "cache_write_12h": 0.0004, "output": 0.0003
            });
            fs::write(f.home.path().join("config.json"), config.to_string()).unwrap();
            let mut args = vec!["--max-cost-usd", "0.04"];
            if graph {
                args.extend(["--session-program", GRAPH]);
            }
            let child = plain(&f, &args, "/goal --budget 100 check spending");
            let mut first = measured(text("part one"));
            first["usage"]["cost_usd"] = json!(f64::from(cents) / 100.0);
            first["usage"]["input_tokens_details"]["cache_write_tokens_details"] =
                json!({"ttl_30m_tokens": 3, "ttl_12h_tokens": 2});
            reply(f.request("/responses"), 200, first);
            let mut sends = 1;
            if cents < 4 {
                let mut second = f.request("/responses");
                assert!(
                    body(&mut second)["input"]
                        .to_string()
                        .contains("Goal turn 2")
                );
                sends += 1;
                reply(second, 200, update("done", "complete"));
            }
            success(child);
            assert!(f.server.try_recv().unwrap().is_none());
            let meta = metadata(&f);
            let goal = &meta["thread_goal"];
            assert_eq!(
                goal["status"],
                if cents < 4 {
                    "complete"
                } else {
                    "usage_limited"
                }
            );
            let journal = fs::read_to_string(session(&f).join("log/journal.jsonl")).unwrap();
            let usage: Vec<Value> = journal
                .lines()
                .map(|s| serde_json::from_str::<Value>(s).unwrap())
                .filter(|e| e["type"] == "usage")
                .collect();
            assert_eq!(usage.len() as u64, sends);
            let micros = |n: &Value| (n.as_f64().unwrap() * 1e6).round() as u64;
            rows.push(vec![
                graph.into(),
                micros(&usage[0]["provider_cost_usd"]),
                micros(&usage[0]["cost_usd"]),
                sends,
                meta["model_calls"].as_u64().unwrap(),
                goal["tokens_used"].as_u64().unwrap(),
                micros(&meta["cost_usd"]),
                micros(&meta["cost_limit_extra_usd"]),
                (goal["status"] == "complete").into(),
            ]);
        }
    }
    design::observe("goalQuoteBoundary.json", &rows);
}

// Keep the first charge when the completion reply carries only partial evidence.
#[test]
fn goal_cache_evidence() {
    let mut rows = Vec::new();
    for graph in [false, true] {
        let cases = [
            json!({"input_tokens":10,"input_tokens_details":{"cached_tokens":0},"output_tokens":7}),
            json!({"input_tokens":10,"output_tokens":7}),
            json!({"input_tokens":10,"input_tokens_details":{"cached_tokens":11},"output_tokens":7}),
            json!({"input_tokens":10,"input_tokens_details":{"cached_tokens":8,"cache_write_tokens":3},"output_tokens":7}),
            json!({"input_tokens":10,"input_tokens_details":{"cached_tokens":8}}),
            json!({"input_tokens":0,"output_tokens":7}),
            json!({"output_tokens":7}),
            Value::Null,
            json!({"input_tokens":10,"input_tokens_details":{"cached_tokens":8,"cache_write_tokens":2},"output_tokens":7}),
        ];
        for (case, usage) in cases.into_iter().enumerate() {
            let f = setup();
            let args: &[&str] = if graph {
                &["--session-program", GRAPH]
            } else {
                &[]
            };
            // 27 units on the first turn, 17 remaining at completion.
            let child = plain(&f, args, "/goal --budget 44 verify cache counts");
            reply(f.request("/responses"), 200, measured(text("started")));
            let mut done = update("done", "complete");
            done["usage"] = usage;
            reply(f.request("/responses"), 200, done);
            success(child);
            assert!(f.server.try_recv().unwrap().is_none());
            let meta = metadata(&f);
            let goal = &meta["thread_goal"];
            let journal = fs::read_to_string(session(&f).join("log/journal.jsonl")).unwrap();
            let events: Vec<Value> = journal
                .lines()
                .map(|s| serde_json::from_str::<Value>(s).unwrap())
                .filter(|v| v["type"] == "usage")
                .collect();
            assert_eq!(events.len(), 2);
            let last = &events[1];
            for key in [
                "input_tokens",
                "cached_tokens",
                "output_tokens",
                "cache_write_tokens",
            ] {
                assert_eq!(
                    meta[key],
                    events[0][key].as_u64().unwrap() + last[key].as_u64().unwrap(),
                    "{key}"
                );
            }
            rows.push(vec![
                graph.into(),
                case as u64,
                meta["model_calls"].as_u64().unwrap(),
                goal["tokens_used"].as_u64().unwrap(),
                goal["estimated"].as_bool().unwrap().into(),
                match goal["status"].as_str().unwrap() {
                    "complete" => 0,
                    "budget_limited" => 1,
                    "usage_limited" => 2,
                    status => panic!("Unexpected goal status: {status}"),
                },
                meta["input_tokens"].as_u64().unwrap(),
                meta["cached_tokens"].as_u64().unwrap(),
                meta["output_tokens"].as_u64().unwrap(),
                meta["usage_complete"].as_bool().unwrap().into(),
                last["cache_measured"].as_bool().unwrap().into(),
                last["usage_complete"].as_bool().unwrap().into(),
                last["cache_write_tokens"].as_u64().unwrap(),
            ]);
        }
    }
    design::observe("goalCacheEvidence.json", &rows);
}

// A new model changes the request, not the saved objective or ledger.
#[test]
fn goal_resume_model() {
    let mut rows = Vec::new();
    for graph in [false, true] {
        for (budget, cents) in [(55, 2), (54, 2), (55, 1)] {
            let f = setup();
            let mut args = Vec::new();
            if graph {
                args.extend(["--session-program", GRAPH]);
            }
            let child = plain(
                &f,
                &args,
                &format!("/goal --budget {budget} check accounting"),
            );
            let mut first = f.request("/responses");
            assert_eq!(body(&mut first)["model"], "local");
            let mut pause = update("stop", "paused");
            pause["usage"]["cost_usd"] = json!(0.01);
            reply(first, 200, pause);
            success(child);
            let saved = metadata(&f);
            assert_eq!(saved["thread_goal"]["status"], "paused");
            let limit = format!("0.0{cents}");
            args.extend([
                "--continue",
                "--model",
                "local-next",
                "--max-cost-usd",
                &limit,
            ]);
            let child = plain(&f, &args, "/goal resume");
            if cents > 1 {
                let mut second = f.request("/responses");
                let request = body(&mut second);
                assert_eq!(request["model"], "local-next");
                let prompt = request["input"].to_string();
                assert!(prompt.contains(&format!("remaining: {}.", budget - 27)));
                let mut done = update("done", "complete");
                done["usage"]["cost_usd"] = json!(0.02);
                reply(second, 200, done);
            }
            success(child);
            assert!(f.server.try_recv().unwrap().is_none());
            let after = metadata(&f);
            let goal = &after["thread_goal"];
            assert_eq!(goal["objective"], saved["thread_goal"]["objective"]);
            assert_eq!(goal["token_budget"], budget);
            let journal = fs::read_to_string(session(&f).join("log/journal.jsonl")).unwrap();
            let models: Vec<u64> = journal
                .lines()
                .map(|s| serde_json::from_str::<Value>(s).unwrap())
                .filter(|e| e["type"] == "usage")
                .map(|e| match e["request_model"].as_str().unwrap() {
                    "local" => 0,
                    "local-next" => 1,
                    other => panic!("unexpected model {other}"),
                })
                .collect();
            let mut row = vec![
                graph.into(),
                budget,
                cents,
                saved["thread_goal"]["tokens_used"].as_u64().unwrap(),
                goal["tokens_used"].as_u64().unwrap(),
                after["model_calls"].as_u64().unwrap(),
                (after["cost_usd"].as_f64().unwrap() * 100.0).round() as u64,
                match goal["status"].as_str().unwrap() {
                    "paused" => 0,
                    "complete" => 1,
                    "budget_limited" => 2,
                    other => panic!("unexpected goal status {other}"),
                },
            ];
            row.extend(models);
            rows.push(row);
        }
    }
    design::observe("goalResumeModel.json", &rows);
}

// Respond until the CLI exits, not until an expected number of calls has arrived.
// A zero completion turn means every reply reports more work to do.
fn capture_goal_turns(f: &Fixture, mut child: Child, complete_at: u64) -> Vec<Value> {
    let mut requests = Vec::new();
    let start = std::time::Instant::now();
    while child.try_wait().unwrap().is_none() {
        if start.elapsed() > Duration::from_secs(10) {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!("goal stalled after {} requests", requests.len());
        }
        let Some(mut req) = f.server.recv_timeout(Duration::from_millis(10)).unwrap() else {
            continue;
        };
        assert_eq!(req.url(), "/responses");
        assert_eq!(req.method(), &tiny_http::Method::Post);
        requests.push(body(&mut req));
        let turn = requests.len() as u64;
        let answer = if turn == complete_at {
            update("finish", "complete")
        } else {
            measured(text(&format!("checked part {turn}")))
        };
        reply(req, 200, answer);
    }
    success(child);
    assert!(f.server.try_recv().unwrap().is_none());
    requests
}

// Decode only the appended pair. A prior reminder in the stable prefix
// must not count as a second delivery or stand in for a missing one.
fn goal_wire_reminders(requests: &[Value], budget: u64) -> Vec<u64> {
    let first = &requests[0];
    assert_eq!(first["input"].as_array().unwrap().len(), 1);
    assert_eq!(first["input"][0]["role"], "user");
    let prompt = first["input"][0]["content"][0]["text"].as_str().unwrap();
    assert!(prompt.contains("verify each part"));
    assert!(prompt.ends_with(&format!("Token budget: {budget}; remaining: {budget}.")));
    let tools = first["tools"].as_array().unwrap();
    assert_eq!(tools.len(), 2);
    assert_eq!(tools[0]["name"], "get_goal");
    assert_eq!(tools[1]["name"], "update_goal");
    let mut reminders = Vec::new();
    for (i, pair) in requests.windows(2).enumerate() {
        assert_eq!(pair[1]["instructions"], first["instructions"]);
        assert_eq!(pair[1]["tools"], first["tools"]);
        let prior = pair[0]["input"].as_array().unwrap();
        let next = pair[1]["input"].as_array().unwrap();
        let [answer, reminder] = next.strip_prefix(prior.as_slice()).unwrap() else {
            panic!("expected one progress message and one reminder");
        };
        assert_eq!(
            answer,
            &text(&format!("checked part {}", i + 1))["output"][0]
        );
        assert_eq!(reminder["role"], "developer");
        assert_eq!(reminder["content"].as_array().unwrap().len(), 1);
        assert_eq!(reminder["content"][0]["type"], "input_text");
        let note = reminder["content"][0]["text"].as_str().unwrap();
        assert_eq!(note.matches("Goal turn ").count(), 1);
        let turn = note
            .strip_prefix("[harness] Goal turn ")
            .unwrap()
            .split_once(". ")
            .unwrap()
            .0
            .parse::<u64>()
            .unwrap();
        let remaining = note
            .rsplit_once("remaining: ")
            .unwrap()
            .1
            .strip_suffix('.')
            .unwrap()
            .parse::<u64>()
            .unwrap();
        assert_eq!(turn, i as u64 + 2);
        assert_eq!(remaining, budget - 27 * (turn - 1));
        reminders.extend([turn, remaining]);
    }
    reminders
}

fn goal_turn_journal(f: &Fixture, graph: bool, calls: u64, meta: &Value) -> (u64, u64) {
    let journal = fs::read_to_string(session(f).join("log/journal.jsonl")).unwrap();
    let mut order = Vec::new();
    let mut charges = Vec::new();
    let mut continuations = 0;
    for line in journal.lines() {
        let event: Value = serde_json::from_str(line).unwrap();
        match event["type"].as_str().unwrap() {
            "user" => order.push("user"),
            "model_call" => order.push("call"),
            "usage" => {
                order.push("usage");
                assert_eq!(event["turn"], charges.len() + 1);
                assert_eq!(event["usage_complete"], true);
                assert_eq!(event["cache_measured"], true);
                assert_eq!(event["input_tokens"], 100);
                assert_eq!(event["cached_tokens"], 80);
                assert_eq!(event["cache_write_tokens"], 5);
                assert_eq!(event["output_tokens"], 7);
                let id = event["billing_id"].as_str().unwrap().to_owned();
                assert!(!id.is_empty() && !charges.contains(&id));
                charges.push(id);
            }
            "goal_continuation" => {
                order.push("reminder");
                continuations += 1;
            }
            "sigil_graph" => {
                assert_eq!(event["exit"], "success");
                order.push("graph");
            }
            _ => {}
        }
    }
    let mut expected = vec!["user", "call", "usage"];
    for _ in 1..calls {
        expected.extend(["reminder", "call", "usage"]);
    }
    if graph {
        expected.push("graph");
    }
    assert_eq!(order, expected);
    assert_eq!(meta["last_billing_id"], charges.last().unwrap().as_str());
    (charges.len() as u64, continuations)
}

#[test]
fn system_goal_turns() {
    let mut rows = Vec::new();
    for graph in [false, true] {
        for (budget, limit, complete_at, sends, expected) in [
            (100, 4, 3, 3, "complete"),
            (81, 4, 3, 3, "budget_limited"),
            (81, 4, 0, 3, "budget_limited"),
            (100, 3, 0, 3, "paused"),
            (100, 2, 0, 2, "paused"),
            (100, 4, 1, 1, "complete"),
        ] {
            let f = setup();
            let max_turns = limit.to_string();
            let mut args = vec!["--max-turns", &max_turns];
            if graph {
                args.extend(["--session-program", GRAPH]);
            }
            let child = plain(
                &f,
                &args,
                &format!("/goal --budget {budget} verify each part"),
            );
            let requests = capture_goal_turns(&f, child, complete_at);
            let wire = requests.len() as u64;
            assert_eq!(
                wire, sends,
                "graph={graph} budget={budget} limit={limit} complete_at={complete_at}"
            );
            let reminders = goal_wire_reminders(&requests, budget);
            let meta = metadata(&f);
            let goal = &meta["thread_goal"];
            let (usage, continuations) = goal_turn_journal(&f, graph, wire, &meta);
            assert_eq!(meta["model_calls"], wire);
            assert_eq!(meta["usage_complete"], true);
            assert_eq!(meta["input_tokens"], 100 * wire);
            assert_eq!(meta["cached_tokens"], 80 * wire);
            assert_eq!(meta["cache_write_tokens"], 5 * wire);
            assert_eq!(meta["output_tokens"], 7 * wire);
            assert_eq!(meta["tool_calls"], u64::from(complete_at != 0));
            assert_eq!(meta["bash_calls"], 0);
            assert_eq!(goal["objective"], "verify each part");
            assert_eq!(goal["token_budget"], budget);
            assert_eq!(goal["estimated"], false);
            assert_eq!(goal["tokens_used"], 27 * wire);
            assert_eq!(goal["status"], expected);
            let mut row = vec![
                graph.into(),
                budget,
                limit,
                complete_at,
                wire,
                meta["model_calls"].as_u64().unwrap(),
                goal["tokens_used"].as_u64().unwrap(),
                match goal["status"].as_str().unwrap() {
                    "complete" => 0,
                    "budget_limited" => 1,
                    "paused" => 2,
                    other => panic!("unexpected goal status: {other}"),
                },
                usage,
                continuations,
            ];
            row.extend(reminders);
            rows.push(row);
        }
    }
    design::observe("systemTurns.json", &rows);
}
