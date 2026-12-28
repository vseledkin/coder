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

/// Native goals have no default step limit. The reviewed graph stays at 64.
#[test]
fn default_step_limit_applies_only_to_sigil_goals() {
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
        if !graph {
            reply(f.request("/responses"), 200, update("done", "complete"));
        }
        success(child);
        assert!(f.server.try_recv().unwrap().is_none());
        let meta = metadata(&f);
        assert_eq!(meta["model_calls"], if graph { 64 } else { 65 });
        assert_eq!(
            meta["thread_goal"]["status"],
            if graph { "paused" } else { "complete" }
        );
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
    t.wait("Goal · active");
    t.send("/goal\r");
    t.wait("Objective: check the widget");
    t.send("/goal pause\r");
    t.wait("Goal paused.");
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
    t.wait("Bash enabled");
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
