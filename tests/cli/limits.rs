//! Check output limits, interrupted streams, and tool safety across model APIs.

// Rust guideline compliant 2026-08-12

use super::{Fixture, body, reply, runtime::session, success, text};
use serde_json::{Value, json};
use std::fs;
use tiny_http::{Header, Request, Response};

fn stream(req: Request, packets: &[Value]) {
    let wire: String = packets.iter().map(|p| format!("data: {p}\n\n")).collect();
    req.respond(
        Response::from_string(wire)
            .with_header(Header::from_bytes("Content-Type", "text/event-stream").unwrap()),
    )
    .unwrap();
}

fn meta(f: &Fixture) -> Value {
    serde_json::from_slice(&fs::read(session(f).join(".state/meta.json")).unwrap()).unwrap()
}

#[test]
fn output_limits_preserve_partial_text_and_usage_and_continue() {
    for (provider, path, reason) in [
        ("openai-responses", "/responses", "max_output_tokens"),
        ("openai-chat", "/chat/completions", "length"),
        ("anthropic", "/v1/messages", "max_tokens"),
        ("anthropic", "/v1/messages", "model_context_window_exceeded"),
    ] {
        for streaming in [false, true] {
            let f = Fixture::new();
            let child = f.task(&[
                "--provider",
                provider,
                "--model",
                "local",
                "--max-turns",
                "2",
            ]);
            let req = f.request(path);
            let usage = json!({"input_tokens":10,"output_tokens":1});
            let chat_usage = json!({"prompt_tokens":10,"completion_tokens":1});
            let item = &text("half a")["output"][0];
            let details = json!({"reason":reason});
            match (provider, streaming) {
                ("openai-responses", false) => reply(
                    req,
                    200,
                    json!({"status":"incomplete","incomplete_details":details,"output":[item],"usage":usage}),
                ),
                ("openai-responses", true) => stream(
                    req,
                    &[
                        json!({"type":"response.output_item.done","item":item}),
                        json!({"type":"response.incomplete","response":{"status":"incomplete","incomplete_details":details,"usage":usage}}),
                    ],
                ),
                ("openai-chat", false) => reply(
                    req,
                    200,
                    json!({"choices":[{"finish_reason":reason,"message":{"role":"assistant","content":"half a"}}],"usage":chat_usage}),
                ),
                ("openai-chat", true) => stream(
                    req,
                    &[
                        json!({"choices":[{"delta":{"content":"half a"},"finish_reason":reason}]}),
                        json!({"choices":[],"usage":chat_usage}),
                    ],
                ),
                (_, false) => reply(
                    req,
                    200,
                    json!({"stop_reason":reason,"content":[{"type":"text","text":"half a"}],"usage":usage}),
                ),
                (_, true) => stream(
                    req,
                    &[
                        json!({"type":"message_start","message":{"content":[{"type":"text","text":"half a"}],"usage":{"input_tokens":10}}}),
                        json!({"type":"message_delta","delta":{"stop_reason":reason},"usage":{"output_tokens":1}}),
                        json!({"type":"message_stop"}),
                    ],
                ),
            }
            let mut req = f.request(path);
            let next = body(&mut req);
            let history = next.get("input").unwrap_or(&next["messages"]).to_string();
            assert_eq!(history.matches("half a").count(), 1, "{provider}");
            assert!(
                history.contains("the model response was cut off") && history.contains(reason),
                "{provider}"
            );
            let mut last = match provider {
                "openai-responses" => text("whole answer"),
                "openai-chat" => {
                    json!({"choices":[{"finish_reason":"stop","message":{"role":"assistant","content":"whole answer"}}]})
                }
                _ => {
                    json!({"stop_reason":"end_turn","content":[{"type":"text","text":"whole answer"}]})
                }
            };
            last["usage"] = if provider == "openai-chat" {
                chat_usage
            } else {
                usage
            };
            reply(req, 200, last);
            assert_eq!(success(child), "whole answer\n");
            let saved = meta(&f);
            assert_eq!(saved["turn"], 2);
            assert_eq!(saved["input_tokens"], 20);
            assert_eq!(saved["output_tokens"], 2);
            assert_eq!(saved["finish_summary"], "whole answer");
        }
    }
}

#[test]
fn cut_off_tools_are_answered_without_running() {
    for (provider, path) in [
        ("anthropic", "/v1/messages"),
        ("openai-chat", "/chat/completions"),
        ("openai-responses", "/responses"),
    ] {
        let f = Fixture::new();
        let child = f.task(&[
            "--provider",
            provider,
            "--model",
            "claude-opus-5-5",
            "--allow-bash",
            "--max-turns",
            "2",
        ]);
        let args = json!({"command":"touch unexpected"});
        let partial = match provider {
            "anthropic" => {
                json!({"stop_reason":"max_tokens","content":[{"type":"tool_use","id":"one","name":"bash","input":args}]})
            }
            "openai-chat" => {
                json!({"choices":[{"finish_reason":"length","message":{"role":"assistant","tool_calls":[{"id":"one","function":{"name":"bash","arguments":r#"{"command":"touch unexpected"#}}]}}]})
            }
            _ => {
                json!({"status":"incomplete","incomplete_details":{"reason":"max_output_tokens"},"output":[{"type":"function_call","status":"incomplete","name":"bash","call_id":"one","arguments":args.to_string()}]})
            }
        };
        reply(f.request(path), 200, partial);
        let mut req = f.request(path);
        let next = body(&mut req);
        let (id, output, answer) = match provider {
            "anthropic" => {
                let result = &next["messages"][2]["content"][0];
                assert_eq!(next["messages"][3]["role"], "system");
                (
                    &result["tool_use_id"],
                    &result["content"],
                    json!({"stop_reason":"end_turn","content":[{"type":"text","text":"ok"}]}),
                )
            }
            "openai-chat" => {
                let result = &next["messages"][3];
                (
                    &result["tool_call_id"],
                    &result["content"],
                    json!({"choices":[{"finish_reason":"stop","message":{"role":"assistant","content":"ok"}}]}),
                )
            }
            _ => {
                let result = &next["input"][2];
                (&result["call_id"], &result["output"], text("ok"))
            }
        };
        assert_eq!(id, "one");
        let output = output.as_str().unwrap();
        assert!(output.contains("cut off") && output.contains("not run"));
        reply(req, 200, answer);
        assert_eq!(success(child), "ok\n");
        assert!(!f.home.path().join("unexpected").exists());
        assert_eq!(meta(&f)["bash_calls"], 0);
    }
}

#[test]
fn incomplete_turn_respects_budget_and_keeps_the_partial_reply() {
    let f = Fixture::new();
    let child = f.task(&["--max-turns", "1"]);
    reply(
        f.request("/responses"),
        200,
        json!({"status":"incomplete","output":text("first fragment")["output"],"incomplete_details":{"reason":"max_output_tokens"},"usage":{"input_tokens":12,"output_tokens":7}}),
    );
    let out = child.wait_with_output().unwrap();
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("--max-turns"));
    assert_eq!(meta(&f)["output_tokens"], 7);
    assert!(
        fs::read_to_string(session(&f).join("transcript.json"))
            .unwrap()
            .contains("first fragment")
    );
}

#[test]
fn malformed_claude_tool_input_is_never_executed_on_cutoff() {
    let f = Fixture::new();
    let child = f.task(&[
        "--provider",
        "anthropic",
        "--allow-bash",
        "--max-turns",
        "2",
    ]);
    let path = "/v1/messages";
    stream(
        f.request(path),
        &[
            json!({"type":"message_start","message":{"content":[],"usage":{"input_tokens":33}}}),
            json!({"type":"content_block_start","content_block":{"type":"tool_use","name":"bash","id":"a","input":{"command":"touch unexpected"}}}),
            json!({"type":"content_block_delta","delta":{"partial_json":r#"{"command": "touch unexpected"#}}),
            json!({"type":"content_block_stop"}),
            json!({"type":"message_delta","delta":{"stop_reason":"max_tokens","stop_details":{"limit":27}},"usage":{"output_tokens":27}}),
            json!({"type":"message_stop"}),
        ],
    );
    let mut req = f.request(path);
    let next = body(&mut req);
    assert_eq!(next["messages"][1]["content"][0]["input"], json!({}));
    let result = &next["messages"][2]["content"][0];
    assert_eq!(result["tool_use_id"], "a");
    assert!(result["content"].as_str().unwrap().contains("not run"));
    assert!(next["messages"].to_string().contains("stop_details"));
    reply(
        req,
        200,
        json!({"stop_reason":"end_turn","content":[{"type":"text","text":"ok"}]}),
    );
    assert_eq!(success(child), "ok\n");
    assert_eq!(meta(&f)["output_tokens"], 27);
    assert!(!f.home.path().join("unexpected").exists());
}

#[test]
fn missing_claude_stop_reason_retries_the_same_request_without_running_tools() {
    let f = Fixture::new();
    let child = f.task(&[
        "--provider",
        "anthropic",
        "--allow-bash",
        "--max-turns",
        "1",
    ]);
    let path = "/v1/messages";
    let mut req = f.request(path);
    let initial = body(&mut req);
    stream(
        req,
        &[
            json!({"type":"message_start","message":{"content":[{"type":"tool_use","name":"bash","input":{"command":"touch unexpected"},"id":"bad"}]}}),
            json!({"type":"message_stop"}),
        ],
    );
    let mut req = f.request(path);
    assert_eq!(body(&mut req), initial);
    reply(
        req,
        200,
        json!({"stop_reason":"end_turn","content":[{"type":"text","text":"ok"}]}),
    );
    assert_eq!(success(child), "ok\n");
    assert_eq!(meta(&f)["turn"], 1);
    assert!(!f.home.path().join("unexpected").exists());
}

#[test]
fn empty_replies_keep_the_same_input_and_account_for_each_attempt() {
    let f = Fixture::new();
    let child = f.task(&["--allow-bash", "--max-turns", "3"]);
    let path = "/responses";
    let mut req = f.request(path);
    let initial = body(&mut req);
    for _ in 0..2 {
        reply(
            req,
            200,
            json!({"status":"completed","output":[],"usage":{"input_tokens":8,"output_tokens":1}}),
        );
        req = f.request(path);
        assert_eq!(body(&mut req)["input"], initial["input"]);
    }
    reply(req, 200, text("ok"));
    assert_eq!(success(child), "ok\n");
    let saved = meta(&f);
    assert_eq!(saved["model_calls"], 3);
    assert_eq!(saved["input_tokens"], 16);
}

#[test]
fn shell_counts_executions_separately_from_rejected_tool_requests() {
    let f = Fixture::new();
    let child = f.task(&["--allow-bash", "--max-turns", "2"]);
    let path = "/responses";
    let call = |name: &str, id: &str, command: &str, timeout: Value| {
        json!({"type":"function_call","name":name,"call_id":id,
            "arguments":json!({"command":command,"timeout_s":timeout}).to_string()})
    };
    reply(
        f.request(path),
        200,
        json!({"status":"completed","output":[
            call("bash","str","printf ready",json!(" 2 ")),
            call("bash","float","printf '五字'; exit 3",json!(2.5)),
            call("bash","negative","touch unexpected",json!(-1)),
            call("bash","too-long","touch unexpected",json!(86401)),
            call("bash","bad-type","touch unexpected",json!({"seconds":2})),
            call("missing","unknown","touch unexpected",Value::Null),
        ]}),
    );
    let mut req = f.request(path);
    let next = body(&mut req);
    let outputs: Vec<_> = next["input"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|item| item["output"].as_str())
        .collect();
    assert_eq!(outputs.len(), 6);
    assert!(outputs[0].starts_with("ready\n[exit 0,"), "{outputs:?}");
    assert!(outputs[1].starts_with("五字\n[exit 3,"));
    assert!(
        outputs[2..4]
            .iter()
            .all(|s| s.contains("between 1 and 86400"))
    );
    assert!(outputs[4].contains("number of seconds"));
    assert!(outputs[5].contains("unknown tool missing"));
    reply(req, 200, text("ok"));
    assert_eq!(success(child), "ok\n");
    assert!(!f.home.path().join("unexpected").exists());
    let saved = meta(&f);
    assert_eq!(saved["tool_calls"], 6);
    assert_eq!(saved["bash_calls"], 2);
    let events = fs::read_to_string(session(&f).join("log/journal.jsonl")).unwrap();
    let results: Vec<Value> = events
        .lines()
        .map(|l| serde_json::from_str::<Value>(l).unwrap())
        .filter(|e| e["kind"] == "tool_result")
        .collect();
    assert_eq!(results.len(), 6);
    assert_eq!(results[1]["exit_code"], 3);
    assert_eq!(results[1]["chars"], 2);
    assert_eq!(
        fs::read_to_string(results[1]["output"].as_str().unwrap()).unwrap(),
        "$ printf '五字'; exit 3\n五字"
    );
    for skipped in &results[2..] {
        assert_eq!(skipped["killed"], false);
        assert!(skipped["output"].is_null());
        assert!(skipped["exit_code"].is_null());
    }
}

#[test]
fn chat_cutoff_keeps_the_finished_call_and_skips_the_truncated_one() {
    let f = Fixture::new();
    let child = f.task(&[
        "--provider",
        "openai-chat",
        "--model",
        "local",
        "--allow-bash",
        "--max-turns",
        "2",
    ]);
    let path = "/chat/completions";
    stream(
        f.request(path),
        &[
            json!({"choices":[{"delta":{"tool_calls":[{"id":"one","index":0,"function":{"name":"bash","arguments":r#"{"command":"printf complete"}"#}}]}}]}),
            json!({"choices":[{"delta":{"tool_calls":[{"id":"two","index":1,"function":{"name":"bash","arguments":r#"{"command":"touch unexpected"#}}]},"finish_reason":"length"}]}),
        ],
    );
    let mut req = f.request(path);
    let next = body(&mut req);
    let messages = &next["messages"];
    assert_eq!(messages[3]["tool_call_id"], "one");
    assert!(
        messages[3]["content"]
            .as_str()
            .unwrap()
            .starts_with("complete\n[exit 0,")
    );
    assert_eq!(messages[4]["tool_call_id"], "two");
    assert!(messages[4]["content"].as_str().unwrap().contains("not run"));
    assert!(messages[5]["content"].as_str().unwrap().contains("length"));
    reply(
        req,
        200,
        json!({"choices":[{"finish_reason":"stop","message":{"content":"done"}}]}),
    );
    assert_eq!(success(child), "done\n");
    assert_eq!(meta(&f)["bash_calls"], 1);
    assert!(!f.home.path().join("unexpected").exists());
}

#[test]
fn switching_chats_uses_the_selected_turn_budget() {
    use std::{
        io::Write,
        process::Stdio,
        time::{Duration, Instant},
    };
    let mut rows = vec![];
    for (prior, target) in [(2, 1), (1, 2), (1, 0)] {
        for override_cap in [0, 1, 2] {
            let f = Fixture::new();
            let home = f.home.path();
            fs::write(
                home.join("config.json"),
                json!({"api_base":f.base,"session_titles":"off"}).to_string(),
            )
            .unwrap();
            let seed = |limit: u64| {
                success(
                    f.cmd(&["--plain", "--max-turns", &limit.to_string()])
                        .spawn()
                        .unwrap(),
                );
            };
            seed(prior);
            let source = session(&f);
            let command = if target == 0 {
                "/new".to_owned()
            } else {
                seed(target);
                let other = fs::read_dir(home.join("sessions"))
                    .unwrap()
                    .map(|e| e.unwrap().path())
                    .find(|d| d != &source)
                    .unwrap();
                format!("/resume {}", other.file_name().unwrap().to_str().unwrap())
            };
            let mut cmd = f.cmd(&[
                "--plain",
                "--resume",
                source.file_name().unwrap().to_str().unwrap(),
            ]);
            if override_cap != 0 {
                cmd.args(["--max-turns", &override_cap.to_string()]);
            }
            let mut child = cmd.stdin(Stdio::piped()).spawn().unwrap();
            writeln!(child.stdin.take().unwrap(), "{command}\nquestion\n/quit").unwrap();
            let mut first = f.request("/responses");
            assert!(body(&mut first)["input"].to_string().contains("question"));
            reply(
                first,
                200,
                json!({"status":"incomplete","output":text("partial")["output"],
                "incomplete_details":{"reason":"max_output_tokens"}}),
            );
            let mut calls = 1;
            let deadline = Instant::now() + Duration::from_secs(6);
            while child.try_wait().unwrap().is_none() {
                assert!(
                    Instant::now() < deadline,
                    "waiting for a reply after {command}"
                );
                if let Some(req) = f.server.recv_timeout(Duration::from_millis(20)).unwrap() {
                    assert_eq!(req.url(), "/responses");
                    calls += 1;
                    reply(req, 200, text("completed"));
                }
            }
            let output = child.wait_with_output().unwrap();
            assert!(output.status.success());
            let stopped = String::from_utf8_lossy(&output.stderr).contains("Reached --max-turns 1");
            rows.push(vec![prior, target, override_cap, calls, stopped.into()]);
            let limited = override_cap == 1 || (override_cap == 0 && target == 1);
            assert_eq!(
                (calls, stopped),
                (if limited { 1 } else { 2 }, limited),
                "{rows:?}"
            );
        }
    }
    super::design::observe("budgets.json", &rows);
}

/// Hold the first response open across two user submissions. The next reply
/// is cut off, so the final request is possible only with sufficient budget.
#[test]
fn queued_followup_turn_boundaries() {
    use super::terminal::Terminal;
    fn cutoff() -> Value {
        let mut reply = text("partial");
        reply["status"] = json!("incomplete");
        reply["incomplete_details"] = json!({"reason":"max_output_tokens"});
        reply
    }

    let mut rows = vec![];
    for limit in 1..=3u64 {
        let mut capped = text("answer before cap");
        if limit != 3 {
            capped["usage"] =
                json!({"input_tokens":12,"output_tokens":5,"cost_usd":0.01 * limit as f64});
        }
        for (kind, first) in [
            text("first complete"),
            cutoff(),
            super::bash("printf budgettool"),
            capped,
        ]
        .into_iter()
        .enumerate()
        {
            let f = Fixture::new();
            fs::write(
                f.home.path().join("config.json"),
                json!({"api_base": f.base,"session_titles":"off","mid_turn_steering":false,
                "projects":{(f.home.path().canonicalize().unwrap().to_str().unwrap()):"trusted"}})
                .to_string(),
            )
            .unwrap();
            let cap = limit.to_string();
            let mut args = vec!["--allow-bash", "--max-turns", &cap];
            if kind == 3 {
                args.extend(["--max-cost-usd", "0.01"]);
            }
            let mut t = Terminal::sized(&f, &args, 38, 120);
            t.wait("Ask anything");
            t.send("begin\r");
            let held = f.request("/responses");
            t.wait("esc to interrupt");
            t.send("firstnote\rsecondnote\r");
            t.wait("at the next step");
            reply(held, 200, first);
            let remaining = match kind {
                0 => limit,
                3 => 0,
                _ => limit - 1,
            };
            let mut counts = vec![];
            for i in 0..remaining.min(2) {
                let mut req = f.request("/responses");
                let payload = body(&mut req);
                let users: Vec<_> = payload["input"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .filter(|m| m["role"] == "user")
                    .skip(1)
                    .map(|m| m["content"][0]["text"].as_str().unwrap())
                    .collect();
                assert_eq!(users.join("\n\n"), "firstnote\n\nsecondnote");
                counts.push(users.len() as u64);
                reply(
                    req,
                    200,
                    if i == 0 {
                        cutoff()
                    } else {
                        text("finishedbatch")
                    },
                );
            }
            if kind == 3 {
                t.wait("2 back in the input");
                t.wait("secondnote");
            } else if remaining >= 2 {
                t.wait_for("finishedbatch", "enter queues a message");
            } else {
                t.wait_for("Stopped", "enter queues a message");
            }
            let screen = t.visible();
            let restored = screen.contains("2 back in the input");
            if restored {
                assert_eq!(screen.matches("firstnote").count(), 1, "{screen}");
                assert_eq!(screen.matches("secondnote").count(), 1, "{screen}");
                if kind == 3 {
                    // A manual resubmission must not leave a phantom user
                    // message or bypass the session's spending limit.
                    t.send("\r");
                    t.wait("1 back in the input");
                    t.wait("secondnote");
                }
                t.send("\x03");
                t.wait("Cleared");
            }
            t.finish();
            assert!(f.server.try_recv().unwrap().is_none());
            let records: Vec<Value> =
                serde_json::from_slice(&fs::read(session(&f).join("messages.json")).unwrap())
                    .unwrap();
            let mut row = vec![
                limit,
                kind as u64,
                meta(&f)["model_calls"].as_u64().unwrap(),
                records.len() as u64,
                restored.into(),
                screen.contains("finishedbatch").into(),
            ];
            row.extend(counts);
            rows.push(row);
        }
    }
    super::design::observe("followups.json", &rows);
}

#[test]
fn chat_choices_isolate_tools_and_text_across_reordered_packets() {
    let mut rows = vec![];
    let path = "/chat/completions";
    for streaming in [false, true] {
        let f = Fixture::new();
        fs::write(
            f.home.path().join("config.json"),
            json!({"api_base":f.base,"provider":"openai-chat","model":"local","stream":streaming,"request_extra":{"n":2}}).to_string(),
        )
        .unwrap();
        let child = f
            .cmd(&["-p", "test", "--allow-bash", "--max-turns", "2"])
            .spawn()
            .unwrap();
        let mut first = f.request(path);
        assert_eq!(body(&mut first)["n"], 2);
        let call = |index, id: &str| {
            json!({"index":index,"finish_reason":"tool_calls",
            (if streaming {"delta"} else {"message"}):{"tool_calls":[{"index":0,"id":id,
                "type":"function","function":{"name":"bash","arguments":json!({"command":format!("touch {id}")}).to_string()}}]}})
        };
        let calls = json!({"choices":[call(1,"alternate"),call(0,"primary")]});
        let usage = json!({"prompt_tokens":35,"completion_tokens":7});
        if streaming {
            stream(first, &[calls, json!({"choices":[],"usage":usage})]);
        } else {
            let mut data = calls;
            data["usage"] = usage;
            reply(first, 200, data);
        }
        let mut second = f.request(path);
        let next = body(&mut second);
        let action = next["messages"][2]["tool_calls"][0]["id"].clone();
        let result = next["messages"][3]["tool_call_id"].clone();
        if streaming {
            stream(
                second,
                &[
                    json!({"choices":[{"index":1,"delta":{"content":"alternate"}}]}),
                    json!({"choices":[{"index":0,"delta":{"content":"on"}},{"index":1,"delta":{"content":"other"}}]}),
                    json!({"choices":[{"index":1,"delta":{"refusal":"ignore"},"finish_reason":"content_filter"},
                    {"index":0,"delta":{"content":"ly"},"finish_reason":"stop"}]}),
                ],
            );
        } else {
            reply(
                second,
                200,
                json!({"choices":[
                    {"index":1,"message":{"content":"alternate"},"finish_reason":"stop"},
                    {"index":0,"message":{"content":"only"},"finish_reason":"stop"}
                ]}),
            );
        }
        let output = success(child);
        let history = fs::read_to_string(session(&f).join("transcript.json")).unwrap();
        let measured = meta(&f);
        assert_eq!(action, "primary");
        assert_eq!(result, action);
        assert_eq!(output, "only\n");
        assert!(!history.contains("alternate"));
        assert!(f.home.path().join("primary").exists());
        assert!(!f.home.path().join("alternate").exists());
        assert_eq!(measured["input_tokens"], 35);
        let mut row = vec![
            u64::from(streaming),
            u64::from(action == "primary"),
            u64::from(f.home.path().join("alternate").exists()),
            measured["bash_calls"].as_u64().unwrap(),
            measured["input_tokens"].as_u64().unwrap(),
            u64::from(history.contains("alternate")),
        ];
        row.extend(output.chars().map(u64::from));
        rows.push(row);
    }
    super::design::observe("primaryChoice.json", &rows);
}

#[test]
fn missing_or_ambiguous_chat_choices_cannot_release_tools() {
    for streaming in [true, false] {
        for indices in [json!([1]), json!([0, 0]), json!([-1]), json!([null, 0])] {
            let f = Fixture::new();
            fs::write(
                f.home.path().join("config.json"),
                json!({
                    "stream":streaming, "stream_max_retries":0,"request_max_retries":0
                })
                .to_string(),
            )
            .unwrap();
            let child = f.task(&[
                "--allow-bash",
                "--provider",
                "openai-chat",
                "--model",
                "local",
                "--max-turns",
                "1",
            ]);
            let calls=indices.as_array().unwrap().iter().enumerate().map(|(n,i)| {
                json!({"index":i, "finish_reason":"tool_calls",(if streaming {"delta"} else {"message"}):{
                    "tool_calls":[{"id":format!("t{n}"),"type":"function","function":{"name":"bash","arguments":r#"{"command":"touch unexpected"}"#}}]
                }})
            }).collect::<Vec<_>>();
            let packet = json!({"choices":calls});
            let req = f.request("/chat/completions");
            if streaming {
                stream(req, &[packet]);
            } else {
                reply(req, 200, packet);
            }
            let out = child.wait_with_output().unwrap();
            assert!(!out.status.success());
            assert!(
                !f.home.path().join("unexpected").exists(),
                "stream={streaming}, indices={indices}"
            );
            assert_eq!(meta(&f)["bash_calls"], 0);
        }
    }
}

#[test]
fn sparse_reasoning_fragments_follow_declared_index_and_type() {
    let f = Fixture::new();
    let child = f.task(&[
        "--allow-bash",
        "--provider",
        "openai-chat",
        "--model",
        "local",
        "--max-turns",
        "2",
    ]);
    let path = "/chat/completions";
    let details = |index: u64, kind: &str, key: &str, fragment: &str| {
        json!({"choices":[{"delta":{"reasoning_details":[
            {"type":kind,"index":index,(key):fragment}
        ]}}]})
    };
    stream(
        f.request(path),
        &[
            details(7, "reasoning.encrypted", "data", "ab"),
            details(0, "reasoning.encrypted", "data", "12"),
            details(7, "reasoning.encrypted", "data", "cd"),
            details(0, "reasoning.encrypted", "data", "34"),
            details(7, "reasoning.text", "text", "other"),
            details(7, "reasoning.text", "text", " part"),
            json!({"choices":[{"delta":{"tool_calls":[{"index":0,"id":"c","function":{"name":"bash","arguments":r#"{"command":"printf hi"}"#}}]},"finish_reason":"tool_calls"}]}),
        ],
    );
    let mut req = f.request(path);
    let actual = body(&mut req)["messages"][2]["reasoning_details"].take();
    reply(
        req,
        200,
        json!({"choices":[{"message":{"content":"ok"},"finish_reason":"stop"}]}),
    );
    assert_eq!(success(child), "ok\n");
    assert_eq!(
        actual,
        json!([
            {"type":"reasoning.encrypted","index":7,"data":"abcd"},
            {"type":"reasoning.encrypted","index":0,"data":"1234"},
            {"type":"reasoning.text","index":7,"text":"other part"}
        ])
    );
}

#[test]
fn responses_refusals_survive_partial_stream_envelopes() {
    let refusal = json!({"type":"message","role":"assistant","content":[{"type":"refusal","refusal":"private decline"}]});
    for event in [
        json!({"type":"response.refusal.delta","delta":"private decline"}),
        json!({"type":"response.refusal.done","refusal":"private decline"}),
        json!({"type":"response.content_part.done","part":{"type":"refusal","refusal":"private decline"}}),
        json!({"type":"response.output_item.done","output_index":0,"item":refusal}),
        Value::Null,
    ] {
        let f = Fixture::new();
        let child = f.task(&["--allow-bash", "--max-turns", "1"]);
        let mut packets = Vec::new();
        let mut final_items = Vec::new();
        if event.is_null() {
            final_items.push(refusal.clone());
        } else {
            packets.push(event);
        }
        packets.push(json!({"type":"response.output_item.done","output_index":0,
            "item":super::bash("touch unexpected")["output"][0]}));
        packets.push(
            json!({"type":"response.completed","response":{"status":"completed",
            "usage":{"input_tokens":51,"output_tokens":3},"output":final_items}}),
        );
        stream(f.request("/responses"), &packets);
        let out = child.wait_with_output().unwrap();
        assert!(!f.home.path().join("unexpected").exists());
        assert!(out.status.success());
        let saved = meta(&f);
        assert_eq!(saved["status"], "stopped_refusal");
        assert_eq!(saved["input_tokens"], 51);
        let history = fs::read_to_string(session(&f).join("transcript.json")).unwrap();
        assert!(!history.contains("private decline") && !history.contains("touch unexpected"));
    }
}
