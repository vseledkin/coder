//! Verify saved runtime options on provider requests and local artifacts.

// Rust guideline compliant 2026-08-12

use super::{Fixture, bash, body, reply, runtime::session, success, text};
use serde_json::{Value, json};
use std::{fs, io::Write, process::Stdio};

// Preserve sub-microdollar limit adjustments in the proof observations.
fn meter(meta: &Value) -> Vec<u64> {
    let nanos = |field: &str| {
        let value = meta[field].as_f64().unwrap();
        assert!(value.is_finite() && value >= 0.0);
        (value * 1_000_000_000.0).round() as u64
    };
    vec![
        meta["model_calls"].as_u64().unwrap(),
        meta["input_tokens"].as_u64().unwrap(),
        meta["cached_tokens"].as_u64().unwrap(),
        meta["output_tokens"].as_u64().unwrap(),
        nanos("cost_usd"),
        nanos("cost_limit_extra_usd"),
        meta["usage_complete"].as_bool().unwrap().into(),
        meta["cost_known"].as_bool().unwrap().into(),
    ]
}

#[test]
fn deployment_and_tool_output_limits_survive_resume_without_cutting_unicode() {
    let mut rows = Vec::new();
    let f = Fixture::new();
    let config = f.home.path().join("config.json");
    fs::write(
        &config,
        json!({"api_base":f.base,"model":"gw-gpt-6-astra","accounts":{"gw-":"team-a"},
        "tool_output_max_chars":5,"status_line":false})
        .to_string(),
    )
    .unwrap();
    for task in ["first", "after resume"] {
        let mut cmd = f.cmd(&["--allow-bash", "-p", task]);
        if task != "first" {
            fs::write(
                &config,
                r#"{"tool_output_max_chars":9,"accounts":{"gw-":"team-b"}}"#,
            )
            .unwrap();
            cmd.arg("-c");
        }
        let child = cmd.spawn().unwrap();
        let mut req = f.request("/responses");
        assert_eq!(body(&mut req)["model"], "gw/gpt-6-astra@team-a");
        let mut run = bash("printf '🎄二三四五六七八九十'");
        run["output"][0]["call_id"] = json!(task);
        reply(req, 200, run);
        let mut req = f.request("/responses");
        let request = body(&mut req);
        assert_eq!(request["model"], "gw/gpt-6-astra@team-a");
        let output = request["input"].as_array().unwrap().last().unwrap()["output"]
            .as_str()
            .unwrap();
        assert!(
            output.starts_with("🎄二\n…[5 chars truncated; full output: "),
            "{output}"
        );
        assert!(output.contains("]…\n八九十\n[exit 0,"), "{output}");
        reply(
            req,
            200,
            json!({"status":"completed","usage":{"input_tokens":50,"output_tokens":4},"output":text("ok")["output"]}),
        );
        success(child);
        let dir = session(&f);
        let saved: Value =
            serde_json::from_slice(&fs::read(dir.join("config.json")).unwrap()).unwrap();
        assert_eq!(saved["model"], "gw-gpt-6-astra");
        assert_eq!(saved["accounts"]["gw-"], "team-a");
        let meta: Value =
            serde_json::from_slice(&fs::read(dir.join(".state/meta.json")).unwrap()).unwrap();
        // The tool request lacked usage. Keep the known call's subtotal
        // while leaving the total unknown, even across resume.
        let subtotal = if task == "first" { 0.0007 } else { 0.0014 };
        assert!(
            (meta["cost_usd"].as_f64().unwrap() - subtotal).abs() < 1e-9,
            "{meta}"
        );
        assert_eq!(meta["cost_known"], false);
        assert_eq!(meta["usage_complete"], false);
        let mut row = meter(&meta);
        // The second call has counts even though the session is incomplete.
        let journal = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
        row.extend(
            journal
                .lines()
                .map(|l| serde_json::from_str::<Value>(l).unwrap())
                .filter(|v| v["type"] == "usage")
                .map(|v| u64::from(v["usage_complete"].as_bool().unwrap())),
        );
        rows.push(row);
        for log in fs::read_dir(dir.join("log/outputs")).unwrap() {
            assert_eq!(
                fs::read_to_string(log.unwrap().path()).unwrap(),
                "$ printf '🎄二三四五六七八九十'\n🎄二三四五六七八九十"
            );
        }
    }
    let report = success(f.cmd(&["stats"]).spawn().unwrap());
    assert!(
        report.contains("$0.001400 known cost · 2 unpriced")
            && report.contains("partial token counts (100 input · 8 output)")
            && !report.contains("% cached"),
        "{report}"
    );
    let blocked = f
        .cmd(&["-c", "--max-cost-usd", "100", "-p", "one more"])
        .output()
        .unwrap();
    assert!(!blocked.status.success());
    assert!(String::from_utf8_lossy(&blocked.stderr).contains("Cannot enforce a cost limit"));
    super::design::observe("partialUsage.json", &rows);
}

#[test]
fn assistant_reasoning_retention_respects_provider_and_saved_choice() {
    for (provider, model, path, answer) in [
        (
            "openai-responses",
            "gpt-6-astra",
            "/responses",
            json!({"status":"completed","output":[
            {"type":"reasoning","encrypted_content":"private-data","summary":[]},
            {"type":"message","role":"assistant","content":[{"type":"output_text","text":"reply"}]}]}),
        ),
        (
            "openai-chat",
            "custom",
            "/chat/completions",
            json!({"choices":[{"finish_reason":"stop","message":
            {"role":"assistant","content":"reply","reasoning_content":"private-data","reasoning_details":[{"text":"private-data"}]}}]}),
        ),
        (
            "anthropic",
            "claude-opus-5-5",
            "/v1/messages",
            json!({"stop_reason":"end_turn","content":[
            {"type":"thinking","thinking":"private-data","signature":"signed"},
            {"type":"redacted_thinking","data":"private-data"},{"type":"text","text":"reply"}]}),
        ),
    ] {
        for keep in [false, true] {
            let f = Fixture::new();
            let config = f.home.path().join("config.json");
            fs::write(
                &config,
                json!({"api_base":f.base,"provider":provider,"model":model,
                "keep_reasoning_items":keep,"send_reasoning":"always"})
                .to_string(),
            )
            .unwrap();
            let child = f.cmd(&["-p", "one"]).spawn().unwrap();
            reply(f.request(path), 200, answer.clone());
            assert_eq!(success(child), "reply\n");
            let dir = session(&f);
            for name in ["transcript.json", ".state/transcript.last_good.json"] {
                let data = fs::read_to_string(dir.join(name)).unwrap();
                assert_eq!(data.contains("private-data"), keep, "{provider} {name}");
                assert!(data.contains("reply"));
            }
            fs::write(&config, json!({"keep_reasoning_items":!keep}).to_string()).unwrap();
            let child = f.cmd(&["-c", "-p", "two"]).spawn().unwrap();
            let mut req = f.request(path);
            let request = body(&mut req).to_string();
            assert!(request.contains("reply"));
            if !keep {
                assert!(!request.contains("private-data"), "{provider}");
            }
            reply(req, 200, answer.clone());
            success(child);
            assert_eq!(
                fs::read_to_string(dir.join("transcript.json"))
                    .unwrap()
                    .contains("private-data"),
                keep
            );
        }
    }
}

#[test]
fn attachment_limit_is_inclusive_and_applies_to_pasted_prose() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        json!({"image_max_bytes":8,"api_base":f.base}).to_string(),
    )
    .unwrap();
    fs::write(f.home.path().join("ok.png"), b"\x89PNG\r\n\x1a\n").unwrap();
    fs::write(f.home.path().join("large.png"), b"\x89PNG\r\n\x1a\nx").unwrap();
    let mut p = f.cmd(&[]).stdin(Stdio::piped()).spawn().unwrap();
    let mut stdin = p.stdin.take().unwrap();
    writeln!(stdin, "inspect ok.png and large.png").unwrap();
    let mut req = f.request("/responses");
    let request = body(&mut req);
    let parts = request["input"][0]["content"].as_array().unwrap();
    assert_eq!(parts.len(), 2);
    assert_eq!(parts[1]["image_url"], "data:image/png;base64,iVBORw0KGgo=");
    reply(req, 200, text("ok"));
    writeln!(stdin, "/quit").unwrap();
    let result = p.wait_with_output().unwrap();
    assert!(result.status.success());
    assert!(String::from_utf8_lossy(&result.stderr).contains("large.png"));
    assert_eq!(fs::read_dir(session(&f).join("images")).unwrap().count(), 1);
}

#[test]
fn structured_replies_display_only_assistant_text_and_filter_connection_ids_on_replay() {
    for (provider, endpoint, response) in [
        (
            "openai-chat",
            "/chat/completions",
            json!({"choices":[{"finish_reason":"stop","message":{
            "role":"assistant","content":[{"type":"text","text":"one "},
                {"type":"annotation","text":"private metadata"},{"type":"output_text","text":"two"}]}}]}),
        ),
        (
            "openai-responses",
            "/responses",
            json!({"status":"completed","output":[
            {"type":"message","role":"user","id":"previous-user","content":[{"type":"input_text","text":"request update"}]},
            {"type":"message","role":"assistant","id":"previous-answer","content":[
                {"type":"text","text":"one "},{"type":"annotation","text":"private metadata"},{"type":"output_text","text":"two"}]}]}),
        ),
    ] {
        let f = Fixture::new();
        let p = f.task(&["--provider", provider, "--model", "test-model"]);
        let mut req = f.request(endpoint);
        assert_eq!(body(&mut req)["tools"], json!([]));
        reply(req, 200, response.clone());
        assert_eq!(success(p), "one two\n");
        let local = fs::read_to_string(session(&f).join("transcript.json")).unwrap();
        if provider == "openai-responses" {
            assert!(local.contains("previous-answer") && local.contains("request update"));
        }
        let p = f.cmd(&["-c", "-p", "next"]).spawn().unwrap();
        let mut req = f.request(endpoint);
        let wire = body(&mut req).to_string();
        assert!(
            wire.contains("two")
                && !wire.contains("previous-answer")
                && !wire.contains("previous-user")
        );
        reply(req, 200, response);
        assert_eq!(success(p), "one two\n");
    }
}

#[test]
fn session_totals_follow_model_prices_and_limits_keep_higher_quotes_after_resume() {
    let mut rows = Vec::new();
    for (reported, cap) in [(0.04, "0.03"), (0.001, "0.014")] {
        let f = Fixture::new();
        let child = f.task(&["--model", "gpt-6-astra", "--json"]);
        let mut response = text("done");
        response["usage"] = json!({"input_tokens":1000,"output_tokens":100,"cost_usd":reported});
        reply(f.request("/responses"), 200, response);
        let output = success(child);
        let events: Vec<Value> = output
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        let usage = events
            .iter()
            .find(|event| event["type"] == "usage")
            .unwrap();
        assert_eq!(usage["cost_usd"], 0.015);
        assert_eq!(usage["provider_cost_usd"], reported);
        assert_eq!(events.last().unwrap()["usage"]["cost_usd"], 0.015);
        let meta: Value =
            serde_json::from_slice(&fs::read(session(&f).join(".state/meta.json")).unwrap())
                .unwrap();
        assert_eq!(meta["cost_usd"], 0.015);
        assert!(
            (meta["cost_limit_extra_usd"].as_f64().unwrap() - (reported - 0.015_f64).max(0.)).abs()
                < 1e-12
        );
        let report = success(f.cmd(&["stats", "--by-model"]).spawn().unwrap());
        assert!(report.contains("$0.015000 known cost"), "{report}");
        assert_resume_stops_at_limit(&f, cap);
        let mut row = meter(&meta);
        row.push((usage["provider_cost_usd"].as_f64().unwrap() * 1_000_000_000.).round() as u64);
        rows.push(row);
    }
    super::design::observe("usageQuotes.json", &rows);
}

#[test]
fn rounding_a_sub_microdollar_request_to_zero_does_not_disable_the_cap() {
    let f = Fixture::new();
    let child = f.task(&["--model", "gpt-6-luna"]);
    let mut response = text("small call");
    response["usage"] = json!({"input_tokens":3,"output_tokens":0});
    reply(f.request("/responses"), 200, response);
    success(child);
    let meta: Value =
        serde_json::from_slice(&fs::read(session(&f).join(".state/meta.json")).unwrap()).unwrap();
    assert_eq!(meta["cost_usd"], 0.0);
    assert!(meta["cost_limit_extra_usd"].as_f64().unwrap() > 0.0000002);
    assert_resume_stops_at_limit(&f, "0.0000002");
    super::design::observe("roundedUsage.json", &[meter(&meta)]);
}

fn assert_resume_stops_at_limit(f: &Fixture, cap: &str) {
    let dir = session(f);
    let journal = dir.join("log/journal.jsonl");
    let log = fs::read(&journal).unwrap();
    let before =
        ["messages.json", "transcript.json"].map(|name| (name, fs::read(dir.join(name)).unwrap()));
    let result = f
        .cmd(&[
            "-c",
            "-p",
            "continue",
            "--max-cost-usd",
            cap,
            "--timeout-s",
            "3",
        ])
        .output()
        .unwrap();
    assert!(!result.status.success());
    assert!(String::from_utf8_lossy(&result.stderr).contains("cost limit"));
    assert!(f.server.try_recv().unwrap().is_none());
    // Reopening records one session event. No user prompt or model attempt
    // may be recorded for the blocked submission.
    let after = fs::read(journal).unwrap();
    let resumed: Value =
        serde_json::from_slice(after.strip_prefix(log.as_slice()).unwrap()).unwrap();
    assert_eq!(resumed["kind"], "session");
    assert_eq!(resumed["resumed"], true);
    for (name, original) in before {
        assert_eq!(
            fs::read(dir.join(name)).unwrap(),
            original,
            "{name} changed on a blocked submission"
        );
    }
}

/// Encode the actual model and effort from either a Responses request or
/// a session file. Reject unexpected values instead of treating them as defaults.
fn observed_options(data: &Value) -> [u64; 2] {
    let model = match data["model"].as_str() {
        Some("gpt-6.3-astra") => 0,
        Some("gpt-6-astra") => 1,
        other => panic!("unexpected model {other:?}"),
    };
    let effort = match data["reasoning"]["effort"]
        .as_str()
        .or_else(|| data["reasoning_effort"].as_str())
    {
        Some("high") => 0,
        Some("low") => 1,
        other => panic!("unexpected effort {other:?}"),
    };
    [model, effort]
}

#[test]
fn resumed_preferences_are_scoped_to_the_invocation() {
    let mut rows = vec![];
    for interactive in [false, true] {
        for model in [false, true] {
            for effort in [false, true] {
                let f = Fixture::new();
                let file = f.home.path().join("config.json");
                let config = json!({"api_base":f.base,"model":"gpt-6.3-astra","reasoning_effort":"high","session_titles":"off"});
                fs::write(&file, config.to_string()).unwrap();
                let answer = || {
                    let mut req = f.request("/responses");
                    let actual = observed_options(&body(&mut req));
                    reply(req, 200, text("done"));
                    actual
                };
                let seed = f.cmd(&["-p", "original"]).spawn().unwrap();
                assert_eq!(answer(), [0, 0]);
                success(seed);
                let saved = session(&f).join("config.json");
                let before = fs::read(&saved).unwrap();
                let mut args = vec!["-c"];
                if model {
                    args.extend(["--model", "gpt-6-astra"]);
                }
                if effort {
                    args.extend(["--effort", "low"]);
                }
                if interactive {
                    args.push("--plain");
                } else {
                    args.extend(["-p", "temporary"]);
                }
                let mut child = f.cmd(&args).stdin(Stdio::piped()).spawn().unwrap();
                if interactive {
                    writeln!(child.stdin.take().unwrap(), "temporary\nfollow up\n/quit").unwrap();
                }
                let current = answer();
                if interactive {
                    assert_eq!(answer(), current);
                }
                success(child);
                let after = fs::read(&saved).unwrap();
                let disk = observed_options(&serde_json::from_slice(&after).unwrap());
                let next = f.cmd(&["--resume", "-p", "next run"]).spawn().unwrap();
                let resumed = answer();
                success(next);
                assert_eq!(current, [u64::from(model), u64::from(effort)]);
                assert_eq!(disk, [0, 0]);
                assert_eq!(resumed, [0, 0]);
                assert_eq!(before, after);
                assert_eq!(f.read("config.json"), config);
                let mut row = vec![interactive.into(), model.into(), effort.into()];
                row.extend(current);
                row.extend(disk);
                row.extend(resumed);
                rows.push(row);
            }
        }
    }
    super::design::observe("preferences.json", &rows);
}

#[test]
fn slash_commands_save_only_the_selected_preference_during_an_override() {
    let mut rows = vec![];
    for (flags, command, expected, limit) in [
        (["--model", "gpt-6-astra"], "/effort low", [0, 1], 121),
        (["--effort", "low"], "/model gpt-6-astra", [1, 0], 42),
    ] {
        let f = Fixture::new();
        let mut config = json!({"api_base":f.base,"model":"gpt-6.3-astra",
            "reasoning_effort":"high","session_titles":"off","max_output_tokens":121});
        if flags[0] == "--model" {
            config["model_options"] = json!({"gpt-6-astra":{"max_output_tokens":42}});
        } else {
            config["max_output_tokens"] = json!(42);
        }
        fs::write(f.home.path().join("config.json"), config.to_string()).unwrap();
        let seed = f.cmd(&["-p", "original"]).spawn().unwrap();
        reply(f.request("/responses"), 200, text("ok"));
        success(seed);
        let mut child = f
            .cmd(&["-c", "--plain"])
            .args(flags)
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        writeln!(child.stdin.take().unwrap(), "{command}\nhello\n/quit").unwrap();
        let mut req = f.request("/responses");
        let sent = body(&mut req);
        assert_eq!(observed_options(&sent), [1, 1]);
        assert_eq!(sent["max_output_tokens"], 42);
        reply(req, 200, text("ok"));
        success(child);
        let saved: Value =
            serde_json::from_slice(&fs::read(session(&f).join("config.json")).unwrap()).unwrap();
        assert_eq!(observed_options(&saved), expected);
        assert_eq!(observed_options(&f.read("config.json")), expected);
        assert_eq!(saved["max_output_tokens"], limit);
        let mut row = observed_options(&sent).to_vec();
        row.extend(observed_options(&saved));
        rows.push(row);
    }
    super::design::observe("choices.json", &rows);
}

#[test]
fn idle_terminal_keeps_launch_options_when_another_process_adds_a_turn() {
    use super::terminal::Terminal;
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        json!({"api_base":f.base,"model":"gpt-6.3-astra",
        "reasoning_effort":"high","session_titles":"off"})
        .to_string(),
    )
    .unwrap();
    let seed = f.cmd(&["-p", "original"]).spawn().unwrap();
    reply(f.request("/responses"), 200, text("original response"));
    success(seed);
    let dir = session(&f);
    let id = dir.file_name().unwrap().to_str().unwrap();
    let mut t = Terminal::open(
        &f,
        &["--resume", id, "--model", "gpt-6-astra", "--effort", "low"],
    );
    t.wait("original response");
    t.wait("shortcuts");
    let other = f.cmd(&["-c", "-p", "another process"]).spawn().unwrap();
    let mut req = f.request("/responses");
    assert_eq!(observed_options(&body(&mut req)), [0, 0]);
    reply(req, 200, text("other answer"));
    success(other);
    t.send("my next turn\r");
    let mut req = f.request("/responses");
    let sent = body(&mut req);
    assert!(sent["input"].to_string().contains("other answer"));
    assert_eq!(observed_options(&sent), [1, 1]);
    reply(req, 200, text("my answer"));
    t.wait("my answer");
    t.finish();
    let saved: Value = serde_json::from_slice(&fs::read(dir.join("config.json")).unwrap()).unwrap();
    assert_eq!(observed_options(&saved), [0, 0]);
    super::design::observe(
        "refresh.json",
        &[
            observed_options(&sent).to_vec(),
            observed_options(&saved).to_vec(),
        ],
    );
}

#[test]
fn rejected_temporary_model_leaves_the_session_resumable() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        json!({"api_base":f.base,"model":"gpt-6.3-astra",
        "reasoning_effort":"high","session_titles":"off"})
        .to_string(),
    )
    .unwrap();
    let seed = f.cmd(&["-p", "original"]).spawn().unwrap();
    reply(f.request("/responses"), 200, text("original response"));
    success(seed);
    let saved = session(&f).join("config.json");
    let before = fs::read(&saved).unwrap();
    let failed = f
        .cmd(&[
            "-c",
            "--model",
            "gpt-6-astra",
            "--effort",
            "low",
            "-p",
            "temporary",
        ])
        .spawn()
        .unwrap();
    let mut req = f.request("/responses");
    assert_eq!(observed_options(&body(&mut req)), [1, 1]);
    assert_eq!(fs::read(&saved).unwrap(), before);
    reply(
        req,
        400,
        json!({"error":{"message":"Model unavailable","code":"model_not_found"}}),
    );
    assert!(!failed.wait_with_output().unwrap().status.success());
    assert_eq!(fs::read(&saved).unwrap(), before);
    let next = f.cmd(&["-c", "-p", "retry"]).spawn().unwrap();
    let mut req = f.request("/responses");
    assert_eq!(observed_options(&body(&mut req)), [0, 0]);
    reply(req, 200, text("ok"));
    success(next);
}

#[test]
fn fork_copies_saved_preferences_and_new_applies_the_launch_flags() {
    let mut rows = vec![];
    for fresh in [false, true] {
        for populated in [false, true] {
            for flags in [false, true] {
                let f = Fixture::new();
                fs::write(f.home.path().join("config.json"), json!({"api_base":f.base,
                    "model":"gpt-6.3-astra","reasoning_effort":"high","session_titles":"off",
                    "max_output_tokens":121,"model_options":{"gpt-6-astra":{"max_output_tokens":42}}}).to_string()).unwrap();
                let mut seed = f.cmd(&["--plain"]).stdin(Stdio::piped()).spawn().unwrap();
                let mut input = seed.stdin.take().unwrap();
                if populated {
                    writeln!(input, "remember the orange tree").unwrap();
                    reply(f.request("/responses"), 200, text("source reply"));
                }
                writeln!(input, "/quit").unwrap();
                drop(input);
                success(seed);
                let source = session(&f);
                let id = source.file_name().unwrap().to_str().unwrap();
                let before = fs::read(source.join("config.json")).unwrap();
                let transcript = fs::read(source.join("transcript.json")).unwrap();
                let mut cmd = f.cmd(&["--plain", "--resume", id]);
                if flags {
                    cmd.args(["--model", "gpt-6-astra", "--effort", "low"]);
                }
                let mut child = cmd.stdin(Stdio::piped()).spawn().unwrap();
                let command = match (fresh, flags) {
                    (false, false) => "/fork",
                    (false, true) => "/branch",
                    (true, false) => "/new",
                    (true, true) => "/clear",
                };
                writeln!(
                    child.stdin.take().unwrap(),
                    "{command}\nfollow up here\n/quit"
                )
                .unwrap();
                let mut req = f.request("/responses");
                let sent = body(&mut req);
                reply(req, 200, text("destination reply"));
                let output = success(child);
                let others = fs::read_dir(source.parent().unwrap())
                    .unwrap()
                    .map(|e| e.unwrap().path())
                    .filter(|p| p != &source)
                    .collect::<Vec<_>>();
                assert_eq!(
                    others.len(),
                    usize::from(fresh || populated),
                    "{command} {populated}"
                );
                let target = others.first().unwrap_or(&source);
                if target == &source {
                    assert!(output.contains("Nothing to fork yet"), "{output}");
                } else {
                    assert_eq!(
                        fs::read(source.join("transcript.json")).unwrap(),
                        transcript
                    );
                }
                assert_eq!(fs::read(source.join("config.json")).unwrap(), before);
                let saved: Value =
                    serde_json::from_slice(&fs::read(target.join("config.json")).unwrap()).unwrap();
                let history = sent["input"]
                    .to_string()
                    .contains("remember the orange tree");
                let active = observed_options(&sent);
                let disk = observed_options(&saved);
                let temporary = flags && (fresh || !populated);
                assert_eq!(active, [u64::from(temporary); 2]);
                assert_eq!(disk, [u64::from(fresh && flags); 2]);
                assert_eq!(sent["max_output_tokens"], if temporary { 42 } else { 121 });
                assert_eq!(
                    saved["max_output_tokens"],
                    if fresh && flags { 42 } else { 121 }
                );
                assert_eq!(history, populated && !fresh);
                let mut row = vec![
                    fresh.into(),
                    populated.into(),
                    flags.into(),
                    (target != &source).into(),
                    history.into(),
                ];
                row.extend(active);
                row.extend(disk);
                rows.push(row);
            }
        }
    }
    super::design::observe("branch.json", &rows);
}

#[test]
fn usage_reports_distinguish_missing_values_from_zero() {
    let mut rows = Vec::new();
    for (index, usage) in [
        json!({"input_tokens":0,"output_tokens":0,"cost_usd":0}),
        json!({"cost_usd":0.42}),
        json!({"input_tokens":8,"output_tokens":2}),
        json!({"input_tokens":8}),
        json!({}),
    ]
    .into_iter()
    .enumerate()
    {
        let f = Fixture::new();
        let child = f.task(&["--model", "unpriced-local"]);
        let mut response = text("ok");
        response["usage"] = usage;
        reply(f.request("/responses"), 200, response);
        success(child);
        let dir = session(&f);
        let id = dir.file_name().unwrap().to_str().unwrap();
        let journal = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
        let call = journal
            .lines()
            .map(|l| serde_json::from_str::<Value>(l).unwrap())
            .find(|v| v["type"] == "usage")
            .unwrap();
        let mut row = vec![
            index as u64,
            call["usage_complete"].as_bool().unwrap().into(),
            call["cost_known"].as_bool().unwrap().into(),
        ];
        row.extend(usage_views(&f, id));
        rows.push(row);
    }
    super::design::observe("usageReports.json", &rows);
}

// Read exports and statistics before resuming, so a save on exit cannot repair
// the data that those two independent readers were meant to check.
fn usage_views(f: &Fixture, id: &str) -> Vec<u64> {
    let mut row = Vec::new();
    let classify = |line: &str, known: &str, unknown: &str| {
        assert_ne!(line.contains(known), line.contains(unknown), "{line}");
        u64::from(line.contains(known))
    };
    for format in [vec![], vec!["--html"]] {
        let export = success(
            f.cmd(&["sessions", "export", id])
                .args(format)
                .spawn()
                .unwrap(),
        );
        let line = export
            .lines()
            .find(|l| l.contains("tool calls ·"))
            .unwrap_or_else(|| panic!("{export}"));
        row.push(classify(line, " · output ", "total tokens unknown"));
        row.push(classify(line, "$", "cost unknown"));
    }
    let stats = success(f.cmd(&["stats"]).spawn().unwrap());
    row.push(classify(&stats, " cached", "partial token counts"));
    row.push(classify(&stats, "0 unpriced", "1 unpriced"));
    let mut child = f
        .cmd(&["-c", "--plain"])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    writeln!(child.stdin.take().unwrap(), "/status\n/usage\n/quit").unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let display = format!(
        "{}\n{}",
        String::from_utf8(out.stdout).unwrap(),
        String::from_utf8(out.stderr).unwrap()
    );
    for prefix in ["Tokens  ", "This session:", "Session saved"] {
        let line = display
            .lines()
            .find(|l| l.contains(prefix))
            .unwrap_or_else(|| panic!("{display}"));
        row.push(classify(line, " · out ", "total tokens unknown"));
        row.push(classify(line, "$", "cost unknown"));
    }
    row
}

#[test]
fn saved_usage_validates_legacy_and_damaged_totals() {
    let f = Fixture::new();
    let child = f.task(&["--model", "gpt-6-astra"]);
    reply(f.request("/responses"), 200, text("ok"));
    success(child);
    let dir = session(&f);
    let id = dir.file_name().unwrap().to_str().unwrap();
    fs::write(dir.join("log/journal.jsonl"), "").unwrap();
    let path = dir.join(".state/meta.json");
    let mut base: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    for key in ["cost_known", "usage_complete", "cost_limit_extra_usd"] {
        base.as_object_mut().unwrap().remove(key);
    }
    base["cost_usd"] = json!(0.42);
    let mut rows = Vec::new();
    for (index, (key, value)) in [
        ("cost_usd", Some(json!(0.42))),
        ("cost_known", Some(json!("true"))),
        ("cost_usd", Some(json!(-1))),
        ("cost_limit_extra_usd", Some(json!(-1))),
        ("usage_complete", Some(json!("true"))),
        ("input_tokens", Some(Value::Null)),
        ("output_tokens", Some(json!(-1))),
        ("input_tokens", None),
        ("cost_usd", None),
    ]
    .into_iter()
    .enumerate()
    {
        let mut meta = base.clone();
        if let Some(value) = value {
            meta[key] = value;
        } else {
            meta.as_object_mut().unwrap().remove(key);
        }
        fs::write(&path, meta.to_string()).unwrap();
        let mut row = vec![index as u64];
        row.extend(usage_views(&f, id));
        rows.push(row);
    }
    super::design::observe("savedUsage.json", &rows);
}

#[test]
fn parallel_tool_images_follow_all_results_across_gateway_switches() {
    let f = Fixture::new();
    let cfg = json!({
        "gateway":{"api_base":f.base,"api_key_env":"TEAM_KEY","anthropic_api_base":f.base},
        "model":"gw-gpt-6-astra","session_titles":"off"
    });
    fs::write(f.home.path().join("config.json"), cfg.to_string()).unwrap();
    let start = |args: &[&str]| f.cmd(args).env("TEAM_KEY", "fake").spawn().unwrap();
    let child = start(&["-p", "first"]);
    reply(f.request("/responses"), 200, text("done"));
    success(child);
    let dir = session(&f);
    let path = dir.join("transcript.json");
    let mut transcript: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    let url = "data:image/png;base64,iVBORw0KGgo=";
    transcript["items"].as_array_mut().unwrap().extend([
        json!({"type":"function_call","call_id":"a","name":"bash","arguments":"{}"}),
        json!({"type":"message","role":"assistant","content":[{"type":"output_text","text":"checking"}]}),
        json!({"type":"function_call","call_id":"b","name":"bash","arguments":"{}"}),
        json!({"type":"function_call_output","call_id":"a","output":[
            {"type":"input_text","text":"chart"},{"type":"input_image","image_url":url,"detail":"high"}
        ]}),
        json!({"type":"function_call_output","call_id":"b","output":"table"}),
    ]);
    fs::write(&path, transcript.to_string()).unwrap();
    let child = start(&["-c", "--model", "gw-gemini-3-pro", "-p", "second"]);
    let mut req = f.request("/chat/completions");
    let chat = body(&mut req);
    reply(
        req,
        200,
        json!({"choices":[{"message":{"role":"assistant","content":"ok"},"finish_reason":"stop"}]}),
    );
    success(child);
    let sent = chat["messages"].as_array().unwrap();
    let first = sent.iter().position(|m| m["role"] == "tool").unwrap();
    let batch = &sent[first - 1];
    assert_eq!(batch["tool_calls"][0]["id"], "a");
    assert_eq!(batch["tool_calls"][1]["id"], "b");
    assert!(batch["content"].as_str().unwrap().contains("checking"));
    assert_eq!(sent[first]["tool_call_id"], "a");
    assert_eq!(sent[first]["content"], "chart");
    assert_eq!(sent[first + 1]["tool_call_id"], "b");
    assert_eq!(sent[first + 1]["content"], "table");
    assert_eq!(sent[first + 2]["role"], "user");
    assert_eq!(sent[first + 2]["content"][0]["image_url"]["url"], url);
    assert_eq!(sent[first + 2]["content"][0]["image_url"]["detail"], "high");

    // A transcript editor can put the image directly in a Chat tool result.
    // Send it after both results but retain the original editable blocks.
    let mut edited: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    let items = edited["items"].as_array_mut().unwrap();
    let slot = items.iter().position(|m| m["role"] == "tool").unwrap();
    let image = items[slot + 2]["content"][0].take();
    items[slot + 2]["content"] = json!("edited");
    let result = json!([{"type":"text","text":"chart"},image]);
    items[slot]["content"] = result.clone();
    fs::write(&path, edited.to_string()).unwrap();
    let child = start(&["-c", "-p", "third"]);
    let mut req = f.request("/chat/completions");
    let replay = body(&mut req);
    reply(
        req,
        200,
        json!({"choices":[{"message":{"role":"assistant","content":"ok"},"finish_reason":"stop"}]}),
    );
    success(child);
    let replay = replay["messages"].as_array().unwrap();
    assert_eq!(replay.iter().filter(|m| m["role"] == "tool").count(), 2);
    assert_eq!(&replay[first..first + 3], &sent[first..first + 3]);
    let saved: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    assert_eq!(saved["items"][slot]["content"], result);
    let positions: Value =
        serde_json::from_slice(&fs::read(dir.join("messages.json")).unwrap()).unwrap();
    for msg in positions.as_array().unwrap() {
        let item = &saved["items"][msg["items"].as_u64().unwrap() as usize];
        assert!(
            item["content"]
                .to_string()
                .contains(msg["text"].as_str().unwrap())
        );
    }
}
