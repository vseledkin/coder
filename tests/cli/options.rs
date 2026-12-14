//! Verify saved runtime options on provider requests and local artifacts.

// Rust guideline compliant 2026-08-12

use super::{Fixture, bash, body, reply, runtime::session, success, text};
use serde_json::{Value, json};
use std::{fs, io::Write, process::Stdio};

#[test]
fn deployment_and_tool_output_limits_survive_resume_without_cutting_unicode() {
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
        for log in fs::read_dir(dir.join("log/outputs")).unwrap() {
            assert_eq!(
                fs::read_to_string(log.unwrap().path()).unwrap(),
                "$ printf '🎄二三四五六七八九十'\n🎄二三四五六七八九十"
            );
        }
    }
    let report = success(f.cmd(&["stats"]).spawn().unwrap());
    assert!(
        report.contains("$0.001400 known cost · 2 unpriced"),
        "{report}"
    );
    let blocked = f
        .cmd(&["-c", "--max-cost-usd", "100", "-p", "one more"])
        .output()
        .unwrap();
    assert!(!blocked.status.success());
    assert!(String::from_utf8_lossy(&blocked.stderr).contains("Cannot enforce a cost limit"));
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
    }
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
}

fn assert_resume_stops_at_limit(f: &Fixture, cap: &str) {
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
}
