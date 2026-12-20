//! Check provider summary boundaries, session replay and human-readable cost labels.

// Rust guideline compliant 2026-08-12

use super::{runtime::session, terminal::Terminal, *};

fn send_steps(req: Request) {
    let events = [
        json!({"type":"response.reasoning_summary_part.added"}),
        json!({"type":"response.reasoning_summary_text.delta","delta":"**Explor"}),
        json!({"type":"response.reasoning_summary_text.delta","delta":"ing the project**\n\nFirst paragraph."}),
        json!({"type":"response.reasoning_summary_part.done"}),
        json!({"type":"response.reasoning_summary_part.added"}),
        json!({"type":"response.reasoning_summary_text.delta","delta":"Checking tests.\nSecond paragraph."}),
        json!({"type":"response.reasoning_summary_part.done"}),
        json!({"type":"response.reasoning_summary_part.added"}),
        json!({"type":"response.reasoning_summary_text.delta","delta":"界".repeat(100)}),
        json!({"type":"response.reasoning_summary_text.delta","delta":"KEEP THIS ENDING\nLast paragraph."}),
        // Some gateways only include the final response envelope.
        json!({"type":"response.completed","response":text("All done")}),
    ];
    let payload = events.map(|e| format!("data: {e}\n\n")).join("");
    req.respond(
        Response::from_string(payload)
            .with_header(Header::from_bytes("Content-Type", "text/event-stream").unwrap()),
    )
    .unwrap();
}

#[test]
fn print_keeps_step_titles_on_stderr_and_replays_the_original_bodies() {
    let f = Fixture::new();
    let child = f.task(&[]);
    send_steps(f.request("/responses"));
    let out = child.wait_with_output().unwrap();
    let stderr = String::from_utf8(out.stderr).unwrap();
    assert!(out.status.success(), "{stderr}");
    assert_eq!(out.stdout, b"All done\n");
    assert!(
        stderr.contains("◇ Explored the project") && stderr.contains("◇ Checked tests."),
        "{stderr}"
    );
    assert!(!stderr.contains("paragraph") && !stderr.contains("**"));
    let journal = fs::read_to_string(session(&f).join("log/journal.jsonl")).unwrap();
    let saved: Vec<Value> = journal
        .lines()
        .map(|l| serde_json::from_str::<Value>(l).unwrap())
        .filter(|v| v["kind"] == "reasoning")
        .collect();
    assert_eq!(saved.len(), 3);
    assert_eq!(
        saved[0]["text"],
        "**Exploring the project**\n\nFirst paragraph."
    );
    assert_eq!(saved[1]["text"], "Checking tests.\nSecond paragraph.");
    fs::write(
        f.home.path().join("config.json"),
        r#"{"show_thinking":"full","session_titles":"off"}"#,
    )
    .unwrap();
    let dir = session(&f);
    let id = dir.file_name().unwrap().to_str().unwrap();
    let mut term = Terminal::sized(&f, &["--resume", id], 28, 110);
    term.wait(" ├─ ◇ Explored the project");
    term.wait(" │  First paragraph.");
    term.wait(" ├─ ◇ Checked tests.");
    term.wait(" │  Second paragraph.");
    term.wait(" │  Last paragraph.");
    let replay = term.visible();
    let title = replay
        .split_once(" ├─ ◇ 界")
        .unwrap()
        .1
        .split_once("\n │  Last paragraph.")
        .unwrap()
        .0;
    assert_eq!(
        format!("界{}", title.replace("\n │  ", "")),
        saved[2]["text"].as_str().unwrap().lines().next().unwrap()
    );
    term.wait("All done");
    term.finish();

    let mut plain = f
        .cmd(&["--plain", "-c"])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    writeln!(plain.stdin.take().unwrap(), "continue\n/quit").unwrap();
    send_steps(f.request("/responses"));
    let out = plain.wait_with_output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let display = String::from_utf8(out.stderr).unwrap();
    let saved = saved[2]["text"].as_str().unwrap();
    let rows: Vec<_> = [&*stderr, saved, &display]
        .into_iter()
        .enumerate()
        .map(|(i, line)| {
            vec![
                i as u64,
                line.matches('界').count() as u64,
                line.matches("KEEP THIS ENDING").count() as u64,
                line.matches("Last paragraph.").count() as u64,
            ]
        })
        .collect();
    super::design::observe("summaryText.json", &rows);
}

#[test]
fn a_cancelled_step_keeps_the_active_title_without_claiming_completion() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        r#"{"show_thinking":"full","session_titles":"off"}"#,
    )
    .unwrap();
    let mut term = Terminal::sized(&f, &["--api-base", &f.base], 24, 110);
    term.wait("Ask anything");
    term.send("start\r");
    let mut req = f.request("/responses");
    body(&mut req);
    let mut stream = req.into_writer();
    let event = json!({"type":"response.reasoning_summary_text.delta","delta":"**Checking the server**\n\nStill running."});
    let chunk = format!("data: {event}\n\n");
    write!(stream,"HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nTransfer-Encoding: chunked\r\n\r\n{:x}\r\n{chunk}\r\n",chunk.len()).unwrap();
    stream.flush().unwrap();
    term.wait_for("Checking the server", "Still running.");
    term.send("later\r");
    term.wait("later");
    term.send("\x1b");
    term.wait(" ╰─ × Interrupted");
    term.wait_for(" ├─ ◇ Checking the server", "Checked the server");
    term.wait(" │  Still running.");
    term.wait(" ├─ Not sent · 1 back in the input");
    assert_eq!(term.visible().matches("Interrupted").count(), 1);
    term.wait("› later");
    term.send("\x15");
    term.wait("Ask anything");
    drop(stream);
    term.finish();
}

#[test]
fn plan_costs_use_api_equivalent_labels_across_status_usage_resume_and_export() {
    for plan in [true, false] {
        let f = Fixture::new();
        f.seed(4102444800);
        let mode = if plan { "chatgpt" } else { "none" };
        fs::write(
            f.home.path().join("config.json"),
            json!({"api_base":f.base,"session_titles":"off","auth":mode}).to_string(),
        )
        .unwrap();
        let mut term = Terminal::sized(&f, &["--auth", mode], 30, 126);
        term.wait("Ask anything");
        term.send("check usage\r");
        let req = f.request("/responses");
        assert_eq!(header(&req, "Authorization").is_some(), plan);
        let mut answer = text("usage confirmed");
        answer["usage"] = json!({"input_tokens":1000,"output_tokens":50,"cost_usd":0.42});
        reply(req, 200, answer);
        term.wait("usage confirmed");
        term.wait("shortcuts");
        let expected = if plan {
            "≈$0.42 at API prices"
        } else {
            "· $0.42"
        };
        term.send("/status\r");
        term.wait(expected);
        term.finish();
        let mut resumed = Terminal::sized(&f, &["-c"], 30, 126);
        resumed.wait("usage confirmed");
        resumed.send("/usage\r");
        resumed.wait(expected);
        let display = resumed.finish();
        assert_eq!(display.contains("at API prices"), plan);
        let dir = session(&f);
        let md = success(
            f.cmd(&[
                "sessions",
                "export",
                dir.file_name().unwrap().to_str().unwrap(),
            ])
            .spawn()
            .unwrap(),
        );
        assert!(md.contains(expected), "{md}");
        assert_eq!(md.contains("at API prices"), plan);
        // Switching credentials later must not reclassify a previous charge.
        let path = dir.join(".state/meta.json");
        let mut meta: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        meta["auth"] = json!(if plan { "none" } else { "chatgpt" });
        fs::write(path, meta.to_string()).unwrap();
        let report = success(f.cmd(&["stats", "--by-model"]).spawn().unwrap());
        assert_eq!(
            report.contains("≈$0.420000 at API prices"),
            plan,
            "{report}"
        );
        assert_eq!(report.contains("$0.420000 known cost"), !plan, "{report}");
    }
}

#[test]
fn interactive_summary_requests_survive_print_mode_and_respect_null() {
    for (provider, model, path) in [
        ("openai-responses", "gpt-6.3-astra", "/responses"),
        ("anthropic", "claude-opus-5-5", "/v1/messages"),
    ] {
        let f = Fixture::new();
        let root = f.home.path().join("config.json");
        fs::write(
            &root,
            json!({"api_base":f.base,"provider":provider,"model":model,
            "session_titles":"off","show_thinking":"off"})
            .to_string(),
        )
        .unwrap();
        let answer = |enabled: bool| {
            let mut req = f.request(path);
            let sent = body(&mut req);
            let response = if provider == "anthropic" {
                assert_eq!(
                    sent["thinking"]["display"].as_str(),
                    enabled.then_some("summarized")
                );
                json!({"stop_reason":"end_turn","content":[{"type":"text","text":"done"}]})
            } else {
                assert_eq!(
                    sent["reasoning"]["summary"].as_str(),
                    enabled.then_some("auto")
                );
                text("done")
            };
            reply(req, 200, response);
        };
        let mut child = f.cmd(&["--plain"]).stdin(Stdio::piped()).spawn().unwrap();
        writeln!(child.stdin.take().unwrap(), "first\n/quit").unwrap();
        answer(true);
        success(child);
        let cfg = session(&f).join("config.json");
        let mut saved: Value = serde_json::from_slice(&fs::read(&cfg).unwrap()).unwrap();
        assert_eq!(saved["reasoning_summary"], "auto");
        let child = f.cmd(&["-c", "-p", "second"]).spawn().unwrap();
        answer(true);
        success(child);
        saved["reasoning_summary"] = Value::Null;
        fs::write(&cfg, saved.to_string()).unwrap();
        let mut t = Terminal::sized(&f, &["-c"], 28, 114);
        t.wait("shortcuts");
        t.send("third\r");
        answer(false);
        t.wait("shortcuts");
        t.finish();
    }
}

#[test]
fn queued_hints_use_typed_words_without_shell_or_skill_expansion() {
    let f = Fixture::new();
    let root = f.home.path();
    fs::create_dir(root.join("commands")).unwrap();
    fs::write(
        root.join("commands/reviewcase.md"),
        "PRIVATE-INSTRUCTIONS $ARGUMENTS",
    )
    .unwrap();
    let enable = |on: bool| {
        fs::write(root.join("config.json"),json!({
            "api_base":f.base,"mid_turn_steering":false,"session_titles":"off","next_question":on,
            "projects":{(root.canonicalize().unwrap().to_str().unwrap()):"trusted"}
        }).to_string()).unwrap();
    };
    enable(false);
    let mut term = Terminal::sized(&f, &["--allow-bash"], 32, 124);
    term.wait("Ask anything");
    term.send("begin\r");
    let first = f.request("/responses");
    term.wait("esc to interrupt");
    term.send("!printf PRIVATE-LOG\r");
    term.wait("The model will see this output");
    term.send("/reviewcase public question\r");
    term.wait("take back");
    term.send("check the edge cases\r");
    term.wait("check the edge cases");
    reply(first, 200, text("first answer"));
    let mut second = f.request("/responses");
    let main = body(&mut second)["input"].to_string();
    assert!(
        main.contains("PRIVATE-LOG")
            && main.contains("PRIVATE-INSTRUCTIONS public question")
            && main.contains("check the edge cases"),
        "{main}"
    );
    enable(true);
    reply(second, 200, text("public answer"));
    let mut draft = f.request("/responses");
    let hint = body(&mut draft);
    let context = hint["input"][0]["content"][0]["text"].as_str().unwrap();
    assert!(!context.contains("PRIVATE"), "{context}");
    assert_eq!(
        serde_json::from_str::<Value>(context).unwrap(),
        json!([
            {"role":"user","text":"/reviewcase public question\n\ncheck the edge cases"},
            {"role":"assistant","text":"public answer"}
        ])
    );
    assert_eq!(hint["tools"], json!([]));
    reply(draft, 200, text("Add tests next?"));
    term.wait("Add tests next?");
    term.finish();
    let meta: Value =
        serde_json::from_slice(&fs::read(session(&f).join(".state/meta.json")).unwrap()).unwrap();
    assert_eq!(meta["model_calls"], 2);
    assert!(
        !fs::read_to_string(session(&f).join("transcript.json"))
            .unwrap()
            .contains("Add tests next?")
    );
}

#[test]
fn title_keeps_language_names_and_preview_never_retries() {
    for title in ["C#", "**Title: 『C#』**"] {
        let f = Fixture::new();
        fs::write(
            f.home.path().join("config.json"),
            json!({
                "api_base":f.base,"provider":"openai-chat","model":"custom","next_question":true
            })
            .to_string(),
        )
        .unwrap();
        let mut term = Terminal::sized(&f, &[], 28, 120);
        term.wait("Ask anything");
        term.send("learn a language\r");
        let path = "/chat/completions";
        let answer = |s: &str| json!({"choices":[{"finish_reason":"stop","message":{"role":"assistant","content":s}}]});
        let mut main = f.request(path);
        assert_eq!(body(&mut main)["stream_options"]["include_usage"], true);
        reply(main, 200, answer("first reply"));
        let mut previews = Vec::new();
        for _ in 0..2 {
            let mut req = f.request(path);
            let b = body(&mut req);
            let is_title = b["messages"][0]["content"]
                .as_str()
                .unwrap()
                .starts_with("Name");
            previews.push(is_title);
            assert_eq!(b["tools"], json!([]));
            assert_eq!(b["max_tokens"], 512);
            assert!(b.get("stream_options").is_none());
            if is_title {
                reply(req, 200, answer(title));
            } else {
                reply(
                    req,
                    400,
                    json!({"error":{"message":"stream_options unsupported"}}),
                );
            }
        }
        assert!(previews.contains(&true) && previews.contains(&false));
        let path = session(&f).join("session.json");
        let started = std::time::Instant::now();
        let saved = loop {
            let info: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
            if info["title"] != "learn a language" {
                break info;
            }
            assert!(started.elapsed() < Duration::from_secs(4), "{info}");
            std::thread::sleep(Duration::from_millis(15));
        };
        assert_eq!(saved["title"], "C#");
        assert!(
            f.server
                .recv_timeout(Duration::from_millis(250))
                .unwrap()
                .is_none()
        );
        assert!(!term.finish().contains("stream_options unsupported"));
    }
}
