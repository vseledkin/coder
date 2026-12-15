//! Exercise trusted hooks and environment filters through actual Bash calls.

// Rust guideline compliant 2026-08-12

use super::{Fixture, bash, body, reply, success, text};
use serde_json::{Value, json};
use std::{fs, io::Write, process::Stdio};

fn manual(f: &Fixture, settings: Value) -> String {
    fs::write(f.home.path().join("config.json"), settings.to_string()).unwrap();
    let mut child = f
        .cmd(&["--plain", "--allow-bash", "--api-base", &f.base])
        .env("EXAMPLE_TOKEN", "synthetic")
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    writeln!(
        child.stdin.take().unwrap(),
        "!! printf '%s' \"$EXAMPLE_TOKEN\" > ran\n/quit"
    )
    .unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success(), "{output:?}");
    String::from_utf8(output.stderr).unwrap()
}

#[test]
fn pre_bash_limits_and_refusals_stop_the_command() {
    for (spec, reason) in [
        (
            json!({"command":"sleep 2","timeout_s":" 1 "}),
            "hook timed out after 1s",
        ),
        (json!("exit 7"), "hook exited with status 7"),
        (json!("echo hidden; echo policy >&2; exit 1"), "policy"),
        (json!("echo '  ' >&2; echo refusal; exit 1"), "refusal"),
    ] {
        let f = Fixture::new();
        let log = manual(
            &f,
            json!({"hooks": {
                "pre_bash":[spec, "touch later"],
                "post_bash":"touch observed"
            }}),
        );
        assert!(log.contains(&format!("blocked by hook: {reason}")), "{log}");
        assert_eq!(log.matches("blocked by hook:").count(), 1, "{log}");
        assert!(!log.contains("hidden"));
        for name in ["later", "ran", "observed"] {
            assert!(!f.home.path().join(name).exists(), "{name} after {reason}");
        }
    }
}

#[test]
fn malformed_environment_options_never_restore_full_inheritance() {
    for policy in [
        json!({"inherit":false}),
        json!({"inherit":null}),
        json!({"ignore_default_excludes":null}),
        json!({"include-only":["PATH"]}),
        json!({"include_only":null}),
        json!({"exclude":null}),
        json!({"ignore_default_excludes":"false"}),
        json!({"set":["EXAMPLE_TOKEN=redacted"]}),
        json!({"set":{"EXAMPLE_TOKEN=unexpected":"value"}}),
        json!({"set":{"":"unexpected"}}),
        json!({"set":{"INVALID\0NAME":"unexpected"}}),
        json!({"set":{"EXAMPLE_TOKEN":"invalid\0value"}}),
    ] {
        let f = Fixture::new();
        let log = manual(
            &f,
            json!({
                "shell_environment_policy":policy,
                "hooks":{"pre_bash":"touch invited","post_bash":"touch observed"}
            }),
        );
        assert!(log.contains("shell_environment_policy."), "{log}");
        assert!(!log.contains("$ printf"), "{log}");
        for name in ["invited", "ran", "observed"] {
            assert!(!f.home.path().join(name).exists(), "unexpected {name}");
        }
    }
}

#[test]
fn invalid_default_timeout_blocks_execution_unless_the_tool_overrides_it() {
    for invalid in [
        json!("not-numeric"),
        json!("0.9"),
        json!(0),
        json!(-2),
        json!(86401),
        json!(false),
    ] {
        let f = Fixture::new();
        let log = manual(
            &f,
            json!({
                "bash_timeout_s":invalid,
                "hooks":{"pre_bash":"touch invited"}
            }),
        );
        assert!(log.contains("timeout_s"), "{log}");
        assert!(!f.home.path().join("invited").exists());
        assert!(!f.home.path().join("ran").exists());
    }
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        r#"{"bash_timeout_s":"invalid"}"#,
    )
    .unwrap();
    let child = f.task(&["--allow-bash", "--max-turns", "2"]);
    let mut calls = bash("touch denied");
    let mut override_call = calls["output"][0].clone();
    override_call["call_id"] = json!("override");
    override_call["arguments"] = json!({"command":"printf permitted","timeout_s":2})
        .to_string()
        .into();
    calls["output"].as_array_mut().unwrap().push(override_call);
    reply(f.request("/responses"), 200, calls);
    let mut req = f.request("/responses");
    let input = body(&mut req)["input"].clone();
    reply(req, 200, text("done"));
    success(child);
    let results: Vec<_> = input
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|item| item["output"].as_str())
        .collect();
    assert!(results[0].contains("timeout_s"));
    assert!(results[1].starts_with("permitted\n[exit 0,"));
    assert!(!f.home.path().join("denied").exists());
}

#[test]
fn foreground_private_shell_uses_the_configured_timeout() {
    let f = Fixture::new();
    let home = f.home.path();
    fs::write(
        home.join("config.json"),
        json!({
            "api_base":f.base, "session_titles":"off", "mid_turn_steering":false,
            "projects":{(home.canonicalize().unwrap().to_str().unwrap()):"trusted"},
            "bash_timeout_s":" 1.9 "
        })
        .to_string(),
    )
    .unwrap();
    let mut terminal = super::terminal::Terminal::open(&f, &["--allow-bash"]);
    terminal.wait("Ask anything");
    terminal.send("first\r");
    let req = f.request("/responses");
    terminal.wait("esc to interrupt");
    terminal.send("!! printf private; sleep 2; touch late\r");
    terminal.wait("killed after 1s timeout");
    reply(req, 200, text("turn completed"));
    terminal.wait("turn completed");
    terminal.finish();
    assert!(!home.join("late").exists());
    assert!(f.server.try_recv().unwrap().is_none());
}

#[test]
fn environment_patterns_and_observers_survive_real_bash() {
    let f = Fixture::new();
    let home = f.home.path();
    let settings = json!({
        "hooks":{
            "on_session_start":["exit 1","cat >> events"],
            "pre_bash":"cat >> events",
            "post_bash":["exit 2","cat >> events"],
            "post_turn":["exit 3","cat >> events"]
        },
        "shell_environment_policy":{
            "include_only":["HOME","PATH","sample****var"],
            "exclude":["sam***private*"],
            "set":{"EXTRA":"override"}
        }
    });
    fs::write(home.join("config.json"), settings.to_string()).unwrap();
    let child = f
        .cmd(&["-p", "test", "--api-base", &f.base, "--allow-bash"])
        .env("SAMPLE_PRIVATE_VAR", "exclude")
        .env("SAMPLE_NORMAL_VAR", "keep")
        .env("UNRELATED", "omit")
        .spawn()
        .unwrap();
    let command =
        r#"printf '%s' "$SAMPLE_PRIVATE_VAR:$SAMPLE_NORMAL_VAR:$UNRELATED:$EXTRA"; exit 8"#;
    reply(f.request("/responses"), 200, bash(command));
    let mut req = f.request("/responses");
    let response = body(&mut req);
    reply(req, 200, text("done"));
    assert_eq!(success(child), "done\n");
    let tool = response["input"]
        .as_array()
        .unwrap()
        .iter()
        .find(|item| item["type"] == "function_call_output" && item["call_id"] == "edit")
        .expect("missing result for the requested command");
    assert_eq!(
        tool["output"].as_str().unwrap().lines().next(),
        Some(":keep::override")
    );
    let rows = fs::read_to_string(home.join("events"))
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str::<Value>(line).unwrap())
        .collect::<Vec<_>>();
    assert_eq!(
        rows.iter()
            .map(|e| e["event"].as_str().unwrap())
            .collect::<Vec<_>>(),
        ["on_session_start", "pre_bash", "post_bash", "post_turn"]
    );
    for row in &rows {
        assert_eq!(row["cwd"], json!(home.canonicalize().unwrap()));
        assert_eq!(row["session"], rows[0]["session"]);
    }
    assert_eq!(rows[1]["command"], command);
    assert_eq!(rows[2]["command"], command);
    assert_eq!(rows[2]["exit_code"], 8);
    assert_eq!(rows[3]["status"], "done");
    for (field, scale) in [
        (&rows[2]["duration_s"], 1000.),
        (&rows[3]["elapsed_s"], 10.),
    ] {
        let value = field.as_f64().unwrap() * scale;
        assert!((value - value.round()).abs() < 1e-8, "{field}");
    }
}

#[test]
fn login_profiles_cannot_restore_filtered_variables() {
    for filtered in [true, false] {
        let f = Fixture::new();
        fs::write(
            f.home.path().join(".bash_profile"),
            "export EXAMPLE_TOKEN=profile\n",
        )
        .unwrap();
        let settings = if filtered {
            json!({"shell_environment_policy":{"ignore_default_excludes":false}})
        } else {
            json!({})
        };
        manual(&f, settings);
        let sent = fs::read_to_string(f.home.path().join("ran")).unwrap();
        assert_eq!(sent, if filtered { "" } else { "profile" });
    }
}

#[test]
fn filtered_shell_ignores_inherited_startup_and_honors_explicit_set() {
    for explicit in [false, true] {
        let f = Fixture::new();
        let home = f.home.path();
        let startup = home.join("shell-startup");
        fs::write(&startup, "export EXAMPLE_TOKEN=restored\n").unwrap();
        let mut policy = json!({"ignore_default_excludes":false,
            "set":{"ENABLED":true,"DISABLED":false,"COUNT":4,"IGNORED":null}});
        if explicit {
            policy["set"]["BASH_ENV"] = json!(startup);
        }
        fs::write(
            home.join("config.json"),
            json!({"shell_environment_policy":policy}).to_string(),
        )
        .unwrap();
        let mut child = f
            .cmd(&["--plain", "--allow-bash", "--api-base", &f.base])
            .env("BASH_ENV", &startup)
            .env("EXAMPLE_TOKEN", "synthetic")
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        writeln!(
            child.stdin.take().unwrap(),
            "!! printf '%s' \"$EXAMPLE_TOKEN:$ENABLED:$DISABLED:$COUNT:$IGNORED\" > ran\n/quit"
        )
        .unwrap();
        success(child);
        assert_eq!(
            fs::read_to_string(home.join("ran")).unwrap(),
            if explicit {
                "restored:True:False:4:"
            } else {
                ":True:False:4:"
            }
        );
    }
}

#[test]
fn shell_uses_parent_executable_and_accepts_numeric_timeout_strings() {
    let f = Fixture::new();
    let home = f.home.path();
    let path = home.join("empty-bin");
    fs::create_dir(&path).unwrap();
    fs::write(
        home.join("config.json"),
        json!({
            "shell_environment_policy":{"inherit":"none","set":{"PATH":path}},
            "hooks":{"pre_bash":"cat >> allowed","post_bash":"cat >> finished"}
        })
        .to_string(),
    )
    .unwrap();
    let child = f.task(&["--allow-bash", "--max-turns", "2"]);
    let call = |id: &str, seconds: &str| {
        json!({
            "type":"function_call","name":"bash","call_id":id,
            "arguments":json!({"command":format!("printf '%s' \"$PATH\" > {id}"), "timeout_s":seconds}).to_string()
        })
    };
    reply(
        f.request("/responses"),
        200,
        json!({"status":"completed","output":[
            call("integer","2"),call("decimal"," 2.5 "),call("exponent","2e0"),
            call("invalid","NaN"),call("overflow","1e9999"),call("short","0.9")
        ]}),
    );
    let mut req = f.request("/responses");
    let next = body(&mut req);
    reply(req, 200, text("done"));
    assert_eq!(success(child), "done\n");
    let results: Vec<_> = next["input"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|item| item["output"].as_str())
        .collect();
    assert_eq!(results.len(), 6);
    assert!(
        results[..3].iter().all(|s| s.starts_with("[exit 0,")),
        "{results:?}"
    );
    assert!(
        results[3..].iter().all(|s| s.contains("timeout_s")),
        "{results:?}"
    );
    for id in ["integer", "decimal", "exponent"] {
        assert_eq!(
            fs::read_to_string(home.join(id)).unwrap(),
            path.to_string_lossy()
        );
    }
    for id in ["invalid", "overflow", "short"] {
        assert!(!home.join(id).exists());
    }
    for event in ["allowed", "finished"] {
        assert_eq!(
            fs::read_to_string(home.join(event))
                .unwrap()
                .lines()
                .count(),
            3
        );
    }
}

#[test]
fn hook_lists_validate_before_effects_and_stop_on_the_first_refusal() {
    let mut rows = vec![];
    for event in ["pre_bash", "post_bash"] {
        for case in 0..27u64 {
            let f = Fixture::new();
            let hooks: Vec<_> = (0..3)
                .map(|i| {
                    let step = case / 3u64.pow(i) % 3;
                    if step == 2 {
                        json!({"command":false})
                    } else {
                        json!(format!("echo {i} >> order; exit {step}"))
                    }
                })
                .collect();
            let log = manual(&f, json!({"hooks":{(event):hooks}}));
            let ran = f.home.path().join("ran").exists();
            assert_eq!(
                ran,
                !log.contains("blocked by hook:"),
                "{event} {case} {log}"
            );
            let mut row = vec![u64::from(event == "pre_bash"), case, u64::from(ran)];
            let order = f.home.path().join("order");
            if order.exists() {
                row.extend(
                    fs::read_to_string(order)
                        .unwrap()
                        .lines()
                        .map(|v| v.parse::<u64>().unwrap()),
                );
            }
            rows.push(row);
        }
    }
    // All pass, the third is invalid, and the first refuses an observer event.
    assert_eq!(rows[0], [1, 0, 1, 0, 1, 2]);
    assert_eq!(rows[18], [1, 18, 0]);
    assert_eq!(rows[28], [0, 1, 1, 0, 1, 2]);
    super::design::observe("hookLists.json", &rows);
}

#[test]
fn misspelled_policies_and_invalid_gate_settings_block_bash() {
    for hooks in [
        json!(["exit 7"]),
        json!({"pre-bash":"exit 7"}),
        json!({"pre_bash":null}),
        json!({"pre_bash":{"command":"touch invited","timeout_s":"invalid"}}),
        json!({"pre_bash":{"command":"touch invited","timeout":0}}),
        json!({"pre_bash":["touch invited","bad\0name"]}),
    ] {
        let f = Fixture::new();
        let log = manual(&f, json!({"hooks":hooks}));
        assert!(log.contains("blocked by hook:"), "{log}");
        assert!(!f.home.path().join("ran").exists());
        assert!(!f.home.path().join("invited").exists());
    }
}

#[test]
fn standalone_lifecycle_uses_only_the_invoking_home() {
    let f = Fixture::new();
    let home = f.home.path();
    let task = home.join("outside/tasks/batch");
    fs::create_dir_all(&task).unwrap();
    let work = task.canonicalize().unwrap().join("work");
    let mut hooks = json!({});
    let mut unwanted = json!({});
    for name in ["on_session_start", "pre_bash", "post_bash", "post_turn"] {
        hooks[name] = json!("cat >> events");
        unwanted[name] = json!("touch unexpected");
    }
    fs::write(home.join("config.json"), json!({"hooks":hooks}).to_string()).unwrap();
    fs::write(
        home.join("outside/config.json"),
        json!({"hooks":unwanted}).to_string(),
    )
    .unwrap();
    fs::write(
        task.join("config.json"),
        json!({
            "workdir":"work","api_base":f.base,"model":"gpt-5","provider":"openai-responses",
            "hooks":unwanted
        })
        .to_string(),
    )
    .unwrap();
    fs::write(task.join("task.md"), "test").unwrap();
    let run = || f.cmd(&["run-session", "--allow-bash", "outside/tasks/batch"]);
    let child = run().spawn().unwrap();
    reply(f.request("/responses"), 200, bash("echo hi"));
    reply(f.request("/responses"), 200, text("done"));
    success(child);
    let child = run().args(["--message", "again"]).spawn().unwrap();
    reply(f.request("/responses"), 200, text("again"));
    success(child);
    assert!(!work.join("unexpected").exists());
    let rows = fs::read_to_string(work.join("events"))
        .unwrap()
        .lines()
        .map(|s| serde_json::from_str::<Value>(s).unwrap())
        .collect::<Vec<_>>();
    for row in &rows {
        assert_eq!(row["session"], "batch");
        assert_eq!(row["cwd"], json!(work));
    }
    assert_eq!(
        rows.iter()
            .map(|v| v["event"].as_str().unwrap())
            .collect::<Vec<_>>(),
        [
            "on_session_start",
            "pre_bash",
            "post_bash",
            "post_turn",
            "on_session_start",
            "post_turn"
        ]
    );
    assert_eq!(rows[3]["status"], "done");
    assert_eq!(rows[5]["status"], "replied");
}

#[test]
fn doctor_and_tool_agree_on_the_available_interpreter() {
    use std::os::unix::fs::PermissionsExt;

    let mut rows = Vec::new();
    for has_bash in [false, true] {
        for has_sh in [false, true] {
            for filtered in [false, true] {
                let f = Fixture::new();
                let root = f.home.path();
                let first = root.join("first");
                let last = root.join("last");
                fs::create_dir(&first).unwrap();
                fs::create_dir(&last).unwrap();
                // A non-executable Bash must not hide a later executable or sh.
                fs::write(first.join("bash"), "exit 9").unwrap();
                for (file, present, name) in [
                    (first.join("sh"), has_sh, "sh"),
                    (last.join("bash"), has_bash, "bash"),
                ] {
                    if present {
                        fs::write(&file, format!("#!/bin/sh\nprintf '{name} %s' \"$*\" > chosen\nexec /bin/{name} \"$@\"\n")).unwrap();
                        fs::set_permissions(file, fs::Permissions::from_mode(0o700)).unwrap();
                    }
                }
                let path = std::env::join_paths([first, last]).unwrap();
                let mut settings =
                    json!({"api_base":f.base, "auth":"none","tool_output_max_chars":" 5 "});
                if filtered {
                    settings["shell_environment_policy"] =
                        json!({"inherit":"none","set":{"PATH":root}});
                }
                fs::write(root.join("config.json"), settings.to_string()).unwrap();
                let doctor = f.cmd(&["doctor"]).env("PATH", &path).output().unwrap();
                assert_eq!(doctor.status.success(), has_bash || has_sh, "{doctor:?}");
                let child = f
                    .cmd(&["--allow-bash", "-p", "test"])
                    .env("PATH", &path)
                    .env("TEST_SENTINEL", "kept")
                    .spawn()
                    .unwrap();
                let mut req = f.request("/responses");
                let prompt = body(&mut req).to_string();
                reply(
                    req,
                    200,
                    bash(r#"printf %s "${TEST_SENTINEL-gone}" > inherited; printf abcdefghij"#),
                );
                let mut req = f.request("/responses");
                let input = body(&mut req);
                reply(req, 200, text("done"));
                success(child);
                let output = input["input"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|i| i["type"] == "function_call_output")
                    .unwrap()["output"]
                    .as_str()
                    .unwrap();
                let chosen = fs::read_to_string(root.join("chosen")).unwrap_or_default();
                let inherited = fs::read_to_string(root.join("inherited")).unwrap_or_default();
                if has_bash || has_sh {
                    let invocation = match (has_bash, filtered) {
                        (true, true) => "bash --noprofile -lc",
                        (true, false) => "bash -lc",
                        (false, true) => "sh -c",
                        (false, false) => "sh -lc",
                    };
                    assert!(chosen.starts_with(invocation), "{chosen}");
                    assert!(
                        prompt.contains(&format!("commands run in {invocation}")),
                        "{prompt}"
                    );
                    assert!(
                        output.starts_with("ab\n…[5 chars truncated")
                            && output.contains("\nhij\n[exit 0,"),
                        "{output}"
                    );
                    assert_eq!(inherited, if filtered { "gone" } else { "kept" });
                } else {
                    assert!(output.contains("Neither bash nor sh"), "{output}");
                    assert!(chosen.is_empty());
                }
                rows.push(vec![
                    has_bash.into(),
                    has_sh.into(),
                    filtered.into(),
                    doctor.status.success().into(),
                    chosen.starts_with("bash ").into(),
                    chosen.starts_with("sh ").into(),
                    chosen.contains(" -lc ").into(),
                    (inherited == "kept").into(),
                    output.contains("[exit 0,").into(),
                ]);
            }
        }
    }
    super::design::observe("shellSelection.json", &rows);
}
