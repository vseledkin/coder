//! Drive first-run and account prompts through the real terminal event loop.

// Rust guideline compliant 2026-08-12

use super::terminal::Terminal;
use super::*;

#[track_caller]
fn refused_without_request(f: &Fixture, mut child: Child, expected: &str) {
    let start = std::time::Instant::now();
    while child.try_wait().unwrap().is_none() {
        if let Some(req) = f.server.recv_timeout(Duration::from_millis(20)).unwrap() {
            let _ = child.kill();
            let _ = child.wait();
            panic!("Unexpected request to {}", req.url());
        }
        if start.elapsed() >= Duration::from_secs(5) {
            let _ = child.kill();
            let _ = child.wait();
            panic!("Coder did not exit");
        }
    }
    let out = child.wait_with_output().unwrap();
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && err.contains(expected), "{err}");
}

#[test]
fn sign_in_does_not_reuse_plan_scope_from_an_older_grant() {
    let f = Fixture::new();
    f.seed(0);
    let (child, p) = f.browser(&[]);
    f.grant(&p, "u", &p["nonce"], "");
    refused_without_request(&f, child, "Plan usage was not granted");
    let account = &f.read("auth.json")["accounts"]["u"];
    assert_eq!(account["scopes"], json!([]));
    assert_eq!(account["plan_usage"], false);
}

#[test]
fn issuer_change_requires_a_fresh_registration_even_before_expiry() {
    let f = Fixture::new();
    f.seed(4_102_444_800);
    let mut data = f.read("auth.json");
    data["accounts"]["u"]["issuer"] = json!("https://old.invalid");
    data["accounts"]["u"]["email"] = json!("old@example.com");
    fs::write(f.home.path().join("auth.json"), data.to_string()).unwrap();
    refused_without_request(&f, f.task(&["--auth", "chatgpt"]), "issuer changed");
    let (login, p) = f.browser(&[]);
    assert_eq!(p["client_id"], "dynamic_agent_client");
    assert!(!p.contains_key("login_hint"));
    f.grant(&p, "new", &p["nonce"], &p["scope"]);
    success(login);
    let data = f.read("auth.json");
    assert_eq!(data["active"], "new");
    assert_eq!(data["accounts"]["u"]["issuer"], "https://old.invalid");
}

#[test]
fn discovery_keeps_rotated_credentials_but_stops_on_plan_scope_loss() {
    for scope in ["openid profile", ""] {
        let f = Fixture::new();
        f.seed(0);
        let discover = || {
            f.cmd(&["--auth", "chatgpt", "--api-base", &f.base, "models"])
                .spawn()
                .unwrap()
        };
        let child = discover();
        reply(
            f.request("/api/accounts/oauth/token"),
            200,
            json!({"refresh_token":"rotated","access_token":"fresh","expires_in":3600,"scope":scope}),
        );
        refused_without_request(&f, child, "coder login");
        let account = &f.read("auth.json")["accounts"]["u"];
        assert_eq!(account["refresh_token"], "rotated");
        assert_eq!(account["plan_usage"], false);
        refused_without_request(&f, discover(), "coder login");
        assert!(!f.home.path().join("models.json").exists());
    }
}

#[test]
fn a_401_cannot_resend_a_prompt_under_a_new_chatgpt_account() {
    let f = Fixture::new();
    f.seed(4_102_444_800);
    let child = f.task(&["--auth", "chatgpt"]);
    let req = f.request("/responses");
    assert_eq!(header(&req, "Authorization"), Some("Bearer old"));
    let (login, p) = f.browser(&["--new-account"]);
    f.grant(&p, "other", &p["nonce"], &p["scope"]);
    success(login);
    reply(req, 401, json!({}));
    refused_without_request(&f, child, "account changed");
    let data = f.read("auth.json");
    assert_eq!(data["active"], "other");
    assert_eq!(data["accounts"]["u"]["access_token"], "old");
    assert_eq!(data["accounts"]["other"]["access_token"], "access");
}

#[test]
fn simultaneous_401s_share_one_rotation_for_the_same_chatgpt_account() {
    let f = Fixture::new();
    f.seed(4_102_444_800);
    let start = || {
        let child = f.task(&["--auth", "chatgpt"]);
        let req = f.request("/responses");
        assert_eq!(header(&req, "Authorization"), Some("Bearer old"));
        (child, req)
    };
    let (first, a) = start();
    let (second, b) = start();
    reply(a, 401, json!({}));
    reply(
        f.request("/api/accounts/oauth/token"),
        200,
        json!({"refresh_token":"rotated","access_token":"fresh","expires_in":3600}),
    );
    let finish = |child| {
        let req = f.request("/responses");
        assert_eq!(header(&req, "Authorization"), Some("Bearer fresh"));
        reply(req, 200, text("ok"));
        assert_eq!(success(child), "ok\n");
    };
    finish(first);
    // The delayed rejection describes the old token, not the new one on disk.
    reply(b, 401, json!({}));
    finish(second);
}

#[test]
fn logout_stops_pending_server_retries_for_a_saved_key() {
    let f = Fixture::new();
    f.save(&["login", "openai"], "fixture-key");
    let child = f.task(&["--auth", "api_key", "--api-key-env", "OPENAI_API_KEY"]);
    let req = f.request("/responses");
    assert_eq!(header(&req, "Authorization"), Some("Bearer fixture-key"));
    success(f.cmd(&["logout", "openai"]).spawn().unwrap());
    reply(req, 503, json!({}));
    refused_without_request(&f, child, "credentials changed");
}

#[test]
fn first_run_respects_folder_choice_and_uses_azure_deployment_immediately() {
    let f = Fixture::new();
    // The previous endpoint becomes usable when the new Azure key is saved.
    // Setup must select the newly entered resource before the first prompt.
    fs::write(
        f.home.path().join("config.json"),
        json!({
            "provider":"openai-responses","api_base":"https://stale.openai.azure.com/openai/v1",
            "api_key_env":"AZURE_OPENAI_API_KEY","model":"old-deployment"
        })
        .to_string(),
    )
    .unwrap();
    let mut t = Terminal::open(&f, &["--allow-bash"]);
    t.wait("Do you trust");
    t.send("\x1b[B\r");
    t.wait("Set up Coder");
    // Submit several fields together. A pasted key must never reach the composer.
    t.focus_login("Another service");
    t.send("\razure openai\rcontoso-ai\r\x15prod-gpt\r\x1b[200~ /fake-private-key\n\x1b[201~\r");
    t.wait("Ask anything");
    assert_eq!(
        f.read("auth.json")["api_keys"]["AZURE_OPENAI_API_KEY"],
        "/fake-private-key"
    );
    t.send("/login azure\rcontoso-ai\r\x15replacement\r\x1b[200~fake-new-key\x1b[201~\r");
    t.wait("New sessions use Azure OpenAI");
    let output = t.finish();
    assert!(!output.contains("fake-private-key") && !output.contains("fake-new-key"));
    assert_eq!(f.read("config.json")["model"], "replacement");
    let dir = f.home.path();
    let root = fs::canonicalize(dir).unwrap();
    assert_eq!(
        f.read("config.json")["projects"][root.to_str().unwrap()],
        "untrusted"
    );
    assert_eq!(
        f.read("auth.json")["api_keys"]["AZURE_OPENAI_API_KEY"],
        "fake-new-key"
    );
    assert_eq!(
        fs::metadata(dir.join("auth.json"))
            .unwrap()
            .permissions()
            .mode()
            & 0o777,
        0o600
    );
    let sessions: Vec<_> = fs::read_dir(dir.join("sessions"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.is_dir())
        .collect();
    assert_eq!(sessions.len(), 1);
    let config: Value =
        serde_json::from_slice(&fs::read(sessions[0].join("config.json")).unwrap()).unwrap();
    assert_eq!(config["project_instructions"], false);
    assert_eq!(config["model"], "prod-gpt");
    assert_eq!(
        config["api_base"],
        "https://contoso-ai.openai.azure.com/openai/v1"
    );
    for entry in fs::read_dir(&sessions[0]).unwrap() {
        let path = entry.unwrap().path();
        if path.is_file() {
            assert!(
                !String::from_utf8_lossy(&fs::read(path).unwrap()).contains("fake-private-key")
            );
        }
    }
}

#[test]
fn cancel_masked_key_then_sign_in_and_remove_only_the_selected_key() {
    let f = Fixture::new();
    let mut t = Terminal::open(&f, &[]);
    t.wait("Set up Coder");
    t.focus_login("Paste an OpenAI API key");
    t.send("\r\x1b[200~cancelled-key\x1b[201~");
    t.wait("•");
    t.send("\x1b");
    t.wait("Ask anything");
    assert!(!f.home.path().join("auth.json").exists());
    t.send("/login openai\r\x1b[200~first-private-key\x1b[201~\r");
    t.wait("saved in");
    t.send("/login\r");
    t.focus_login("Paste an Anthropic API key");
    t.send("\r\x1b[200~second-private-key\x1b[201~\r");
    t.wait("change the default");
    t.send("\x1b[B\r");
    t.wait("Anthropic API key saved");
    assert_eq!(
        f.read("auth.json")["api_keys"]["ANTHROPIC_API_KEY"],
        "second-private-key"
    );
    t.send("/logout\r");
    t.wait("Remove which credential");
    t.send("\r");
    t.wait("Removed the saved");
    let output = t.finish();
    assert!(!output.contains("private-key") && !output.contains("cancelled-key"));
    assert_eq!(
        f.read("auth.json")["api_keys"],
        json!({"OPENAI_API_KEY":"first-private-key"})
    );
    let config = f.home.path().join("config.json");
    assert!(!config.exists() || f.read("config.json")["provider"] != "anthropic");
}

#[test]
fn new_session_uses_the_new_default_and_keeps_existing_sessions_pinned() {
    let f = Fixture::new();
    f.save(&["login", "openai"], "fake-openai-key");
    let mut t = Terminal::open(&f, &[]);
    t.wait("Ask anything");
    t.send("/login anthropic\rfake-anthropic-key\r");
    t.wait("change the default");
    t.send("\r");
    t.wait("New sessions use Anthropic");
    t.send("/new\r");
    t.wait("claude-opus-5-5");
    t.finish();
    let mut providers = fs::read_dir(f.home.path().join("sessions"))
        .unwrap()
        .map(|entry| entry.unwrap().path().join("config.json"))
        .filter(|p| p.is_file())
        .map(|p| {
            serde_json::from_slice::<Value>(&fs::read(p).unwrap()).unwrap()["provider"]
                .as_str()
                .unwrap()
                .to_owned()
        })
        .collect::<Vec<_>>();
    providers.sort();
    assert_eq!(providers, ["anthropic", "openai-responses"]);
}

#[test]
fn misspelled_model_requires_confirmation_and_cancel_preserves_the_default() {
    let f = Fixture::new();
    let mut t = Terminal::open(&f, &["--api-base", &f.base]);
    t.wait("Ask anything");
    t.send("/model gpt-5-mnii\r");
    reply(
        f.request("/models"),
        200,
        json!({"data":[{"id":"gpt-5"},{"id":"gpt-5-mini"}]}),
    );
    t.wait("Use gpt-5-mnii anyway");
    t.send("\r");
    t.wait("shortcuts");
    t.send("/model bogus-xyz\r");
    t.wait("Use bogus-xyz anyway");
    t.send("\x1b");
    t.wait("shortcuts");
    t.finish();
    let dir = fs::read_dir(f.home.path().join("sessions"))
        .unwrap()
        .find_map(|e| {
            let p = e.ok()?.path().join("config.json");
            p.is_file().then_some(p)
        })
        .unwrap();
    let cfg: Value = serde_json::from_slice(&fs::read(dir).unwrap()).unwrap();
    assert_eq!(cfg["model"], "gpt-5-mini");
    let config = f.home.path().join("config.json");
    assert!(!config.exists() || f.read("config.json")["model"] != "bogus-xyz");
}

#[test]
fn status_and_server_picker_name_the_active_key_without_exposing_secrets() {
    let f = Fixture::new();
    f.save(&["login", "--key-env", "GATEWAY_KEY"], "fake-private-key");
    let cfg = json!({"api_base":f.base,"api_key_env":"GATEWAY_KEY",
        "mcp_servers":{"docs":{"url":"https://example.invalid/mcp?token=private-query"}}});
    fs::write(f.home.path().join("config.json"), cfg.to_string()).unwrap();
    let mut t = Terminal::open(&f, &[]);
    t.wait("Ask anything");
    t.send("/status\r");
    t.wait("saved (in use)");
    t.wait("1 MCP server");
    t.send("/mcp\r");
    t.wait("example.invalid/mcp");
    t.send("\x1b");
    t.wait("shortcuts");
    let output = t.finish();
    assert!(!output.contains("fake-private-key") && !output.contains("private-query"));
}

#[test]
fn model_picker_only_shows_live_connection_results() {
    let f = Fixture::new();
    let mut t = Terminal::open(&f, &["--api-base", &f.base]);
    t.wait("Ask anything");
    for (status, body, listed) in [
        (403, json!({"error":"denied"}), false),
        (200, json!({"data":[]}), false),
        (
            200,
            json!({"data":[{"id":"allowed-model"},{"id":"hidden-model","visibility":"hide"}]}),
            true,
        ),
    ] {
        t.send("\x1bp");
        let req = f.request("/models");
        t.wait("Loading models for this connection");
        assert!(!t.visible().contains("❯ /model "));
        reply(req, status, body);
        if listed {
            t.wait("❯ /model allowed-model");
            assert!(!t.visible().contains("hidden-model"));
        } else {
            t.wait("No models listed for this connection");
            assert!(!t.visible().contains("❯ /model "));
        }
        t.send("\x1b");
        t.wait("shortcuts");
    }
    t.send("/model ");
    t.wait("❯ /model allowed-model");
    t.send("claude");
    t.wait_for("No matching models", "allowed-model");
    t.send("\x15");
    t.wait("shortcuts");
    let raw = t.finish();
    assert!(!raw.contains("/model claude-") && !raw.contains("/model gpt-"));
}

#[test]
fn model_picker_uses_the_saved_list_only_for_the_matching_connection() {
    let f = Fixture::new();
    let cfg = json!({"api_base":f.base,"active_connection":"test","connections":{"test":{
        "name":"Test","config":{"api_base":f.base},"models":["local-custom-name"]}}});
    fs::write(f.home.path().join("config.json"), cfg.to_string()).unwrap();
    let mut t = Terminal::open(&f, &[]);
    t.wait("Ask anything");
    t.send("\x1bp");
    t.wait("local-custom-name");
    t.send("\r");
    t.wait("shortcuts");
    t.finish();
    assert!(f.server.try_recv().unwrap().is_none());
    assert_eq!(f.read("config.json")["model"], "local-custom-name");
    let mut t = Terminal::open(&f, &["--api-base", &format!("{}/other", f.base)]);
    t.wait("Ask anything");
    t.send("\x1bp");
    reply(
        f.request("/other/models"),
        200,
        json!({"data":[{"id":"another-name"}]}),
    );
    t.wait("another-name");
    t.send("\r");
    t.wait("shortcuts");
    t.finish();
    assert_eq!(f.read("config.json")["model"], "local-custom-name");
}

#[test]
fn lost_credentials_keep_a_draft_and_never_submit_it_after_sign_in() {
    let f = Fixture::new();
    f.save(&["login", "openai"], "disposable-first-key");
    let mut t = Terminal::open(&f, &[]);
    t.wait("Ask anything");
    success(f.cmd(&["logout", "openai"]).spawn().unwrap());
    t.send("unsent draft\r");
    t.wait("Set up Coder");
    t.focus_login("Paste an Anthropic API key");
    t.send("\r\x1b[200~replacement-anthropic-key\x1b[201~\r");
    t.wait("Enter sends it");
    t.send("\x0c");
    t.wait("unsent draft");
    t.send("\x15");
    let output = t.finish();
    assert!(!output.contains("replacement-anthropic-key"));
    let mut dirs = fs::read_dir(f.home.path().join("sessions"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.join("config.json").is_file());
    let dir = dirs.next().unwrap();
    assert!(dirs.next().is_none());
    assert!(!dir.join("messages.json").exists());
    let cfg: Value = serde_json::from_slice(&fs::read(dir.join("config.json")).unwrap()).unwrap();
    assert_eq!(cfg["provider"], "anthropic");
}

#[test]
fn custom_commands_display_their_description_and_use_the_same_file_on_submit() {
    let f = Fixture::new();
    let root = f.home.path().join("commands");
    fs::create_dir(&root).unwrap();
    fs::write(
        root.join("Fix-Issue.md"),
        "---\ndescription: >\n  Fix the\n  issue\n---\nSolve $ARGUMENTS.",
    )
    .unwrap();
    fs::write(root.join("note.md"), "# Write a note\nRecord this.").unwrap();
    fs::write(root.join("Bad Name.md"), "invalid command").unwrap();
    fs::write(root.join("quit.md"), "wrong action").unwrap();
    fs::write(
        f.home.path().join("config.json"),
        r#"{"session_titles":"off"}"#,
    )
    .unwrap();
    let mut t = Terminal::open(&f, &["--api-base", &f.base]);
    t.wait("Ask anything");
    t.send("/fix-");
    t.wait("Fix the issue");
    t.send("\t  42  \r");
    let mut req = f.request("/responses");
    assert_eq!(
        body(&mut req)["input"][0]["content"][0]["text"],
        "Solve 42."
    );
    reply(req, 200, text("solved"));
    t.wait("solved");
    t.send("/not");
    t.wait("Write a note");
    t.send("\t changes\r");
    let mut req = f.request("/responses");
    assert_eq!(
        body(&mut req)["input"][2]["content"][0]["text"],
        "# Write a note\nRecord this.\n\nchanges"
    );
    reply(req, 200, text("recorded"));
    t.wait("recorded");
    t.send("/bad");
    t.wait("/bad");
    t.send("\x15");
    let out = t.finish();
    assert!(!out.contains("invalid command") && !out.contains("wrong action"));
    for (prompt, expected) in [
        ("/FIX-ISSUE  99", "Solve 99."),
        ("/quit", "/quit"),
        ("/init", "Look through this repository"),
        ("/review", "Review my uncommitted changes"),
    ] {
        let p = f
            .cmd(&["--api-base", &f.base, "-p", prompt])
            .spawn()
            .unwrap();
        let mut req = f.request("/responses");
        let b = body(&mut req);
        let sent = b["input"][0]["content"][0]["text"].as_str().unwrap();
        assert!(sent.starts_with(expected), "{sent}");
        reply(req, 200, text("ok"));
        success(p);
    }
}

#[test]
fn malformed_trust_is_asked_again_and_refusal_is_remembered() {
    let f = Fixture::new();
    let root = f.home.path().canonicalize().unwrap();
    let args = ["--allow-bash", "--api-base", &f.base];
    fs::write(root.join("config.json"), r#"{"projects":"trusted"}"#).unwrap();
    let mut t = Terminal::open(&f, &args);
    t.wait("Do you trust");
    assert!(t.visible().contains("AGENTS.md"));
    t.send("\x1b[B\r");
    t.wait("Ask anything");
    t.finish();
    assert_eq!(
        f.read("config.json")["projects"][root.to_str().unwrap()],
        "untrusted"
    );
    let mut next = Terminal::open(&f, &args);
    next.wait("Ask anything");
    assert!(!next.finish().contains("Do you trust"));
}

#[test]
fn folder_decisions_repair_malformed_settings_and_preserve_other_roots() {
    let f = Fixture::new();
    let home = f.home.path().canonicalize().unwrap();
    let root = home.join("workspace ");
    let sibling = home.join("workspace");
    let cwd = root.join("nested");
    for dir in [&root, &sibling] {
        assert!(
            Command::new("git")
                .args(["init", "-q"])
                .arg(dir)
                .status()
                .unwrap()
                .success()
        );
        let skill = dir.join(".agents/skills/local-only");
        fs::create_dir_all(&skill).unwrap();
        fs::write(
            skill.join("SKILL.md"),
            "---\nname: local-only\ndescription: local fixture\n---\nbody",
        )
        .unwrap();
    }
    fs::create_dir(&cwd).unwrap();
    let invoke = |dir: &std::path::Path, action: &str| {
        success(f.cmd(&[action]).current_dir(dir).spawn().unwrap())
    };
    let visible = |dir: &std::path::Path| invoke(dir, "skills").contains("/local-only");
    let mut rows = Vec::new();
    let key = root.to_str().unwrap();
    let other = sibling.to_str().unwrap();
    let seeds = [
        Value::Null,
        json!([key]),
        json!("trusted"),
        json!(true),
        json!({key:{"trusted":true},other:"trusted"}),
        json!({key:["trusted"],other:"trusted"}),
        json!({key:"trusted",other:"trusted"}),
        json!({key:"untrusted",other:"trusted"}),
    ];
    for (index, projects) in seeds.into_iter().enumerate() {
        for allow in [false, true] {
            let config = json!({"projects":projects, "unrelated":{"preserve":123}});
            fs::write(home.join("config.json"), config.to_string()).unwrap();
            let before = visible(&cwd);
            assert_eq!(before, index == 6);
            assert_eq!(f.read("config.json"), config);
            invoke(&cwd, if allow { "trust" } else { "untrust" });
            let saved = f.read("config.json");
            assert_eq!(saved["unrelated"], config["unrelated"]);
            assert_eq!(
                saved["projects"][key],
                if allow { "trusted" } else { "untrusted" }
            );
            assert_eq!(saved["projects"][other], projects[other]);
            let after = visible(&cwd);
            let neighbor = visible(&sibling);
            assert_eq!((after, neighbor), (allow, index >= 4));
            rows.push(vec![
                index as u64,
                allow.into(),
                before.into(),
                after.into(),
                neighbor.into(),
            ]);
        }
    }
    design::observe("folderTrust.json", &rows);
}

#[test]
fn azure_relogin_updates_only_the_requested_deployment() {
    for service in ["azure", "azure-claude"] {
        let f = Fixture::new();
        let login = |extra: &[&str]| {
            let mut args = vec!["login", service, "--resource", "demo"];
            args.extend_from_slice(extra);
            f.save(&args, "fake-azure-key");
        };
        login(&["--deployment", "blue"]);
        let mut config = f.read("config.json");
        let id = config["active_connection"].as_str().unwrap().to_owned();
        config["max_output_tokens"] = json!(3210);
        fs::write(f.home.path().join("config.json"), config.to_string()).unwrap();
        login(&["--default", "--deployment", "green"]);
        let updated = f.read("config.json");
        assert_eq!(updated["active_connection"], id);
        assert_eq!(updated["model"], "green");
        assert_eq!(updated["connections"][&id]["config"]["model"], "green");
        assert_eq!(updated["max_output_tokens"], 3210);
        login(&["--default"]);
        assert_eq!(f.read("config.json")["model"], "green");
        f.save(&["login", "bedrock", "--default"], "fake-aws-key");
        login(&["--default", "--deployment", "blue"]);
        let restored = f.read("config.json");
        assert_eq!(restored["active_connection"], id);
        assert_eq!(restored["model"], "blue");
        assert_eq!(restored["max_output_tokens"], 3210);
        assert_eq!(restored["connections"].as_object().unwrap().len(), 3);
    }
}

#[test]
fn first_direct_key_replaces_an_uncredentialed_regional_endpoint() {
    for (service, provider, base, key, label) in [
        (
            "anthropic",
            "anthropic",
            "https://bedrock-runtime.eu-west-1.amazonaws.com.example.com/anthropic",
            "AWS_BEARER_TOKEN_BEDROCK",
            "Current connection",
        ),
        (
            "anthropic",
            "anthropic",
            "https://bedrock-runtime.eu-west-1.amazonaws.com/anthropic",
            "AWS_BEARER_TOKEN_BEDROCK",
            "Amazon Bedrock",
        ),
        (
            "openai",
            "openai-responses",
            "https://demo.openai.azure.com/openai/v1",
            "AZURE_OPENAI_API_KEY",
            "Azure OpenAI",
        ),
    ] {
        let f = Fixture::new();
        let old = json!({"provider":provider,"api_base":base,"api_key_env":key,"model":"regional"});
        fs::write(f.home.path().join("config.json"), old.to_string()).unwrap();
        f.save(&["login", service], "direct-fake-key");
        let cfg = f.read("config.json");
        assert_eq!(cfg["provider"], provider);
        assert!(cfg.get("api_base").is_none() && cfg.get("api_key_env").is_none());
        assert_eq!(cfg["connections"]["current"]["config"], old);
        assert_eq!(cfg["connections"]["current"]["name"], label);
        assert!(!cfg.to_string().contains("direct-fake-key"));
    }
}

#[test]
fn regional_inputs_are_validated_before_secret_storage() {
    let f = Fixture::new();
    let long = "a".repeat(64);
    let long_region = format!("us-{}-1", "a".repeat(59));
    for args in [
        vec!["azure", "--resource", &long],
        vec!["azure", "--resource", "demo", "--deployment", " "],
        vec![
            "azure-claude",
            "--resource",
            "demo",
            "--deployment",
            "prod\nother",
        ],
        vec!["bedrock", "--region", "us-east-1.example.com"],
        vec!["bedrock-openai", "--region", &long_region],
    ] {
        let mut child = f
            .cmd(&["login"])
            .args(&args)
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        writeln!(child.stdin.take().unwrap(), "fake-key").unwrap();
        let out = child.wait_with_output().unwrap();
        assert!(!out.status.success(), "{args:?}");
        assert!(!f.home.path().join("auth.json").exists());
        assert!(!f.home.path().join("config.json").exists());
    }
}

#[test]
fn regional_templates_must_be_resolved_before_discovery() {
    let f = Fixture::new();
    for (base, place) in [
        ("https://{resource}.openai.azure.com/openai/v1", "resource"),
        (
            "https://{resource}.services.ai.azure.com/anthropic",
            "resource",
        ),
        (
            "https://bedrock-runtime.{region}.amazonaws.com/anthropic",
            "region",
        ),
    ] {
        let child = f
            .cmd(&["--api-base", base, "models"])
            .env("HTTPS_PROXY", &f.base)
            .spawn()
            .unwrap();
        refused_without_request(&f, child, place);
    }
    assert!(!f.home.path().join("models.json").exists());
}

#[test]
fn check_reuses_only_the_selected_azure_resource_and_provider() {
    for (service, key) in [
        ("azure", "AZURE_OPENAI_API_KEY"),
        ("azure-claude", "ANTHROPIC_FOUNDRY_API_KEY"),
    ] {
        let f = Fixture::new();
        f.save(
            &[
                "login",
                service,
                "--resource",
                "demo",
                "--deployment",
                "my-deploy",
            ],
            "private-key",
        );
        let cfg = f.read("config.json");
        let base = cfg["api_base"].as_str().unwrap();
        // A matching profile with an unavailable key should name the missing key.
        fs::rename(
            f.home.path().join("auth.json"),
            f.home.path().join("backup"),
        )
        .unwrap();
        for extra in [vec![], vec!["--api-base", base]] {
            let child = f
                .cmd(&["check", service])
                .args(extra)
                .env("HTTPS_PROXY", &f.base)
                .spawn()
                .unwrap();
            refused_without_request(&f, child, &format!("Missing {key}"));
        }
        fs::rename(
            f.home.path().join("backup"),
            f.home.path().join("auth.json"),
        )
        .unwrap();
        let different_api = if service == "azure" {
            "anthropic"
        } else {
            "openai-responses"
        };
        let child = f
            .cmd(&["check", service, "--provider", different_api])
            .env("HTTPS_PROXY", &f.base)
            .spawn()
            .unwrap();
        refused_without_request(&f, child, "--api-base");
        let changed = base.replace("demo.", "other.");
        let child = f
            .cmd(&["check", service, "--api-base", &changed])
            .env("HTTPS_PROXY", &f.base)
            .spawn()
            .unwrap();
        refused_without_request(&f, child, &format!("--api-key-env {key}"));
        let child = f
            .cmd(&[
                "check",
                service,
                "--provider",
                "openai-chat",
                "--api-base",
                &f.base,
            ])
            .spawn()
            .unwrap();
        let req = f.request("/models");
        assert!(header(&req, "Authorization").is_none() && header(&req, "x-api-key").is_none());
        reply(req, 200, json!({"data":[]}));
        assert!(!child.wait_with_output().unwrap().status.success());
        assert_eq!(f.read("config.json"), cfg);
    }
}

#[test]
fn regional_endpoint_overrides_require_a_key_without_forwarding_inherited_credentials() {
    let f = Fixture::new();
    for (service, base, key) in [
        (
            "azure",
            "https://demo.openai.azure.com/openai/v1",
            "AZURE_OPENAI_API_KEY",
        ),
        (
            "azure",
            "https://DEMO.openai.azure.com.:443/openai/v1/",
            "AZURE_OPENAI_API_KEY",
        ),
        (
            "azure-claude",
            "https://demo.services.ai.azure.com/anthropic",
            "ANTHROPIC_FOUNDRY_API_KEY",
        ),
        (
            "bedrock",
            "https://bedrock-runtime.us-east-1.amazonaws.com/anthropic",
            "AWS_BEARER_TOKEN_BEDROCK",
        ),
        (
            "bedrock-openai",
            "https://bedrock-runtime.eu-north-1.amazonaws.com/openai/v1",
            "AWS_BEARER_TOKEN_BEDROCK",
        ),
    ] {
        let child = f
            .cmd(&["check", service, "--api-base", base])
            .env("HTTPS_PROXY", &f.base)
            .env(key, "old-account")
            .spawn()
            .unwrap();
        refused_without_request(&f, child, &format!("--api-key-env {key}"));
    }
}

fn regional_discovery(f: &Fixture, cfg: &Value, suffix: &str, model: &str) {
    let base = format!("{}{suffix}", f.base);
    let messages = suffix == "/anthropic";
    let path = if messages {
        "/anthropic/v1/models?limit=1000"
    } else {
        "/openai/v1/models"
    };
    for explicit in [false, true] {
        let mut cmd = f.cmd(&["--api-base", &base]);
        if explicit {
            cmd.args(["--api-key-env", cfg["api_key_env"].as_str().unwrap()]);
        }
        let child = cmd.arg("models").spawn().unwrap();
        let req = f.request(path);
        assert_eq!(
            header(&req, "Authorization"),
            (explicit && !messages).then_some("Bearer fake-regional-key")
        );
        assert_eq!(
            header(&req, "x-api-key"),
            (explicit && messages).then_some("fake-regional-key")
        );
        reply(
            req,
            200,
            json!({"data":[{"id":model,"display_name":"Regional","max_input_tokens":43210}]}),
        );
        assert_eq!(success(child), format!("{model}  (Regional)\n"));
        assert_eq!(
            f.read("models.json")["models"][model]["context_window"],
            43210
        );
    }
    assert_eq!(f.read("config.json"), *cfg);
}

#[test]
fn regional_presets_send_the_selected_model_and_service_key() {
    for (service, host, suffix, model, path) in [
        (
            "azure",
            "demo.openai.azure.com",
            "/openai/v1",
            "prod",
            "/responses",
        ),
        (
            "azure-claude",
            "demo.services.ai.azure.com",
            "/anthropic",
            "claude-opus-5-5",
            "/v1/messages",
        ),
        (
            "bedrock",
            "bedrock-runtime.eu-west-1.amazonaws.com",
            "/anthropic",
            "global.anthropic.claude-opus-5-5",
            "/v1/messages",
        ),
        (
            "bedrock-openai",
            "bedrock-runtime.eu-west-1.amazonaws.com",
            "/openai/v1",
            "openai.gpt-oss-120b-1:0",
            "/chat/completions",
        ),
    ] {
        let f = Fixture::new();
        let mut command = f.cmd(&["login", service]);
        if service.starts_with("azure") {
            command.args(["--resource", "demo"]);
            if service == "azure" {
                command.args(["--deployment", "prod"]);
            }
        }
        let mut child = command
            .env("AWS_REGION", format!("us-{}-1", "a".repeat(59)))
            .env("AWS_DEFAULT_REGION", "eu-west-1")
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        writeln!(child.stdin.take().unwrap(), "fake-regional-key").unwrap();
        assert!(!success(child).contains("fake-regional-key"));
        let mut cfg = f.read("config.json");
        assert_eq!(cfg["api_base"], format!("https://{host}{suffix}"));
        regional_discovery(&f, &cfg, suffix, model);
        // A missing preset key should reopen setup before accepting a prompt.
        let auth = f.home.path().join("auth.json");
        let backup = f.home.path().join("old-auth.json");
        fs::rename(&auth, &backup).unwrap();
        let mut t = Terminal::open(&f, &[]);
        t.wait("Set up Coder");
        t.send("\x1b");
        t.wait("Ask anything");
        t.finish();

        // Substitute the loopback host while keeping the preset path and key name.
        cfg["api_base"] = json!(format!("{}{suffix}", f.base));
        fs::write(f.home.path().join("config.json"), cfg.to_string()).unwrap();
        if service == "azure" {
            let child = f.cmd(&["-p", "anonymous"]).spawn().unwrap();
            let req = f.request(&format!("{suffix}{path}"));
            assert!(header(&req, "Authorization").is_none());
            reply(req, 200, text("ok"));
            success(child);
        }
        fs::rename(&backup, &auth).unwrap();
        let child = f.cmd(&["-p", "check"]).spawn().unwrap();
        let mut req = f.request(&format!("{suffix}{path}"));
        let sent = body(&mut req);
        assert_eq!(sent["model"], model);
        if path == "/v1/messages" {
            assert_eq!(header(&req, "x-api-key"), Some("fake-regional-key"));
            assert!(header(&req, "Authorization").is_none());
            reply(
                req,
                200,
                json!({"stop_reason":"end_turn","content":[{"type":"text","text":"ok"}]}),
            );
        } else {
            assert_eq!(
                header(&req, "Authorization"),
                Some("Bearer fake-regional-key")
            );
            if path == "/responses" {
                assert_eq!(sent["store"], false);
                reply(req, 200, text("ok"));
            } else {
                reply(
                    req,
                    200,
                    json!({"choices":[{"message":{"role":"assistant","content":"ok"},"finish_reason":"stop"}]}),
                );
            }
        }
        assert_eq!(success(child), "ok\n");
    }
}
