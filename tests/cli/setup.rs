//! Drive first-run and account prompts through the real terminal event loop.

// Rust guideline compliant 2026-08-12

use super::terminal::Terminal;
use super::*;

#[test]
fn first_run_respects_folder_choice_and_uses_azure_deployment_immediately() {
    let f = Fixture::new();
    let mut t = Terminal::open(&f, &["--allow-bash"]);
    t.wait("Do you trust");
    t.send("\x1b[B\r");
    // Submit several fields together. A pasted key must never reach the composer.
    t.send("\x1b[B\x1b[B\x1b[B\razure openai\rcontoso-ai\r\x15prod-gpt\r\x1b[200~ /fake-private-key\n\x1b[201~\r");
    t.wait("Ask anything");
    assert!(!t.finish().contains("fake-private-key"));
    let dir = f.home.path();
    let root = fs::canonicalize(dir).unwrap();
    assert_eq!(
        f.read("config.json")["projects"][root.to_str().unwrap()],
        "untrusted"
    );
    assert_eq!(
        f.read("auth.json")["api_keys"]["AZURE_OPENAI_API_KEY"],
        "/fake-private-key"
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
    t.send("\x1b[B\r\x1b[200~cancelled-key\x1b[201~");
    t.wait("•");
    t.send("\x1b");
    t.wait("Ask anything");
    assert!(!f.home.path().join("auth.json").exists());
    t.send("/login openai\r\x1b[200~first-private-key\x1b[201~\r");
    t.wait("saved in");
    t.send("/login\r\x1b[B\x1b[B\r\x1b[200~second-private-key\x1b[201~\r");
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
    t.send("\x1b[B\x1b[B\r\x1b[200~replacement-anthropic-key\x1b[201~\r");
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
