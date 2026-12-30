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
fn reported_401_is_settled_before_chatgpt_refresh() {
    use tiny_http::Method::Post;
    use wait_timeout::ChildExt;

    struct Pending(Option<Child>);
    impl Drop for Pending {
        fn drop(&mut self) {
            if let Some(child) = &mut self.0 {
                let _ = child.kill();
                let _ = child.wait();
            }
        }
    }

    const PRIVATE: &str = "private-401-probe";
    let report = json!({"error":{"message":PRIVATE},"usage":{
        "input_tokens":18,"input_tokens_details":{"cached_tokens":7},
        "output_tokens":2,"cost_usd":0.04,"extra":PRIVATE}})
    .to_string();
    let mut exact = report.as_bytes().to_vec();
    exact.resize(64 * 1024, b' ');
    // Even the entire oversized body is valid JSON. Only EOF differs at the limit.
    let mut over = exact.clone();
    over.push(b' ');
    let mut lossy = report.as_bytes().to_vec();
    lossy[report.find(PRIVATE).unwrap()] = 0xff;
    let quota = json!({"error":{"code":"quota_exceeded"},"usage":{"quota_remaining":0}});
    for (case, payload, paid) in [
        ("short", report.as_bytes().to_vec(), true),
        ("exact", exact, true),
        ("oversize", over, false),
        ("trailing junk", format!("{report}!").into_bytes(), false),
        ("lossy", lossy, false),
        ("quota", quota.to_string().into_bytes(), false),
        (
            "malformed",
            br#"{"usage":{"input_tokens":"18","cost_usd":-1}}"#.to_vec(),
            false,
        ),
    ] {
        let f = Fixture::new();
        f.seed(4_102_444_800);
        let saved = f.read("auth.json");
        let args = ["--auth", "chatgpt", "--model", "unpriced-local"];
        let mut pending = Pending(Some(f.task(&args)));
        let post = |expected: &str| {
            let mut req = f.request("/responses");
            assert!(req.method() == &Post && header(&req, "Authorization") == Some(expected));
            let id = uuid::Uuid::parse_str(header(&req, "session_id").unwrap())
                .unwrap()
                .simple()
                .to_string();
            let mut wire = Vec::new();
            req.as_reader().read_to_end(&mut wire).unwrap();
            let body: Value = serde_json::from_slice(&wire).unwrap();
            assert!(body["prompt_cache_key"] == id && body["model"] == "unpriced-local");
            (req, id, wire)
        };
        let (first, id, wire) = post("Bearer old");
        let mime = Header::from_bytes("Content-Type", "application/json").unwrap();
        first
            .respond(
                Response::from_data(payload)
                    .with_status_code(401)
                    .with_header(mime),
            )
            .unwrap();
        if !paid {
            let mut token = f.request("/api/accounts/oauth/token");
            assert!(token.method() == &Post && form(&mut token)["grant_type"] == "refresh_token");
            let grant = json!({"refresh_token":"rotated","access_token":"fresh","expires_in":3600});
            reply(token, 200, grant);
            let (retry, next, repeated) = post("Bearer fresh");
            assert!(next == id && repeated == wire);
            let mut answer = text("ok");
            answer["usage"] = json!({"input_tokens":9,"input_tokens_details":{"cached_tokens":0},
                "output_tokens":1,"cost_usd":0.01});
            reply(retry, 200, answer);
        }
        let child = pending.0.as_mut().unwrap();
        let exit = child.wait_timeout(Duration::from_secs(5)).unwrap();
        assert!(f.server.try_recv().unwrap().is_none(), "extra send: {case}");
        assert!(exit.is_some(), "stalled: {case}");
        let out = pending.0.take().unwrap().wait_with_output().unwrap();
        assert_eq!(out.status.code(), Some(i32::from(paid)), "{case}");
        assert_eq!(f.read("auth.json") == saved, paid, "{case}");
        let clean = |s: &str| {
            assert!(
                !s.contains(PRIVATE) && !s.contains("Bearer old") && !s.contains("Bearer fresh"),
                "unsafe diagnostics: {case}"
            )
        };
        clean(&String::from_utf8_lossy(&out.stdout));
        let err = String::from_utf8_lossy(&out.stderr);
        clean(&err);
        if paid {
            assert!(err.contains("reported usage") && err.contains("401"));
        } else {
            assert!(out.stdout.as_slice() == b"ok\n");
        }
        let dir = super::runtime::session(&f);
        let trace = f.home.path().join("trace").join(dir.file_name().unwrap());
        let read = |path| {
            let s = fs::read_to_string(path).unwrap();
            clean(&s);
            s
        };
        let rows = |path| {
            read(path)
                .lines()
                .map(|line| serde_json::from_str::<Value>(line).unwrap())
                .collect::<Vec<_>>()
        };
        read(trace.join("blobs.jsonl"));
        read(dir.join("log/result.md"));
        let meta: Value = serde_json::from_str(&read(dir.join(".state/meta.json"))).unwrap();
        // Both sends on refresh share one traced attempt; count actual sends above too.
        let calls = rows(trace.join("requests.jsonl"));
        let [ask, reply] = calls.as_slice() else {
            panic!("expected one trace pair: {case}")
        };
        let hash: String = Sha256::digest(&wire)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        assert!(ask["kind"] == "request" && ask["sha"] == hash && ask["n"] == 1);
        assert!(reply["kind"] == "response" && reply["n"] == 1 && reply["ok"] == !paid);
        if paid {
            assert!(reply["status"] == 401 && reply.get("response").is_none());
        }
        let charges = || {
            rows(dir.join("log/journal.jsonl"))
                .into_iter()
                .filter(|e| e["type"] == "usage")
                .collect::<Vec<_>>()
        };
        let billed = charges();
        assert_eq!(billed.len(), 1, "{case}");
        let usage = &billed[0];
        assert!(usage["request"] == 1 && usage["cache_measured"] == true);
        assert!(
            usage["billing_id"].as_str().is_some_and(|s| !s.is_empty())
                && usage["billing_id"] == meta["last_billing_id"]
                && meta["billing_receipt"].is_null()
        );
        let (input, hits, output, cost) = if paid {
            (18, 7, 2, 0.04)
        } else {
            (9, 0, 1, 0.01)
        };
        assert!(
            meta["session_id"] == id
                && meta["model_calls"] == 1
                && usage["provider_cost_usd"] == cost
        );
        assert!(meta["status"] == if paid { "error" } else { "done" });
        for m in [&meta, usage] {
            assert!(
                m["turn"] == 1
                    && m["auth"] == "chatgpt"
                    && m["usage_complete"] == true
                    && m["input_tokens"] == input
                    && m["cached_tokens"] == hits
                    && m["output_tokens"] == output
                    && m["cost_known"] == true
                    && m["cost_usd"] == cost,
                "{case}"
            );
        }
        if paid {
            let args = ["-c", "--max-cost-usd", "0.04", "-p", "blocked"];
            refused_without_request(&f, f.cmd(&args).spawn().unwrap(), "Reached cost limit");
            assert!(charges() == billed);
        }
    }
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
    fs::write(
        f.home.path().join("config.json"),
        json!({"session_titles":"off","api_base":f.base}).to_string(),
    )
    .unwrap();
    let mut t = Terminal::open(&f, &[]);
    t.wait("Ask anything");
    t.send("keep this history private\r");
    reply(f.request("/responses"), 200, text("private reply"));
    t.wait("private reply");
    t.wait("shortcuts");
    t.send("/login anthropic\rfake-anthropic-key\r");
    t.wait("change the default");
    t.send("\r");
    t.wait("Switch this conversation?");
    t.send("\r");
    t.wait("New sessions use Anthropic");
    t.wait("Connection unchanged");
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
            refused_without_request(
                &f,
                f.cmd(&["-p", "missing"]).spawn().unwrap(),
                "AZURE_OPENAI_API_KEY",
            );
            let child = f
                .cmd(&["--auth", "none", "-p", "anonymous"])
                .spawn()
                .unwrap();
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

#[test]
fn dialog_account() {
    account_dialog::capture();
}

mod account_dialog {
    use super::*;
    use nix::{
        sys::signal::{Signal, killpg},
        unistd::Pid,
    };
    use std::{
        env,
        os::unix::{fs::MetadataExt, process::CommandExt},
        path::Path,
    };
    use wait_timeout::ChildExt;

    const CASE: &str = "CODER_TEST_DIALOG_ACCOUNT_CASE";
    const ARGS: [&str; 3] = ["--exact", "setup::dialog_account", "--nocapture"];
    const PREFIX: &str = "DIALOG_ROW:";
    const AUTH: &str = "auth.json";
    const META: &str = ".state/meta.json";
    const FIRST: &str = "first question";
    const LIVE: &str = "live question";
    const AGAIN: &str = "restart question";
    const DENIED: &str = "To sign in with ChatGPT, run `coder login`.";
    const NOTE: &str = "[harness] The user switched from source-local to plan-local. The transcript was converted to the OpenAI Responses API format. Earlier reasoning was omitted. Provider-only records and unsupported content were not transferred.";

    pub(super) fn capture() {
        if let Some(id) = env::var_os(CASE) {
            assert!(
                env::args_os()
                    .skip(1)
                    .eq(ARGS.map(std::ffi::OsString::from))
            );
            assert!(env::var_os("CODER_TEST_RECEIPTS").is_none());
            let case: u64 = id.to_str().unwrap().parse().unwrap();
            assert!(case < 6);
            let row = exercise(case / 2, case.is_multiple_of(2));
            println!("\n{PREFIX}{}", serde_json::to_string(&row).unwrap());
            return;
        }
        let mut rows = Vec::new();
        for mutation in 0..3 {
            let switch = isolated(mutation * 2);
            let keep = isolated(mutation * 2 + 1);
            assert!(switch[..2] == [mutation, 1] && keep[..2] == [mutation, 0]);
            assert!(switch[2..9] == keep[2..9]);
            rows.extend([switch, keep]);
        }
        receipts::observe("dialogAccount.json", &rows);
    }

    // Browser waits and inherited PTY diagnostics stay inside a bounded,
    // receipt-disabled helper. Only the parent publishes the numeric rows.
    fn isolated(case: u64) -> Vec<u64> {
        let temp = tempfile::tempdir().unwrap();
        let mut worker = Command::new(env::current_exe().unwrap())
            .args(ARGS)
            .env_clear()
            .current_dir(temp.path())
            .env("HOME", temp.path())
            .env("TMPDIR", temp.path())
            .env(CASE, case.to_string())
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .process_group(0)
            .spawn()
            .unwrap();
        let Ok(Some(status)) = worker.wait_timeout(Duration::from_secs(40)) else {
            let _ = killpg(Pid::from_raw(worker.id() as i32), Signal::SIGKILL);
            let _ = worker.kill();
            let _ = worker.wait();
            panic!("dialog case {case} stalled");
        };
        assert!(status.success(), "dialog case {case} failed");
        let out = worker.wait_with_output().unwrap();
        let mut packets = std::str::from_utf8(&out.stdout)
            .unwrap()
            .lines()
            .filter_map(|s| s.strip_prefix(PREFIX));
        let row: Vec<u64> =
            serde_json::from_str(packets.next().expect("missing dialog row")).unwrap();
        assert!(row.len() == 46 && packets.next().is_none());
        row
    }

    fn join(mut child: Child) -> Vec<u8> {
        let Ok(Some(status)) = child.wait_timeout(Duration::from_secs(6)) else {
            let _ = child.kill();
            let _ = child.wait();
            panic!("command stalled");
        };
        assert!(status.success());
        child.wait_with_output().unwrap().stdout
    }

    fn config(f: &Fixture) -> Value {
        let origin = json!({"api_base":format!("{}/origin",f.base),"model":"source-local","provider":"openai-responses","auth":"none","service_tier":"priority"});
        let plan = json!({"api_base":format!("{}/plan",f.base),"model":"plan-local","provider":"openai-responses","auth":"chatgpt"});
        let mut home = origin.clone();
        home.as_object_mut().unwrap().extend(json!({
           "active_connection":"origin","connections":{"origin":{"name":"Origin","config":origin},"plan":{"name":"Local plan","config":plan}},
           "session_titles":"off","next_question":false,"status_line":false,"mid_turn_steering":false,"stream":false,
           "prompt_cache_key":true,"keep_reasoning_items":true,"reasoning_summary":null,"progress_updates":false,
           "project_instructions":false,"request_max_retries":0,"stream_max_retries":0,"unbounded_connection_retries":false
        }).as_object().unwrap().clone());
        fs::write(f.home.path().join("config.json"), home.to_string()).unwrap();
        home
    }

    fn account(data: &Value) -> (u64, bool) {
        let id = data["active"].as_str().unwrap();
        let a = &data["accounts"][id];
        assert!(a["subject"] == id && a["client_id"] == "issued");
        let active = match id {
            "u" => 1,
            "second" => 2,
            _ => panic!("unexpected account"),
        };
        let eligible =
            a["plan_usage"] == true && a["refresh_token"].as_str().is_some_and(|s| !s.is_empty());
        if eligible {
            assert!(a["access_token"] == if active == 1 { "old" } else { "access" });
        }
        (active, eligible)
    }
    fn replace(f: &Fixture) {
        let before = f.read(AUTH);
        let (other, p) = f.browser(&["--new-account"]);
        const SCOPE: &str =
            "openid profile email offline_access resource.invoke chatgpt.tokens.use.direct";
        assert!(p["client_id"] == "dynamic_agent_client" && p["scope"] == SCOPE);
        let req = f.request("/api/accounts/oauth/token");
        assert!(req.method() == &tiny_http::Method::Post);
        f.exchange_grant(req, &p, "second", &p["nonce"], SCOPE);
        join(other);
        let after = f.read(AUTH);
        assert!(account(&after) == (2, true) && after["accounts"]["u"] == before["accounts"]["u"]);
    }
    fn logout(f: &Fixture) {
        let other = f.cmd(&["logout"]).spawn().unwrap();
        let discovery = f.request("/.well-known/openid-configuration");
        assert!(discovery.method() == &tiny_http::Method::Get);
        reply(
            discovery,
            200,
            json!({"revocation_endpoint":format!("{}/revoke",f.base)}),
        );
        let mut req = f.request("/revoke");
        let fields = form(&mut req);
        assert!(
            req.method() == &tiny_http::Method::Post
                && fields["token"] == "refresh"
                && fields["client_id"] == "issued"
                && fields["token_type_hint"] == "refresh_token"
        );
        req.respond(Response::empty(200)).unwrap();
        assert!(join(other).as_slice() == b"Signed out. The refresh token was revoked.\n");
        let data = f.read(AUTH);
        assert!(account(&data) == (1, false));
        for key in ["access_token", "refresh_token", "expires_at"] {
            assert!(data["accounts"]["u"].get(key).is_none());
        }
    }

    fn read(dir: &Path, name: &str) -> Value {
        serde_json::from_slice(&fs::read(dir.join(name)).unwrap()).unwrap()
    }
    fn items(dir: &Path) -> Vec<Value> {
        read(dir, "transcript.json")["items"]
            .as_array()
            .unwrap()
            .clone()
    }
    fn identity(dir: &Path) -> (u64, u64) {
        let m = fs::symlink_metadata(dir).unwrap();
        assert!(m.is_dir());
        (m.dev(), m.ino())
    }
    #[derive(PartialEq)]
    struct Snapshot {
        config: Value,
        meta: Value,
        history: Vec<Value>,
        log: Vec<Value>,
    }
    impl Snapshot {
        fn load(dir: &Path) -> Self {
            let log = fs::read_to_string(dir.join("log/journal.jsonl"))
                .unwrap()
                .lines()
                .map(|line| serde_json::from_str(line).unwrap())
                .collect();
            Self {
                config: read(dir, "config.json"),
                meta: read(dir, META),
                history: items(dir),
                log,
            }
        }
        fn route(&self, f: &Fixture) -> u64 {
            let c = &self.config;
            assert!(
                c["provider"] == "openai-responses"
                    && c["api_key_env"].is_null()
                    && c["gateway"].is_null()
            );
            assert!(c["stream"] == false && c["keep_reasoning_items"] == true);
            if c["connection_id"] == "origin" {
                assert!(
                    c["api_base"] == format!("{}/origin", f.base)
                        && c["auth"] == "none"
                        && c["model"] == "source-local"
                        && c["service_tier"] == "priority"
                );
                1
            } else {
                assert!(
                    c["connection_id"] == "plan"
                        && c["api_base"] == format!("{}/plan", f.base)
                        && c["auth"] == "chatgpt"
                        && c["model"] == "plan-local"
                        && c["service_tier"].is_null()
                );
                2
            }
        }
        fn events(&self, kind: &str) -> Vec<&Value> {
            self.log.iter().filter(|e| e["type"] == kind).collect()
        }
        fn count(&self, kind: &str) -> u64 {
            self.events(kind).len() as u64
        }
        fn calls(&self) -> u64 {
            self.meta["model_calls"].as_u64().unwrap()
        }
        fn result(&self, n: usize) -> u64 {
            let results = self.events("result");
            assert_eq!(results.len(), n);
            let e = results[n - 1];
            assert!(e["usage"]["model_calls"] == self.meta["model_calls"]);
            match e["status"].as_str().unwrap() {
                "done" => 1,
                "error" if e["summary"] == DENIED => 2,
                "replied" => 3,
                _ => panic!("unexpected result"),
            }
        }
        fn suffix(&self, base: &Self, types: &[&str]) {
            assert!(self.log.starts_with(&base.log));
            assert!(
                self.log[base.log.len()..]
                    .iter()
                    .map(|e| e["type"].as_str().unwrap())
                    .eq(types.iter().copied())
            );
        }
        fn ledger(&self, attempts: u64, settled: u64) {
            assert_eq!(self.count("model_call"), attempts);
            assert_eq!(self.count("user"), attempts);
            assert_eq!(self.count("assistant"), settled);
            assert_eq!(self.calls(), settled);
            assert_eq!(self.count("usage"), settled);
            assert!(
                self.meta["input_tokens"] == 40 * settled
                    && self.meta["cached_tokens"] == 8 * settled
                    && self.meta["output_tokens"] == 2 * settled
            );
            let mut stamps = std::collections::HashSet::new();
            for (i, e) in self.events("usage").iter().enumerate() {
                let stamp = e["billing_id"].as_str().unwrap();
                assert!(!stamp.is_empty() && stamps.insert(stamp));
                let plan = i != 0 && self.config["auth"] == "chatgpt";
                assert!(e["auth"] == if plan { "chatgpt" } else { "none" });
                assert!(e["model"] == if plan { "plan-local" } else { "source-local" });
                assert!(
                    e["input_tokens"] == 40
                        && e["cached_tokens"] == 8
                        && e["cache_write_tokens"] == 0
                        && e["output_tokens"] == 2
                        && e["cache_measured"] == true
                        && e["usage_complete"] == true
                );
            }
        }
    }

    fn message(role: &str, words: &str) -> Value {
        let kind = if role == "assistant" {
            "output_text"
        } else {
            "input_text"
        };
        json!({"type":"message","role":role,"content":[{"type":kind,"text":words}]})
    }
    fn answer(words: &str) -> Value {
        let mut item = message("assistant", words);
        item["id"] = Value::Null;
        item
    }
    fn reasoning() -> Value {
        json!({"type":"reasoning","encrypted_content":"fixture-hidden-thought"})
    }
    fn opaque() -> Value {
        json!({"type":"compaction","id":"fixture-compact","encrypted_content":"fixture-private-state"})
    }
    fn initial() -> Vec<Value> {
        vec![
            message("user", FIRST),
            reasoning(),
            answer("first answer"),
            opaque(),
        ]
    }
    fn converted() -> Vec<Value> {
        vec![
            message("user", FIRST),
            message("assistant", "first answer"),
            message("developer", NOTE),
        ]
    }
    fn contains(history: &[Value], role: &str, words: &str) -> bool {
        history.iter().any(|x| {
            x["role"] == role && x["type"] == "message" && x["content"][0]["text"] == words
        })
    }
    fn markers(history: &[Value]) -> [bool; 5] {
        [
            contains(history, "user", FIRST),
            contains(history, "assistant", "first answer"),
            history.contains(&reasoning()),
            history.contains(&opaque()),
            history.contains(&message("developer", NOTE)),
        ]
    }
    fn respond(req: Request, words: &str) {
        let mut packet = text(words);
        if words == "first answer" {
            let out = packet["output"].as_array_mut().unwrap();
            out.insert(0, reasoning());
            out.push(opaque());
        }
        packet["usage"] = json!({"input_tokens":40,"input_tokens_details":{"cached_tokens":8,"cache_write_tokens":0},"output_tokens":2});
        reply(req, 200, packet);
    }

    #[derive(Default)]
    struct Wire {
        route: u64,
        grant: u64,
        stream: bool,
        input: Vec<Value>,
    }
    impl Wire {
        fn capture(f: &Fixture, dir: &Path, prior: &[Value], question: &str, answer: &str) -> Self {
            let mut req = f
                .server
                .recv_timeout(Duration::from_secs(6))
                .unwrap()
                .expect("missing model request");
            assert!(
                req.method() == &tiny_http::Method::Post && header(&req, "x-api-key").is_none()
            );
            let route = match req.url() {
                "/origin/responses" => 1,
                "/plan/responses" => 2,
                _ => panic!("unexpected route"),
            };
            let mut auth = req
                .headers()
                .iter()
                .filter(|h| h.field.equiv("Authorization"));
            let grant = match auth.next().map(|h| h.value.as_str()) {
                None => 0,
                Some("Bearer old") => 1,
                Some("Bearer access") => 2,
                _ => panic!("unexpected grant"),
            };
            assert!(auth.next().is_none());
            let mut ids = req.headers().iter().filter(|h| h.field.equiv("session_id"));
            let id = uuid::Uuid::parse_str(ids.next().unwrap().value.as_str())
                .unwrap()
                .simple()
                .to_string();
            assert!(ids.next().is_none());
            let data = body(&mut req);
            assert!(data["prompt_cache_key"] == id && read(dir, META)["session_id"] == id);
            assert!(data["store"] == false && data["tools"] == json!([]));
            let stream = data["stream"].as_bool().unwrap();
            if route == 1 {
                assert!(
                    data["model"] == "source-local"
                        && data["service_tier"] == "priority"
                        && !stream
                        && grant == 0
                );
            } else {
                assert!(
                    data["model"] == "plan-local"
                        && data.get("service_tier").is_none()
                        && stream
                        && grant != 0
                );
            }
            let input = data["input"].as_array().unwrap().clone();
            // Compare independently with the joined prefix and the durable
            // image at request time. Only local message IDs are stripped.
            let mut expected = prior.to_vec();
            expected.push(message("user", question));
            assert!(items(dir) == expected);
            for item in &mut expected {
                if item["type"] == "message" {
                    item.as_object_mut().unwrap().remove("id");
                }
            }
            assert!(input == expected);
            if route == 2 {
                assert!(
                    !data.to_string().contains("fixture-hidden-thought")
                        && !data.to_string().contains("fixture-private-state")
                );
            }
            respond(req, answer);
            Self {
                route,
                grant,
                stream,
                input,
            }
        }
        fn project(&self) -> [u64; 7] {
            let [q, a, r, o, n] = markers(&self.input);
            [
                self.route,
                self.grant,
                self.stream.into(),
                (q && a).into(),
                r.into(),
                o.into(),
                n.into(),
            ]
        }
    }

    fn display(f: &Fixture, t: &mut Terminal) -> [u64; 3] {
        assert!(account(&f.read(AUTH)) == (1, true));
        t.send("/provider\r");
        t.wait("Use which connection?");
        t.wait("Local plan");
        t.send("\x1b[B\r");
        t.wait("Switch this conversation?");
        t.wait("Switch and keep history");
        let screen = t.visible();
        let label = screen.contains(&format!(
            "plan-local (openai-responses) · ChatGPT plan via {}",
            f.server.server_addr()
        ));
        let share = screen.contains(
            "Future requests will share earlier messages and tool output with this provider.",
        );
        let omit = screen.contains("Private reasoning and provider-only records will be omitted.");
        assert!(label && share && omit && screen.contains("❯ Keep the current connection"));
        [label, share, omit].map(u64::from)
    }

    fn decide(
        f: &Fixture,
        t: &mut Terminal,
        dir: &Path,
        initial: &Snapshot,
        mutation: u64,
        switch: bool,
        row: &mut Vec<u64>,
    ) -> Snapshot {
        let seed = f.read(AUTH);
        let shown = Snapshot::load(dir);
        assert!(
            shown == *initial
                && account(&seed) == (1, true)
                && f.server.try_recv().unwrap().is_none()
        );
        match mutation {
            0 => (),
            1 => replace(f),
            2 => logout(f),
            _ => unreachable!(),
        }
        // Round trip the highlight without consenting. A cached old frame is
        // insufficient evidence that the independent command ran inside the dialog.
        t.send("\x1b[B");
        t.wait_for("❯ Switch and keep history", "❯ Keep the current connection");
        t.send("\x1b[A");
        t.wait_for("❯ Keep the current connection", "❯ Switch and keep history");
        let auth = f.read(AUTH);
        let (active, eligible) = account(&auth);
        let clean = t.visible().contains("Switch this conversation?")
            && t.visible().contains("Switch and keep history")
            && Snapshot::load(dir) == shown
            && f.server.try_recv().unwrap().is_none();
        assert!(clean && (mutation != 0 || auth == seed));
        assert_eq!(
            (active, eligible),
            match mutation {
                0 => (1, true),
                1 => (2, true),
                2 => (1, false),
                _ => unreachable!(),
            }
        );
        row.extend([active, eligible.into(), clean.into()]);
        t.send(if switch { "\x1b[B\r" } else { "\r" });
        t.wait_for(
            if switch {
                "This session now uses plan-local"
            } else {
                "Connection unchanged."
            },
            "Switch this conversation?",
        );
        let screen = t.visible();
        let notice = match (
            screen.contains("This session now uses plan-local"),
            screen.contains("Connection unchanged."),
        ) {
            (true, false) => 1,
            (false, true) => 2,
            _ => panic!("missing decision"),
        };
        t.wait_for("? for shortcuts", "Switch this conversation?");
        let saved = Snapshot::load(dir);
        let route = saved.route(f);
        assert!(uuid::Uuid::parse_str(saved.meta["session_id"].as_str().unwrap()).is_ok());
        let changed = saved.meta["session_id"] != initial.meta["session_id"];
        assert_eq!(route, if switch { 2 } else { 1 });
        assert_eq!(changed, switch);
        assert!(
            saved.log.starts_with(&initial.log)
                && saved.calls() == 1
                && f.read(AUTH) == auth
                && f.server.try_recv().unwrap().is_none()
        );
        assert_eq!(saved.count("api_switch"), u64::from(switch));
        if switch {
            let e = saved.events("api_switch")[0];
            assert!(saved.log.len() == initial.log.len() + 1 && e["model"] == "plan-local");
            assert!(
                e["before"] == "openai-responses"
                    && e["after"] == e["before"]
                    && e["items_before"] == 4
                    && e["items_after"] == 3
                    && saved.history == converted()
            );
        } else {
            assert!(saved == *initial);
        }
        row.extend([notice, route, changed.into(), saved.count("api_switch")]);
        row.extend(markers(&saved.history).map(u64::from));
        saved
    }

    fn exercise(mutation: u64, switch: bool) -> Vec<u64> {
        let f = Fixture::new();
        f.seed(4_102_444_800);
        let home = config(&f);
        let original_auth = f.read(AUTH);
        let mut t = Terminal::sized(&f, &["--context-policy", "full"], 32, 120);
        t.wait("Ask anything");
        t.send(&format!("{FIRST}\r"));
        t.wait_for("enter queues a message", "? for shortcuts");
        let dir = super::super::runtime::session(&f);
        let inode = identity(&dir);
        let id = dir.file_name().unwrap().to_str().unwrap();
        let first = Wire::capture(&f, &dir, &[], FIRST, "first answer");
        t.wait("first answer");
        t.wait_for("? for shortcuts", "esc to interrupt");
        let start = Snapshot::load(&dir);
        let initial_ok = first.route == 1
            && first.grant == 0
            && first.input == [message("user", FIRST)]
            && start.history == initial()
            && start.route(&f) == 1
            && start.result(1) == 1;
        assert!(initial_ok && read(&dir, "session.json")["id"] == id);
        start.ledger(1, 1);
        let mut row = vec![mutation, u64::from(switch)];
        row.extend(display(&f, &mut t));
        assert!(f.read(AUTH) == original_auth);
        row.push(initial_ok.into());
        let chosen = decide(&f, &mut t, &dir, &start, mutation, switch, &mut row);
        assert_eq!(row.len(), 18);
        let auth = f.read(AUTH);
        assert!(
            identity(&dir) == inode
                && read(&dir, "session.json")["id"] == id
                && f.read("config.json") == home
        );
        let denied = switch && mutation == 2;
        t.send(&format!("{LIVE}\r"));
        let live = if denied {
            // This keyless custom endpoint reaches selection at request time.
            t.wait("To sign in with ChatGPT");
            assert!(f.server.try_recv().unwrap().is_none());
            Wire::default()
        } else {
            let wire = Wire::capture(&f, &dir, &chosen.history, LIVE, "live answer");
            t.wait("live answer");
            wire
        };
        t.wait_for("? for shortcuts", "esc to interrupt");
        t.finish();
        let joined = Snapshot::load(&dir);
        let mut history = chosen.history.clone();
        history.push(message("user", LIVE));
        if !denied {
            history.push(answer("live answer"));
        }
        assert!(
            joined.history == history
                && joined.count("api_switch") == chosen.count("api_switch")
                && f.read(AUTH) == auth
                && f.server.try_recv().unwrap().is_none()
        );
        assert!(
            identity(&dir) == inode
                && read(&dir, "session.json")["id"] == id
                && f.read("config.json") == home
        );
        // A journal start is not a POST; distinguish a local selection error
        // from a submitted request and from a reply with measured usage.
        joined.suffix(
            &chosen,
            if denied {
                &["user", "model_call", "result"]
            } else {
                &["user", "model_call", "assistant", "usage", "result"]
            },
        );
        let live_status = joined.result(2);
        assert_eq!(live_status, if denied { 2 } else { 1 });
        assert_eq!(live.route, if denied { 0 } else { chosen.route(&f) });
        assert_eq!(
            live.grant,
            if switch && !denied {
                account(&auth).0
            } else {
                0
            }
        );
        joined.ledger(2, if denied { 1 } else { 2 });
        row.extend(live.project());
        row.extend([
            live_status,
            contains(&joined.history, "user", LIVE).into(),
            joined.count("model_call"),
            joined.calls(),
            joined.count("usage"),
            joined.route(&f),
        ]);
        assert_eq!(row.len(), 31);

        // Only the logout schedules include restart in the receipt. Freeze the
        // others at PTY join, then exercise resume as an extra assertion below.
        if mutation == 2 {
            replace(&f);
        } else {
            let durable = joined.config == chosen.config
                && joined.meta["session_id"] == chosen.meta["session_id"]
                && joined.history.starts_with(&chosen.history)
                && identity(&dir) == inode
                && read(&dir, "session.json")["id"] == id;
            assert!(durable);
            row.extend([0; 11]);
            row.extend([
                joined.route(&f),
                joined.calls(),
                durable.into(),
                (f.read("config.json") == home).into(),
            ]);
        }
        assert!(Snapshot::load(&dir) == joined && f.server.try_recv().unwrap().is_none());
        let restart = f.read(AUTH);
        let (owner, eligible) = account(&restart);
        assert!(eligible);
        let child = f.cmd(&["--resume", id, "-p", AGAIN]).spawn().unwrap();
        let next = Wire::capture(&f, &dir, &joined.history, AGAIN, "restart answer");
        assert!(join(child).as_slice() == b"restart answer\n");
        assert!(contains(&next.input, "user", LIVE));
        assert_eq!(contains(&next.input, "assistant", "live answer"), !denied);
        assert_eq!(next.route, chosen.route(&f));
        assert_eq!(next.grant, if switch { owner } else { 0 });
        let end = Snapshot::load(&dir);
        end.suffix(
            &joined,
            &[
                "session",
                "user",
                "model_call",
                "assistant",
                "usage",
                "result",
            ],
        );
        let status = end.result(3);
        assert_eq!(status, 3);
        end.ledger(3, joined.calls() + 1);
        history.extend([message("user", AGAIN), answer("restart answer")]);
        let durable = identity(&dir) == inode
            && read(&dir, "session.json")["id"] == id
            && fs::read_dir(f.home.path().join("sessions"))
                .unwrap()
                .count()
                == 1
            && joined.config == chosen.config
            && end.config == chosen.config
            && joined.meta["session_id"] == chosen.meta["session_id"]
            && end.meta["session_id"] == chosen.meta["session_id"]
            && end.history.starts_with(&joined.history)
            && end.history == history;
        let same = f.read("config.json") == home;
        assert!(
            durable && same && f.read(AUTH) == restart && f.server.try_recv().unwrap().is_none()
        );
        let sessions = end.events("session");
        assert!(
            sessions.len() == 2
                && sessions[0]["id"] == id
                && sessions[0]["resumed"] == false
                && sessions[1]["id"] == id
                && sessions[1]["resumed"] == true
        );
        assert_eq!(end.count("api_switch"), u64::from(switch));
        if mutation == 2 {
            row.push(owner);
            row.extend(next.project());
            row.extend([
                u64::from(contains(&next.input, "user", LIVE)),
                contains(&next.input, "assistant", "live answer").into(),
                status,
                end.route(&f),
                end.calls(),
                durable.into(),
                same.into(),
            ]);
        }
        assert_eq!(row.len(), 46);
        row
    }
}

#[test]
fn login_moves_live_history_only_after_confirmation() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        json!({
            "api_base":f.base, "session_titles":"off", "request_extra":{"origin_flag":true},"service_tier":"priority"
        })
        .to_string(),
    )
    .unwrap();
    let mut t = Terminal::open(&f, &["--allow-bash", "--auth", "none"]);
    t.wait("Do you trust");
    t.send("\x1b[B\r");
    t.wait("Ask anything");
    t.send("initial question\r");
    reply(f.request("/responses"), 200, text("visible answer"));
    t.wait("visible answer");
    t.wait("shortcuts");
    let dir = super::runtime::session(&f);
    let read = |name: &str| -> Value {
        serde_json::from_slice(&fs::read(dir.join(name)).unwrap()).unwrap()
    };
    let first = read(".state/meta.json")["session_id"].clone();
    let mut rows = vec![];
    let mut record = |t: &Terminal| {
        let config = read("config.json");
        let meta = read(".state/meta.json");
        let history = read("transcript.json").to_string();
        let screen = t.visible();
        assert!(!config.to_string().contains("private-key"));
        assert!(!history.contains("private-key") && !history.contains("pending draft"));
        rows.push(vec![
            match config["api_key_env"].as_str() {
                None => 0,
                Some("ANTHROPIC_API_KEY") => 1,
                Some("OPENAI_API_KEY") => 2,
                _ => panic!("unexpected credential name"),
            },
            (config["provider"] == "anthropic").into(),
            (config["request_extra"]["origin_flag"] == true).into(),
            (meta["session_id"] != first).into(),
            screen.contains("bash on").into(),
            screen.contains("pending draft").into(),
            history.contains("initial question").into(),
            history.contains("visible answer").into(),
            meta["model_calls"].as_u64().unwrap(),
        ]);
    };
    record(&t);
    t.send("/login anthropic\rfirst-private-key\r");
    t.wait("Switch this conversation?");
    t.send("\x1b");
    t.wait("Connection unchanged");
    record(&t);
    t.send("/login anthropic\rsecond-private-key\r");
    t.wait("Switch and keep history");
    t.send("\x1b[B\r");
    t.wait_for("This session now uses", "bash on");
    record(&t);
    success(f.cmd(&["logout", "anthropic"]).spawn().unwrap());
    t.send("pending draft\r");
    t.wait("Set up Coder");
    t.focus_login("Paste an OpenAI API key");
    t.send("\rthird-private-key\r");
    t.wait("Switch and keep history");
    t.send("\x1b[B\r");
    t.wait("Enter sends it");
    t.wait("pending draft");
    record(&t);
    t.send("\x15/provider\r");
    t.wait("Use which connection?");
    t.send("current connection\r");
    t.wait("Switch and keep history");
    t.send("\x1b[B\r");
    t.wait("This session now uses");
    t.send("after return\r");
    let mut req = f.request("/responses");
    assert!(header(&req, "Authorization").is_none());
    let sent = body(&mut req);
    assert_eq!(read("config.json")["request_extra"]["origin_flag"], true);
    assert_eq!(sent["service_tier"], "priority");
    let input = sent["input"].to_string();
    for visible in ["initial question", "visible answer", "after return"] {
        assert!(input.contains(visible), "{input}");
    }
    assert!(!input.contains("pending draft") && !input.contains("private-key"));
    reply(req, 200, text("returned"));
    t.wait("returned");
    t.wait("shortcuts");
    let output = t.finish();
    assert!(!output.contains("private-key"));
    assert_eq!(
        fs::read_dir(f.home.path().join("sessions"))
            .unwrap()
            .count(),
        1
    );
    super::design::observe("terminalSwitch.json", &rows);
}

#[test]
fn resume_switch_checks_destination_and_resolves_each_request() {
    let mut rows = vec![];
    for cross in [false, true] {
        let f = Fixture::new();
        let home = f.home.path().join("config.json");
        fs::write(
            &home,
            json!({
                "api_base":f.base, "api_key_env":"OLD_KEY", "request_extra":{"old_flag":true},
                "service_tier":"priority", "keep_reasoning_items":true
            })
            .to_string(),
        )
        .unwrap();
        let child = f
            .cmd(&["-p", "earlier prompt"])
            .env("OLD_KEY", "original-secret")
            .spawn()
            .unwrap();
        let req = f.request("/responses");
        assert_eq!(
            header(&req, "Authorization"),
            Some("Bearer original-secret")
        );
        let mut answer = text("earlier answer");
        answer["output"].as_array_mut().unwrap().insert(
            0,
            json!({"type":"reasoning","encrypted_content":"old-reasoning"}),
        );
        answer["output"].as_array_mut().unwrap().push(json!({
            "type":"compaction","id":"compact_id","encrypted_content":"opaque-payload"
        }));
        reply(req, 200, answer);
        success(child);
        let dir = super::runtime::session(&f);
        let read = |name: &str| -> Value {
            serde_json::from_slice(&fs::read(dir.join(name)).unwrap()).unwrap()
        };
        let original = read("config.json");
        let before = read("transcript.json");
        assert!(before.to_string().contains("old-reasoning"));
        assert!(before.to_string().contains("opaque-payload"));
        let first = read(".state/meta.json")["session_id"].clone();
        let target = if cross {
            "anthropic"
        } else {
            "openai-responses"
        };
        let base = format!("{}/new", f.base);
        let mut config = json!({"provider":target,"api_base":base,"api_key_env":"NEW_KEY","model":"selected","context_window":0});
        fs::write(&home, config.to_string()).unwrap();
        refused_without_request(
            &f,
            f.cmd(&["-c", "--switch-provider", "-p", "invalid"])
                .env("NEW_KEY", "initial-secret")
                .spawn()
                .unwrap(),
            "context_window",
        );
        refused_without_request(
            &f,
            f.cmd(&[
                "-c",
                "--switch-provider",
                "--provider",
                "anthropic",
                "--api-base",
                "https://api.anthropic.com",
                "-p",
                "unavailable",
            ])
            .spawn()
            .unwrap(),
            "Anthropic API key",
        );
        assert_eq!(read("config.json"), original);
        assert_eq!(read("transcript.json"), before);
        config["context_window"] = Value::Null;
        fs::write(&home, config.to_string()).unwrap();
        refused_without_request(
            &f,
            f.cmd(&["-c", "--switch-provider", "-p", "missing named key"])
                .spawn()
                .unwrap(),
            "NEW_KEY",
        );
        assert_eq!(read("config.json"), original);
        assert_eq!(read("transcript.json"), before);
        for (step, secret) in ["initial-secret", "rotated-secret", "environment-secret"]
            .iter()
            .enumerate()
        {
            let mut cmd = f.cmd(&["-c", "-p", "another turn"]);
            if step == 0 {
                cmd.args([
                    "--switch-provider",
                    "--provider",
                    target,
                    "--api-base",
                    &base,
                    "--api-key-env",
                    "NEW_KEY",
                    "--auth",
                    "api_key",
                ]);
            }
            if step < 2 {
                f.save(&["login", "--key-env", "NEW_KEY"], secret);
            } else {
                cmd.env("NEW_KEY", secret);
            }
            let child = cmd.env("OLD_KEY", "original-secret").spawn().unwrap();
            let mut req = f.request(if cross {
                "/new/v1/messages"
            } else {
                "/new/responses"
            });
            let bearer = header(&req, "Authorization").and_then(|s| s.strip_prefix("Bearer "));
            let key = header(&req, "x-api-key");
            assert_ne!(key.is_some(), bearer.is_some());
            let credential = match key.or(bearer) {
                Some("original-secret") => 1,
                Some("initial-secret") => 2,
                Some("rotated-secret") => 3,
                Some("environment-secret") => 4,
                _ => 0,
            };
            let native = key.is_some();
            let sent = body(&mut req);
            let history = sent[if cross { "messages" } else { "input" }].to_string();
            assert_eq!(sent["model"], "selected");
            assert!(!history.contains("opaque-payload"));
            assert!(!history.contains("invalid") && !history.contains("unavailable"));
            reply(
                req,
                200,
                if cross {
                    json!({"stop_reason":"end_turn","content":[{"type":"text","text":"ok"}]})
                } else {
                    text("ok")
                },
            );
            success(child);
            let saved = read("config.json");
            let meta = read(".state/meta.json");
            assert_eq!(saved["api_base"], base);
            assert_eq!(saved["auth"], "api_key");
            assert!(!saved.to_string().contains("-secret"));
            rows.push(vec![
                cross.into(),
                step as u64,
                credential,
                native.into(),
                (sent["service_tier"] == "priority" || saved["request_extra"]["old_flag"] == true)
                    .into(),
                history.contains("old-reasoning").into(),
                history.contains("earlier prompt").into(),
                history.contains("earlier answer").into(),
                (saved["api_key_env"] == "NEW_KEY").into(),
                (saved["provider"] == "anthropic").into(),
                (meta["session_id"] != first).into(),
                meta["model_calls"].as_u64().unwrap(),
            ]);
        }
        fs::remove_file(f.home.path().join("auth.json")).unwrap();
        let before_loss = read("transcript.json");
        let child = f.cmd(&["-c", "-p", "must not send"]).spawn().unwrap();
        refused_without_request(&f, child, "NEW_KEY");
        let meta = read(".state/meta.json");
        rows.push(vec![
            cross.into(),
            3,
            meta["model_calls"].as_u64().unwrap(),
            (read("transcript.json") != before_loss).into(),
        ]);
    }
    super::design::observe("providerSwitch.json", &rows);
}

#[test]
fn switched_prices_apply_only_to_future_charges() {
    let f = Fixture::new();
    let home = f.home.path().join("config.json");
    let mut costs = Vec::new();
    for (step, price) in [("old", 0.000001), ("new", 0.001)] {
        let config = json!({"api_base":format!("{}/{step}",f.base),"model":"priced-local",
            "pricing_per_token":{"input":price,"output":0}});
        fs::write(&home, config.to_string()).unwrap();
        let mut cmd = f.cmd(&["-p", "bill this"]);
        if step == "new" {
            cmd.args(["-c", "--switch-provider"]);
        }
        let child = cmd.spawn().unwrap();
        let req = f.request(&format!("/{step}/responses"));
        let mut response = text("ok");
        response["usage"] = json!({"input_tokens":1000,"output_tokens":1});
        reply(req, 200, response);
        success(child);
        let dir = super::runtime::session(&f);
        let meta: Value =
            serde_json::from_slice(&fs::read(dir.join(".state/meta.json")).unwrap()).unwrap();
        costs.push((meta["cost_usd"].as_f64().unwrap() * 1e12).round() as u64);
    }
    let mut child = f
        .cmd(&["-c", "--max-cost-usd", "0.10", "-p", "over budget"])
        .spawn()
        .unwrap();
    let mut sent = 0;
    let start = std::time::Instant::now();
    while child.try_wait().unwrap().is_none() {
        assert!(start.elapsed().as_secs() < 5);
        if let Some(req) = f.server.recv_timeout(Duration::from_millis(20)).unwrap() {
            sent += 1;
            reply(req, 200, text("unexpected"));
        }
    }
    let out = child.wait_with_output().unwrap();
    assert!(
        !out.status.success() && String::from_utf8_lossy(&out.stderr).contains("cost limit"),
        "costs: {costs:?}, sent: {sent}"
    );
    costs.push(sent);
    // Equal costs can hide a lost output token or a fictitious measured
    // cache miss. Check both charges in the journal after the refused send.
    let journal =
        fs::read_to_string(super::runtime::session(&f).join("log/journal.jsonl")).unwrap();
    let mut rows = vec![costs];
    for line in journal.lines() {
        let event: Value = serde_json::from_str(line).unwrap();
        if event["type"] == "usage" {
            rows.push(vec![
                event["input_tokens"].as_u64().unwrap(),
                event["output_tokens"].as_u64().unwrap(),
                u64::from(event["cache_measured"].as_bool().unwrap()),
                event["cached_tokens"].as_u64().unwrap(),
                event["cache_write_tokens"].as_u64().unwrap(),
            ]);
        }
    }
    assert_eq!(rows.len(), 3);
    super::design::observe("switchPrices.json", &rows);
}

#[test]
fn interrupted_switch_selects_history_for_committed_route() {
    use sha2::{Digest, Sha256};
    for committed in [false, true] {
        for fork in [false, true] {
            let f = Fixture::new();
            let child = f.task(&[]);
            reply(f.request("/responses"), 200, text("original"));
            success(child);
            let dir = super::runtime::session(&f);
            let read = |path: &str| -> Value {
                serde_json::from_slice(&fs::read(dir.join(path)).unwrap()).unwrap()
            };
            let previous: [u8; 32] =
                Sha256::digest(fs::read(dir.join("transcript.json")).unwrap()).into();
            let next = json!({"items":[{"role":"user","content":"converted"}]});
            let hash: [u8; 32] = Sha256::digest(format!("{next:#}\n")).into();
            let meta = read(".state/meta.json");
            let cp = json!({"generation":meta["generation"].as_u64().unwrap()+1,"previous_hash":previous,
                "hash":hash,"items":next["items"],"meta":meta,"migration":{"id":"new","messages":[{"items":0,"text":"switched"}]}});
            fs::write(dir.join(".state/checkpoint.json"), cp.to_string()).unwrap();
            if committed {
                let mut cfg = read("config.json");
                cfg["migration_id"] = json!("new");
                cfg["api_base"] = json!(format!("{}/new", f.base));
                fs::write(dir.join("config.json"), cfg.to_string()).unwrap();
            }
            let mut cmd = f.cmd(&["-c", "-p", "resume"]);
            if fork {
                cmd.arg("--fork");
            }
            let child = cmd.spawn().unwrap();
            let mut request = f.request(if committed {
                "/new/responses"
            } else {
                "/responses"
            });
            let input = body(&mut request)["input"].to_string();
            reply(request, 200, text("done"));
            success(child);
            assert_eq!(input.contains("converted"), committed);
            assert_eq!(input.contains("original"), !committed);
            assert_eq!(dir.join(".state/checkpoint.json").exists(), fork);
            assert_eq!(
                read("messages.json")[0]["text"] == "switched",
                committed && !fork
            );
        }
    }
}

#[test]
fn committed_switch_refuses_conflicting_transcript_before_resume_or_fork() {
    use sha2::{Digest, Sha256};
    use std::path::Path;

    const T: &str = "transcript.json";
    const B: &str = ".state/transcript.last_good.json";
    const M: &str = ".state/meta.json";
    const C: &str = ".state/checkpoint.json";
    const OFFSETS: &str = "messages.json";
    fn read(dir: &Path, name: &str) -> Value {
        serde_json::from_slice(&fs::read(dir.join(name)).unwrap()).unwrap()
    }
    for (fork, installed) in [(false, false), (false, true), (true, false), (true, true)] {
        let f = Fixture::new();
        let base = format!("{}/new", f.base);
        fs::write(
            f.home.path().join("config.json"),
            json!({"keep_reasoning_items":true,"stream":false,"session_titles":"off"}).to_string(),
        )
        .unwrap();
        // A dropped source-only item makes the second offset observable.
        let child = f.task(&["--provider", "openai-responses", "--auth", "none"]);
        let mut first = text("answer");
        first["output"].as_array_mut().unwrap().insert(
            0,
            json!({"type":"reasoning","encrypted_content":"source-only"}),
        );
        reply(f.request("/responses"), 200, first);
        success(child);
        let child = f.cmd(&["-c", "-p", "next"]).spawn().unwrap();
        reply(f.request("/responses"), 200, text("again"));
        success(child);
        let dir = super::runtime::session(&f);
        let raw = |name: &str| fs::read(dir.join(name)).unwrap();
        let old = raw(T);
        let old_meta = raw(M);
        let old_offsets = raw(OFFSETS);
        assert!(raw(B) == old && read(&dir, OFFSETS)[1]["items"] == 3);
        assert!(read(&dir, T)["items"][1]["type"] == "reasoning");

        // Obtain actual destination bytes, config, and remapped offsets
        // from a successful protocol switch without submitting a turn.
        // --plain with the fixture's null stdin exits after opening.
        let switch = [
            "-c",
            "--plain",
            "--switch-provider",
            "--provider",
            "openai-chat",
            "--api-base",
            &base,
            "--model",
            "local-chat",
            "--auth",
            "none",
        ];
        success(f.cmd(&switch).spawn().unwrap());
        assert!(f.server.try_recv().unwrap().is_none());
        let cfg = read(&dir, "config.json");
        let offsets = read(&dir, OFFSETS);
        let converted = raw(T);
        let items = read(&dir, T)["items"].as_array().unwrap().clone();
        let meta = read(&dir, M);
        assert!(
            cfg["migration_id"].is_string()
                && cfg["provider"] == "openai-chat"
                && cfg["api_base"] == base
                && cfg["auth"] == "none"
        );
        assert!(offsets[1]["items"] == 2 && offsets[1]["text"] == "next");
        assert_eq!(items.len(), 5);
        assert!(
            items[..4]
                == [
                    json!({"role":"user","content":"test"}),
                    json!({"role":"assistant","content":"answer"}),
                    json!({"role":"user","content":"next"}),
                    json!({"role":"assistant","content":"again"})
                ]
        );
        assert!(
            items[4]["content"]
                .as_str()
                .unwrap()
                .contains("Chat Completions")
        );

        // Reconstruct C at two committed cuts: after config, or after T
        // and offsets but before B. Neither has a pending tool batch.
        let previous: [u8; 32] = Sha256::digest(&old).into();
        let hash: [u8; 32] = Sha256::digest(&converted).into();
        assert!(previous != hash);
        let before: Value = serde_json::from_slice(&old_meta).unwrap();
        assert!(meta["generation"] == before["generation"].as_u64().unwrap() + 1);
        assert!(meta["model_calls"] == 2 && meta["model_calls"] == before["model_calls"]);
        let cp = json!({"previous_hash":previous,"hash":hash,"items":items,"rollback":null,
                "generation":meta["generation"],"meta":meta,
                "migration":{"id":cfg["migration_id"],"messages":offsets}});
        fs::write(dir.join(C), cp.to_string()).unwrap();
        fs::write(dir.join(M), old_meta).unwrap();
        fs::write(dir.join(B), &old).unwrap();
        if !installed {
            fs::write(dir.join(OFFSETS), old_offsets).unwrap();
            fs::write(dir.join(T), &old).unwrap();
        }
        let original = raw(T);
        assert!(!dir.join(".state/pending.json").try_exists().unwrap());
        let snapshot = || {
            [
                T,
                B,
                M,
                C,
                OFFSETS,
                "config.json",
                "session.json",
                "log/journal.jsonl",
                "prompt.md",
                "task.md",
            ]
            .map(raw)
        };
        let sessions = || {
            fs::read_dir(f.home.path().join("sessions"))
                .unwrap()
                .map(|e| e.unwrap().path())
                .collect::<Vec<_>>()
        };
        let reopen = |args: &[&str]| {
            let mut cmd = f.cmd(args);
            if fork {
                cmd.arg("--fork");
            }
            cmd.spawn().unwrap()
        };
        for conflict in [
            r#"{"items":[{"role":"user","content":"conflicting edit"}]}"#,
            "{",
        ] {
            fs::write(dir.join(T), conflict).unwrap();
            let damaged = snapshot();
            refused_without_request(
                &f,
                reopen(&["-c", "-p", "resume"]),
                "Restore the original transcript before reopening",
            );
            assert!(f.server.try_recv().unwrap().is_none());
            assert!(snapshot() == damaged);
            assert!(sessions().as_slice() == std::slice::from_ref(&dir));
            assert!(!dir.join(".state/pending.json").try_exists().unwrap());
        }
        // Restore T alone. Inspect replay before submitting another turn:
        // a new prompt would refresh B and could mask a missed repair.
        fs::write(dir.join(T), original).unwrap();
        let parent = snapshot();
        success(reopen(&["-c", "--plain"]));
        assert!(f.server.try_recv().unwrap().is_none());
        let dirs = sessions();
        assert_eq!(dirs.len(), 1 + usize::from(fork));
        let active = if fork {
            assert!(snapshot() == parent);
            dirs.iter().find(|p| *p != &dir).unwrap()
        } else {
            &dir
        };
        let saved = read(active, "config.json");
        for field in ["provider", "api_base", "model", "migration_id", "auth"] {
            assert!(saved[field] == cfg[field]);
        }
        assert!(fs::read(active.join(T)).unwrap() == converted);
        assert!(fs::read(active.join(B)).unwrap() == converted);
        assert!(!active.join(C).try_exists().unwrap());
        let repaired = read(active, M);
        assert!(
            repaired["transcript_sha"] == meta["transcript_sha"] && repaired["model_calls"] == 2
        );
        if !fork {
            assert!(repaired["generation"] == meta["generation"]);
        }
        assert!(!active.join(".state/pending.json").try_exists().unwrap());
        let remapped = read(active, OFFSETS);
        assert_eq!(remapped.as_array().unwrap().len(), 2);
        for i in 0..2 {
            assert!(
                remapped[i]["items"] == offsets[i]["items"]
                    && remapped[i]["text"] == offsets[i]["text"]
            );
        }

        // Select the recovered owner explicitly, even when the parent
        // remains visible. Exercise the saved route, not a CLI override.
        let info = read(active, "session.json");
        let id = info["id"].as_str().unwrap();
        let child = f.cmd(&["--resume", id, "-p", "resume"]).spawn().unwrap();
        let mut req = f.request("/new/chat/completions");
        let sent = body(&mut req);
        let answer = json!({"role":"assistant","content":"done"});
        reply(
            req,
            200,
            json!({"choices":[{"finish_reason":"stop","message":answer}]}),
        );
        success(child);
        assert!(f.server.try_recv().unwrap().is_none());
        let messages = sent["messages"].as_array().unwrap();
        let mut expected = items;
        expected.push(json!({"role":"user","content":"resume"}));
        assert!(sent["model"] == "local-chat" && messages[0]["role"] == "system");
        assert!(&messages[1..] == expected.as_slice());
        let appended = read(active, OFFSETS);
        assert_eq!(appended.as_array().unwrap().len(), 3);
        assert!(appended[2]["items"] == 5 && appended[2]["text"] == "resume");
        expected.push(answer);
        assert!(read(active, T)["items"] == json!(expected) && read(active, B) == read(active, T));
        assert!(!active.join(C).try_exists().unwrap());
        assert!(!active.join(".state/pending.json").try_exists().unwrap());
        if fork {
            assert!(snapshot() == parent);
            assert!(!dir.join(".state/pending.json").try_exists().unwrap());
        }
    }
}

#[test]
fn model_picker_switches_duplicate_ids_only_with_fresh_consent() {
    let f = Fixture::new();
    let other = Fixture::new();
    f.save(&["login", "--key-env", "SECOND_KEY"], "synthetic-second");
    let home = json!({"api_base":f.base, "model":"original", "session_titles":"off",
    "active_connection":"first", "request_extra":{"origin_flag":true},
    "connections":{
        "first":{"name":"Primary", "config":{"api_base":f.base}},
        "second":{"name":"Alternate", "config":{"api_base":other.base,
            "provider":"anthropic", "api_key_env":"SECOND_KEY", "model":"not-the-choice"}}
    }});
    fs::write(f.home.path().join("config.json"), home.to_string()).unwrap();
    let mut t = Terminal::open(&f, &[]);
    t.wait("Ask anything");
    t.send("earlier question\r");
    let mut answer = text("earlier answer");
    answer["output"].as_array_mut().unwrap().insert(
        0,
        json!({"type":"reasoning","encrypted_content":"bound-to-origin"}),
    );
    reply(f.request("/responses"), 200, answer);
    t.wait("earlier answer");
    t.wait("shortcuts");
    let dir = super::runtime::session(&f);
    let read = |name: &str| -> Value {
        serde_json::from_slice(&fs::read(dir.join(name)).unwrap()).unwrap()
    };
    let mut rows = vec![];
    assert!(
        read("transcript.json")
            .to_string()
            .contains("bound-to-origin")
    );
    for step in 0..3 {
        t.send(if step == 0 { "/model\r" } else { "\x1bp" });
        if step != 1 {
            let list = f.request("/models");
            let second = other.request("/v1/models?limit=1000");
            assert!(header(&list, "x-api-key").is_none());
            assert_eq!(
                header(&second, "x-api-key"),
                Some(if step == 0 {
                    "synthetic-second"
                } else {
                    "synthetic-rotated"
                })
            );
            // A slow alternate must not block selection of the first result.
            reply(list, 200, json!({"data":[{"id":"shared-id"}]}));
            t.wait("❯ /model shared-id");
            reply(
                second,
                200,
                json!({"data":[{"id":"shared-id"},{"id":"not-visible","visibility":"hide"}]}),
            );
        }
        t.wait("Alternate");
        let screen = t.visible();
        assert!(!screen.contains("not-visible"));
        let count = screen.matches("/model shared-id").count() as u64;
        t.send("\x1b[B\r");
        t.wait("Switch this conversation?");
        t.wait("Alternate");
        if step == 0 {
            t.send("\x1b");
            t.wait("Connection unchanged");
        } else {
            if step == 1 {
                f.save(&["login", "--key-env", "SECOND_KEY"], "synthetic-rotated");
            }
            t.send("\x1b[B\r");
            t.wait(if step == 1 {
                "Connection changed"
            } else {
                "This session now uses"
            });
        }
        t.wait("shortcuts");
        let cfg = read("config.json");
        rows.push(vec![
            count,
            (cfg["connection_id"] == "second").into(),
            (cfg["model"] == "shared-id").into(),
            (f.read("config.json")["model"] == "original").into(),
            read(".state/meta.json")["model_calls"].as_u64().unwrap(),
        ]);
    }
    let mut observe = || {
        let mut req = other.request("/v1/messages");
        let credential = header(&req, "x-api-key") == Some("synthetic-rotated");
        assert!(header(&req, "Authorization").is_none());
        let sent = body(&mut req);
        let history = sent["messages"].to_string();
        assert!(!sent.to_string().contains("bound-to-origin"));
        assert!(sent.get("origin_flag").is_none());
        rows.push(vec![
            credential.into(),
            (sent["model"] == "shared-id").into(),
            history.contains("earlier question").into(),
            history.contains("earlier answer").into(),
        ]);
        reply(
            req,
            200,
            json!({"stop_reason":"end_turn","content":[{"type":"text","text":"alternate reply"}]}),
        );
    };
    t.send("new question\r");
    observe();
    t.wait("alternate reply");
    t.wait("shortcuts");
    assert!(!t.finish().contains("synthetic-"));
    let child = f.cmd(&["-c", "-p", "after restart"]).spawn().unwrap();
    observe();
    success(child);
    assert_eq!(f.read("config.json")["active_connection"], "first");
    assert!(f.server.try_recv().unwrap().is_none());
    super::design::observe("modelSwitch.json", &rows);
}

#[test]
fn model_picker_keeps_highlight_and_draft_when_other_connections_finish() {
    let f = Fixture::new();
    let alternate = Fixture::new();
    let denied = Fixture::new();
    let cfg = json!({"api_base":f.base, "model":"origin", "active_connection":"main",
    "connections":{
        "main":{"name":"Primary", "config":{"api_base":f.base}},
        "other":{"name":"Alternate", "config":{"api_base":alternate.base}},
        "denied":{"name":"Denied", "config":{"api_base":denied.base}}
    }});
    fs::write(f.home.path().join("config.json"), cfg.to_string()).unwrap();
    let mut t = Terminal::open(&f, &[]);
    t.wait("Ask anything");
    t.send("unsent draft\x1bp");
    let slow = f.request("/models");
    reply(
        alternate.request("/models"),
        200,
        json!({"data":[{"id":"twin"}]}),
    );
    t.wait("❯ /model twin");
    reply(denied.request("/models"), 403, json!({"error":"denied"}));
    t.wait("could not list models");
    reply(slow, 200, json!({"data":[{"id":"twin"}]}));
    t.wait("Primary");
    let screen = t.visible();
    assert!(
        screen
            .lines()
            .any(|line| line.contains("❯ /model twin") && line.contains("Alternate"))
    );
    t.send("\t\r");
    t.wait("This session now uses twin");
    t.wait("unsent draft");
    t.send("\x15");
    t.wait_for("shortcuts", "unsent draft");
    t.finish();
    let path = super::runtime::session(&f).join("config.json");
    let saved: Value = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
    assert_eq!(saved["api_base"], alternate.base);
    assert_eq!(f.read("config.json")["model"], "origin");
    for fixture in [&f, &alternate, &denied] {
        assert!(fixture.server.try_recv().unwrap().is_none());
    }
}

#[test]
fn late_login() {
    late::run();
}

mod late {
    use super::*;
    use nix::{
        sys::signal::{Signal, killpg},
        unistd::Pid,
    };
    use std::{env, os::unix::process::CommandExt, process::Output};
    use tiny_http::Method;
    use tiny_http::Method::{Get, Post};
    use wait_timeout::ChildExt;

    type Row = [u64; 28];
    const A: &str = "u";
    const B: &str = "second";
    const STORE: &str = "auth.json";
    const TOKEN: &str = "/api/accounts/oauth/token";
    const PLAN: &str = "chatgpt.tokens.use.direct";
    const FULL: &str =
        "openid profile email offline_access resource.invoke chatgpt.tokens.use.direct";
    const ARGS: [&str; 3] = ["--exact", "setup::late_login", "--nocapture"];
    const CHILD: &str = "CODER_TEST_LATE_LOGIN_CASE";
    const PREFIX: &str = "LATE_ROWS:";

    pub(super) fn run() {
        if let Some(case) = env::var_os(CHILD) {
            assert!(
                env::args_os()
                    .skip(1)
                    .eq(ARGS.map(std::ffi::OsString::from))
            );
            assert!(env::var_os("CODER_TEST_RECEIPTS").is_none());
            let rows = exercise(case.to_str().unwrap().parse().unwrap());
            println!("\n{PREFIX}{}", serde_json::to_string(&rows).unwrap());
            return;
        }
        let mut rows: Vec<Row> = Vec::new();
        for case in 0..5 {
            let part = isolated(case);
            let order: &[u64] = if case < 3 {
                &[0, 1, 2, 3, 4, 5]
            } else {
                &[0, 1, 5]
            };
            assert!(
                part.iter()
                    .map(|r| (r[0], r[1]))
                    .eq(order.iter().map(|&n| (case, n)))
            );
            // Only the answer to the outstanding exchange differs in these runs.
            if matches!(case, 1 | 2) {
                for (a, b) in rows.iter().zip(&part).take(5) {
                    assert_eq!(a[1..], b[1..]);
                }
            }
            rows.extend(part);
        }
        assert_eq!(rows.len(), 24);
        receipts::observe("lateLogin.json", &rows);
    }

    // Bound even browser()'s initial pipe read. Keep inherited callback and
    // grant assertions (which can format their operands) inside this process.
    fn isolated(case: u64) -> Vec<Row> {
        let root = tempfile::tempdir().unwrap();
        let mut worker = Command::new(env::current_exe().unwrap())
            .args(ARGS)
            .env_clear()
            .current_dir(root.path())
            .env("HOME", root.path())
            .env("TMPDIR", root.path())
            .env(CHILD, case.to_string())
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .process_group(0)
            .spawn()
            .unwrap();
        let Ok(Some(status)) = worker.wait_timeout(Duration::from_secs(35)) else {
            let _ = killpg(Pid::from_raw(worker.id() as i32), Signal::SIGKILL);
            let _ = worker.kill();
            let _ = worker.wait();
            panic!("late login case {case} stalled");
        };
        assert!(status.success(), "late login case {case} failed");
        let out = worker.wait_with_output().unwrap();
        // Never relay helper or test-runner diagnostics to the coordinator.
        let lines = std::str::from_utf8(&out.stdout).unwrap();
        let mut packets = lines.lines().filter_map(|l| l.strip_prefix(PREFIX));
        let rows: Vec<Row> =
            serde_json::from_str(packets.next().expect("missing numeric packet")).unwrap();
        assert!(packets.next().is_none());
        rows
    }

    struct Running(Option<Child>);
    impl Running {
        fn start(f: &Fixture, args: &[&str]) -> Self {
            Self(Some(f.cmd(args).spawn().unwrap()))
        }
        fn live(&mut self) -> bool {
            self.0.as_mut().unwrap().try_wait().unwrap().is_none()
        }
        fn join(mut self) -> Output {
            let c = self.0.as_mut().unwrap();
            assert!(c.wait_timeout(Duration::from_secs(5)).unwrap().is_some());
            let out = self.0.take().unwrap().wait_with_output().unwrap();
            assert!(matches!(out.status.code(), Some(0 | 1)));
            out
        }
    }
    impl Drop for Running {
        fn drop(&mut self) {
            if let Some(c) = &mut self.0 {
                let _ = c.kill();
                let _ = c.wait();
            }
        }
    }

    #[derive(Default)]
    struct Event {
        browser: [u64; 3],
        outcome: u64,
        requests: u64,
        revoked: bool,
    }
    impl Event {
        fn take(&mut self, f: &Fixture, method: Method, path: &str) -> Request {
            let req = f.request(path);
            assert!(req.method() == &method);
            self.requests += 1;
            req
        }
        fn complete(&mut self, out: &Output) {
            let err = std::str::from_utf8(&out.stderr).unwrap();
            self.outcome = match (
                out.status.success(),
                err.contains("Plan usage was not granted"),
                err.contains("Signed in as a different account"),
            ) {
                (true, false, false) => 1,
                (false, true, false) => 2,
                (false, false, true) => 3,
                _ => panic!("unexpected command outcome"),
            };
        }
    }

    struct Pending {
        child: Running,
        query: Params,
        exchange: Request,
    }
    impl Pending {
        fn open(f: &Fixture, event: &mut Event, explicit: bool) -> Self {
            let before = f.read(STORE);
            let (child, p) = f.browser(if explicit { &["--new-account"] } else { &[] });
            let child = Running(Some(child));
            let exchange = event.take(f, Post, TOKEN);
            let registration = match p["client_id"].as_str() {
                "issued" => 1,
                "dynamic_agent_client" => 2,
                _ => panic!("unexpected registration"),
            };
            let hint = match (p.get("agent_name_hint"), p.get("login_hint")) {
                (None, None) => 0,
                (Some(s), None) if s == "Coder" => 1,
                (None, Some(s)) if s == "test@example.com" => 2,
                _ => panic!("unexpected registration hints"),
            };
            let host = fs::read_to_string(f.home.path().join("host_id")).unwrap();
            let same = !host.trim().is_empty() && p["ext_agent_host_id"] == host.trim();
            event.browser = [registration, hint, same.into()];
            assert!(same && p["scope"] == FULL && f.read(STORE) == before);
            Self {
                child,
                query: p,
                exchange,
            }
        }
        fn answer(mut self, f: &Fixture, event: &mut Event, subject: &str, scope: &str) {
            assert!(self.child.live());
            let p = &self.query;
            f.exchange_grant(self.exchange, p, subject, &p["nonce"], scope);
            let out = self.child.join();
            event.complete(&out);
            if event.outcome != 3 {
                let saved = f.read(STORE);
                let account = &saved["accounts"][subject];
                assert!(
                    saved["active"] == subject
                        && account["issuer"] == f.base
                        && account["email"] == "test@example.com"
                );
                assert!(
                    account["ext_agent_host_id"] == p["ext_agent_host_id"]
                        && account["client_id"] == "issued"
                );
                assert!(
                    account["access_token"] == "access"
                        && account["refresh_token"] == "refresh"
                        && present(account, "id_token")
                );
                // The fixture deliberately shares access/refresh markers across
                // browsers. Check which exchange actually supplied the saved ID.
                let payload = account["id_token"]
                    .as_str()
                    .unwrap()
                    .split('.')
                    .nth(1)
                    .unwrap();
                let claims: Value = serde_json::from_slice(&B64.decode(payload).unwrap()).unwrap();
                assert!(
                    claims["sub"] == subject
                        && claims["nonce"] == p["nonce"]
                        && claims["iss"] == f.base
                );
                assert!(account["scopes"] == json!(scope.split_whitespace().collect::<Vec<_>>()));
                assert!(account["plan_usage"] == (scope == FULL));
            }
        }
    }

    fn rotate(f: &Fixture, resource: &str) -> Event {
        let mut event = Event::default();
        let mut expected = f.read(STORE);
        assert!(expected["active"] == B);
        let task = Running::start(f, &["--auth", "chatgpt", "--api-base", &f.base, "models"]);
        let first = event.take(f, Get, "/models");
        assert!(header(&first, "Authorization") == Some("Bearer access"));
        reply(first, 401, json!({}));
        let mut exchange = event.take(f, Post, TOKEN);
        let fields = form(&mut exchange);
        assert!(
            fields.len() == 4
                && fields["client_id"] == "issued"
                && fields["grant_type"] == "refresh_token"
                && fields["refresh_token"] == "refresh"
                && fields["resource"] == resource
        );
        assert!(f.read(STORE) == expected);
        // Omitted scope on a refresh, distinct from the explicit empty logins.
        reply(
            exchange,
            200,
            json!({"access_token":"fresh","refresh_token":"rotated","expires_in":3600}),
        );
        let retry = event.take(f, Get, "/models");
        assert!(header(&retry, "Authorization") == Some("Bearer fresh"));
        let now = f.read(STORE);
        let b = &mut expected["accounts"][B];
        b["access_token"] = json!("fresh");
        b["refresh_token"] = json!("rotated");
        for key in ["expires_at", "saved_at"] {
            b[key] = now["accounts"][B][key].clone();
        }
        assert!(now == expected && present(&now["accounts"][B], "saved_at"));
        reply(retry, 200, json!({"data":[{"id":"fixture-model"}]}));
        let out = task.join();
        event.complete(&out);
        assert!(out.stdout.as_slice() == b"fixture-model\n" && f.read(STORE) == expected);
        event
    }

    fn logout(f: &Fixture) -> Event {
        let mut event = Event::default();
        let mut expected = f.read(STORE);
        let task = Running::start(f, &["logout"]);
        reply(
            event.take(f, Get, "/.well-known/openid-configuration"),
            200,
            json!({"revocation_endpoint":format!("{}/revoke",f.base)}),
        );
        let mut revoke = event.take(f, Post, "/revoke");
        let fields = form(&mut revoke);
        let rotated = fields.len() == 3
            && fields["client_id"] == "issued"
            && fields["token_type_hint"] == "refresh_token"
            && fields["token"] == "rotated";
        assert!(rotated && f.read(STORE) == expected);
        revoke.respond(Response::empty(200)).unwrap();
        let out = task.join();
        event.complete(&out);
        event.revoked = rotated
            && out.status.success()
            && out.stdout.as_slice() == b"Signed out. The refresh token was revoked.\n";
        let b = expected["accounts"][B].as_object_mut().unwrap();
        for key in ["access_token", "refresh_token", "id_token", "expires_at"] {
            assert!(b.remove(key).is_some());
        }
        assert!(event.revoked && f.read(STORE) == expected);
        event
    }

    fn present(account: &Value, field: &str) -> bool {
        account[field].as_str().is_some_and(|s| !s.is_empty())
    }
    fn bits(account: &Value, previous: &Value) -> [u64; 5] {
        let registered = account["client_id"] == "issued";
        let refresh = present(account, "refresh_token");
        let material =
            present(account, "access_token") && refresh && account["expires_at"].is_number();
        let plan = account["plan_usage"] == true;
        assert_eq!(
            plan,
            account["scopes"]
                .as_array()
                .is_some_and(|v| v.iter().any(|s| s == PLAN))
        );
        assert_eq!(refresh, material);
        assert_eq!(present(account, "access_token"), material);
        if registered {
            assert!(account["plan_usage"].is_boolean() && account["scopes"].is_array());
        }
        [
            registered,
            material,
            plan,
            refresh && plan,
            account == previous,
        ]
        .map(u64::from)
    }
    fn other(mut data: Value) -> Value {
        data.as_object_mut().unwrap().remove("active");
        let accounts = data["accounts"].as_object_mut().unwrap();
        accounts.remove(A);
        accounts.remove(B);
        data
    }
    struct Trace<'a> {
        f: &'a Fixture,
        case: u64,
        host: String,
        rest: Value,
        previous: Value,
        rows: Vec<Row>,
    }
    impl<'a> Trace<'a> {
        // An early snapshot cannot contain these edits. A late writer must
        // merge into the latest store, not republish the pre-browser image.
        fn enrich(f: &'a Fixture, case: u64) -> Self {
            let mut data = f.read(STORE);
            data["accounts"][A]["label"] = json!(1);
            data["accounts"][B] = json!({"subject":B,"label":2});
            data["accounts"]["third"] = json!({"subject":"third","label":3,"extra":[false,4]});
            data["api_keys"] = json!({"OPAQUE":{"slot":5}});
            data["extension"] = json!([6, null]);
            let mut file = tempfile::NamedTempFile::new_in(f.home.path()).unwrap();
            serde_json::to_writer(&mut file, &data).unwrap();
            file.persist(f.home.path().join(STORE)).unwrap();
            let host = fs::read_to_string(f.home.path().join("host_id")).unwrap();
            Self {
                f,
                case,
                host,
                rest: other(data.clone()),
                previous: data,
                rows: Vec::new(),
            }
        }

        fn sample(&mut self, n: u64, event: Event, waiting: Option<&mut Running>) {
            let f = self.f;
            let data = f.read(STORE);
            let status = Running::start(f, &["status"]).join();
            let text = std::str::from_utf8(&status.stdout).unwrap();
            let signed = text
                .lines()
                .any(|l| l.starts_with("Signed in with ChatGPT as "));
            let eligible = text.contains("Using ChatGPT plan");
            assert_eq!(signed, status.status.success());
            assert_eq!(!signed, text.contains("Not signed in with ChatGPT"));
            assert_eq!(
                signed && !eligible,
                text.contains("Plan usage is not enabled")
            );
            assert!(f.read(STORE) == data && f.server.try_recv().unwrap().is_none());
            let live = waiting.is_some_and(Running::live);
            assert_eq!(live, n != 5);
            let host = fs::read_to_string(f.home.path().join("host_id")).unwrap();
            assert!(host == self.host);
            let a = &data["accounts"][A];
            let b = &data["accounts"][B];
            let active_a = data["active"] == A;
            let active_b = data["active"] == B;
            assert_ne!(active_a, active_b);
            let selected = if active_a { a } else { b };
            assert_eq!(signed, present(selected, "refresh_token"));
            assert_eq!(eligible, signed && selected["plan_usage"] == true);
            let [a_registered, a_material, a_plan, a_eligible, a_same] =
                bits(a, &self.previous["accounts"][A]);
            let [b_registered, b_material, b_plan, b_eligible, b_same] =
                bits(b, &self.previous["accounts"][B]);
            let a_label = a["subject"] == A && a["label"] == 1;
            let b_label = b["subject"] == B && b["label"] == 2;
            let preserved = other(data.clone()) == self.rest;
            let rotated = b["access_token"] == "fresh" && b["refresh_token"] == "rotated";
            let unchanged = data == self.previous;
            let [reg, hint, same_host] = event.browser;
            self.rows.push([
                self.case,
                n,
                live.into(),
                reg,
                hint,
                same_host,
                event.outcome,
                event.requests,
                active_a.into(),
                active_b.into(),
                eligible.into(),
                signed.into(),
                a_registered,
                a_material,
                a_plan,
                a_eligible,
                a_same,
                b_registered,
                b_material,
                b_plan,
                b_eligible,
                b_same,
                a_label.into(),
                b_label.into(),
                preserved.into(),
                rotated.into(),
                event.revoked.into(),
                unchanged.into(),
            ]);
            assert!(a_label && b_label && preserved);
            assert_eq!(
                event.browser,
                match n {
                    0 => [1, 0, 1],
                    1 if self.case == 4 => [1, 0, 1],
                    1 => [2, 1, 1],
                    4 => [1, 2, 1],
                    _ => [0; 3],
                }
            );
            assert_eq!(
                event.outcome,
                match (self.case, n) {
                    (_, 0) => 0,
                    (3, 1) | (2, 5) => 2,
                    (4, 1) | (_, 4) | (1, 5) => 3,
                    _ => 1,
                }
            );
            assert_eq!(unchanged, matches!(event.outcome, 0 | 3));
            assert_eq!(a_same == 1, n != 5 || self.case == 1);
            assert_eq!(b_same == 1, !matches!(n, 1..=3) || self.case == 4);
            // Login eligibility and retained registration outlive different
            // operations. In particular a cleared B can still have plan scope.
            let b_published = n != 0 && self.case != 4;
            assert_eq!(active_b, b_published && (n != 5 || self.case == 1));
            assert_eq!(a_registered, 1);
            assert_eq!(a_material, 1);
            assert_eq!(a_plan == 1, !(self.case == 2 && n == 5));
            assert_eq!(b_registered == 1, b_published);
            assert_eq!(b_material == 1, b_published && (n < 3 || self.case == 3));
            assert_eq!(b_plan == 1, b_published && self.case < 3);
            assert_eq!(
                event.requests,
                match n {
                    2 => 3,
                    3 => 2,
                    5 => 0,
                    _ => 1,
                }
            );
            assert_eq!(rotated, n == 2);
            self.previous = data;
        }
    }

    fn exercise(case: u64) -> Vec<Row> {
        assert!(case < 5);
        let f = Fixture::new();
        f.seed(4_102_444_800);
        let mut hold = Event::default();
        let mut first = Pending::open(&f, &mut hold, false);
        let mut trace = Trace::enrich(&f, case);
        trace.sample(0, hold, Some(&mut first.child));
        let mut challenge = Event::default();
        let next = Pending::open(&f, &mut challenge, case != 4);
        next.answer(&f, &mut challenge, B, if case < 3 { FULL } else { "" });
        trace.sample(1, challenge, Some(&mut first.child));
        if case < 3 {
            trace.sample(
                2,
                rotate(&f, &first.query["resource"]),
                Some(&mut first.child),
            );
            trace.sample(3, logout(&f), Some(&mut first.child));
            // A newly opened ordinary login sees the retained registration;
            // the still-held one captured a different subject before all this.
            let mut intervening = Event::default();
            let now = Pending::open(&f, &mut intervening, false);
            now.answer(&f, &mut intervening, A, FULL);
            trace.sample(4, intervening, Some(&mut first.child));
        }
        let mut release = Event::default();
        first.answer(
            &f,
            &mut release,
            if case == 1 { B } else { A },
            if case == 2 { "" } else { FULL },
        );
        trace.sample(5, release, None);
        trace.rows
    }
}
