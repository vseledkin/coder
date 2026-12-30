//! Check model capabilities through sync, interactive selection and the wire.

// Rust guideline compliant 2026-08-12

use super::{Fixture, body, reply, success, text};
use serde_json::json;
use std::{fs, io::Write, process::Stdio};

#[test]
fn gateway_without_a_model_uses_the_coder_default_before_selecting_the_protocol() {
    for (provider, auth) in [
        ("anthropic", "auto"),
        ("openai-chat", "auto"),
        ("anthropic", "google"),
    ] {
        let f = Fixture::new();
        let cfg = json!({
            "provider":provider,"auth":auth,
            "gateway":{"api_base":format!("{}/gateway/v1",f.base),"api_key_env":"TEAM_KEY"},
            "model_options":{"gpt-6.3-astra":{"max_output_tokens":123,"reasoning_effort":"medium"}}
        });
        fs::write(f.home.path().join("config.json"), cfg.to_string()).unwrap();
        let child = f
            .cmd(&["-p", "hello"])
            .env("TEAM_KEY", "team")
            .spawn()
            .unwrap();
        let mut req = f.request("/gateway/v1/responses");
        assert_eq!(super::header(&req, "Authorization"), Some("Bearer team"));
        let wire = body(&mut req);
        reply(req, 200, text("ok"));
        success(child);
        assert_eq!(wire["model"], "gpt-6.3-astra");
        assert_eq!(wire["reasoning"]["effort"], "medium");
        assert_eq!(wire["max_output_tokens"], 123);
    }
}

#[test]
fn bypassing_a_gateway_detaches_its_account_and_model_options() {
    let f = Fixture::new();
    let settings = json!({
        "gateway":{"api_base":format!("{}/gateway",f.base),"accounts":{"gw-":"gateway-team"}},
        "accounts":{"gw-":"direct-team"},
        "model":"gw-gemini-test","request_extra":{"unrelated":"default"},
        "model_options":{"gw-gemini-test":{"max_output_tokens":123,"request_extra":{"private":"gateway-only"}}}
    });
    fs::write(f.home.path().join("config.json"), settings.to_string()).unwrap();
    let child = f.cmd(&["-p", "gateway"]).spawn().unwrap();
    let mut req = f.request("/gateway/chat/completions");
    let wire = body(&mut req);
    assert_eq!(wire["model"], "gw/gemini-test@gateway-team");
    assert_eq!(wire["private"], "gateway-only");
    assert!(wire.get("unrelated").is_none());
    let ok = json!({"choices":[{"message":{"role":"assistant","content":"done"},"finish_reason":"stop"}]});
    reply(req, 200, ok.clone());
    success(child);
    let child = f.task(&["--provider", "openai-chat", "--model", "gw-gemini-test"]);
    let mut req = f.request("/chat/completions");
    let wire = body(&mut req);
    reply(req, 200, ok);
    success(child);
    assert_eq!(wire["model"], "gw-gemini-test");
    for key in [
        "private",
        "unrelated",
        "max_tokens",
        "max_completion_tokens",
    ] {
        assert!(wire.get(key).is_none(), "Inherited {key}");
    }
    assert_eq!(f.read("config.json"), settings);
}

#[test]
fn resuming_without_an_alias_cannot_acquire_a_new_account() {
    let f = Fixture::new();
    let mut settings = json!({"api_base":f.base,"model":"gw-gpt-6-astra"});
    let path = f.home.path().join("config.json");
    for (resume, expected) in [
        (false, "gw-gpt-6-astra"),
        (true, "gw-gpt-6-astra"),
        (false, "gw/gpt-6-astra@new-team"),
    ] {
        fs::write(&path, settings.to_string()).unwrap();
        let mut cmd = f.cmd(&["-p", "hello"]);
        if resume {
            cmd.arg("-c");
        }
        let child = cmd.spawn().unwrap();
        let mut request = f.request("/responses");
        let wire = body(&mut request);
        reply(request, 200, text("ok"));
        success(child);
        assert_eq!(wire["model"], expected);
        settings["accounts"] = json!({"gw-":"new-team"});
    }
}

#[test]
fn changing_endpoint_detaches_model_tier_effort_and_alias() {
    let f = Fixture::new();
    let settings = json!({
        "api_base":format!("{}/saved",f.base), "model":"gw-gpt-6-astra",
        "service_tier":"priority","accounts":{"gw-":"private-team"},
        "model_options":{"gw-gpt-6-astra":{"reasoning_effort":"low","max_output_tokens":345}}
    });
    fs::write(f.home.path().join("config.json"), settings.to_string()).unwrap();
    let child = f.task(&["--model", "gw-gpt-6-astra"]);
    let mut request = f.request("/responses");
    let wire = body(&mut request);
    reply(request, 200, text("ok"));
    success(child);
    assert_eq!(wire["model"], "gw-gpt-6-astra");
    assert_eq!(wire["reasoning"]["effort"], "high");
    assert!(wire.get("service_tier").is_none());
    assert!(wire.get("max_output_tokens").is_none());
}

#[test]
fn toggle_names_and_model_switch_reach_the_provider() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("models.json"),
        json!({"efforts":{"127.0.0.1":{
            "toggle":"none high", "graded":"none low medium high max", "fixed":""
        }}})
        .to_string(),
    )
    .unwrap();
    let mut child = f
        .cmd(&["--plain", "--api-base", &f.base, "--model", "toggle"])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    writeln!(child.stdin.take().unwrap(),
        "/effort off\nfirst\n/model graded\nsecond\n/model toggle\n/effort on\nthird\n/model fixed\n/effort low\n/quit"
    ).unwrap();
    for (model, effort) in [("toggle", "none"), ("graded", "none"), ("toggle", "high")] {
        let mut req = f.request("/responses");
        let wire = body(&mut req);
        assert_eq!(wire["model"], model);
        assert_eq!(wire["reasoning"]["effort"], effort);
        reply(req, 200, text("ok"));
    }
    let out = child.wait_with_output().unwrap();
    let display = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    for expected in [
        "Reasoning effort: off",
        "Reasoning effort: on",
        "The reasoning effort of fixed cannot be set.",
    ] {
        assert!(
            out.status.success() && display.contains(expected),
            "{display}"
        );
    }
}

#[test]
fn sync_uses_valid_exact_ids_and_intersects_conflicting_host_capabilities() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("models.json"),
        json!({"models":{"demo":{"input_modalities":["image"]}}}).to_string(),
    )
    .unwrap();
    let child = f
        .cmd(&[
            "models",
            "--sync",
            "--catalog-url",
            &format!("{}/catalog", f.base),
        ])
        .spawn()
        .unwrap();
    reply(
        f.request("/catalog"),
        200,
        json!({
            "first":{"models":{
                "team/demo":{"limit":{"context":8000,"output":512},"reasoning":true,"modalities":{"input":["text","image"]}},
                "demo":{"limit":{"context":0,"output":100000001}},
                "exact":{"limit":{"context":1234}},
                "team/exact":{"limit":{"context":4321}},
                "invalid":{"limit":{"context":false},"modalities":{"input":["text",1]}},
                "negative-read":{"cost":{"input":1,"output":2,"cache_read":-1}},
                "negative-write":{"cost":{"input":1,"output":2,"cache_write":-1}},
                "bad-rate":{"cost":{"input":1,"output":2,"cache_read":"invalid"}},
                "free-read":{"cost":{"input":1,"output":2,"cache_read":0}},
                "unknown-read":{"cost":{"input":1,"output":2}},
                "graded":{"reasoning_options":[{"type":"effort","values":["persistent","ultra","minimal","max"]}]},
                "toggle":{"reasoning_options":[{"type":"toggle"},{"type":"effort","values":["future"]}]}
            }},
            "second":{"models":{"team/demo":{"limit":{"context":4000,"output":900},"reasoning":false,"modalities":{"input":["audio"]}}}},
            "third":{"models":{"org/demo":{"limit":{"context":3000},"modalities":{"input":["text"]}}}}
        }),
    );
    success(child);
    let cache = f.read("models.json");
    let models = &cache["models"];
    assert_eq!(
        models["demo"],
        json!({"context_window":3000,"max_output_tokens":512,"reasoning":false})
    );
    assert_eq!(models["team/demo"]["context_window"], 4000);
    assert_eq!(models["exact"]["context_window"], 1234);
    assert_eq!(models["team/exact"]["context_window"], 4321);
    assert!(models.get("invalid").is_none());
    assert_eq!(models["free-read"]["pricing"]["read_published"], true);
    assert_eq!(models["unknown-read"]["pricing"]["read_published"], false);
    assert_eq!(models["unknown-read"]["pricing"]["write_published"], false);
    let mut rows = Vec::new();
    for (index, model) in ["negative-read", "negative-write", "bad-rate", "free-read"]
        .iter()
        .enumerate()
    {
        let price = &models[*model]["pricing"];
        if price.is_object() {
            assert_eq!(price["cache_write"], price["input"]);
        }
        rows.push(vec![index as u64, price.is_object().into()]);
    }
    super::design::observe("catalogRates.json", &rows);
    assert_eq!(
        cache["efforts"]["first"]["graded"],
        "minimal max ultra persistent"
    );
    assert_eq!(cache["efforts"]["first"]["toggle"], "none high");
}

#[test]
fn catalog_aliases_cannot_reprice_an_exact_model() {
    let exact = json!({"name":"Exact","limit":{"context":20000},"cost":{"input":10,"output":10}});
    let alias = json!({"name":"Alias","limit":{"context":11000},"cost":{"input":1,"output":2}});
    for mut rows in [
        json!({"demo":exact,"team/demo":alias}),
        json!({"team/demo":alias,"demo":exact}),
    ] {
        let f = Fixture::new();
        fs::write(
            f.home.path().join("models.json"),
            json!({"models":{"shared":{"pricing":{"input":1,"output":2},"display_name":"Old"}}})
                .to_string(),
        )
        .unwrap();
        rows["beta/shared"] = exact.clone();
        rows["alpha/shared"] = alias.clone();
        rows["gamma/shared"] = alias.clone();
        let sync = f
            .cmd(&["models", "--sync", "--catalog-url", &f.base])
            .spawn()
            .unwrap();
        reply(f.request("/"), 200, json!({"service":{"models":rows}}));
        success(sync);
        let models = f.read("models.json")["models"].take();
        assert_eq!(models["demo"]["context_window"], 20000);
        assert_eq!(models["demo"]["display_name"], "Exact");
        assert_eq!(models["demo"]["pricing"]["input"], 10e-6);
        assert_eq!(models["team/demo"]["display_name"], "Alias");
        assert_eq!(models["team/demo"]["pricing"]["input"], 1e-6);
        assert_eq!(models["shared"]["context_window"], 11000);
        assert!(models["shared"].get("pricing").is_none());
        assert!(models["shared"].get("display_name").is_none());
        assert_eq!(models["alpha/shared"]["pricing"]["input"], 1e-6);
        assert_eq!(models["beta/shared"]["pricing"]["input"], 10e-6);

        let child = f.task(&["--model", "demo"]);
        let mut response = text("done");
        response["usage"] = json!({"input_tokens":100,"output_tokens":100});
        reply(f.request("/responses"), 200, response);
        success(child);
        let path = super::runtime::session(&f).join(".state/meta.json");
        let meta: serde_json::Value = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
        assert_eq!(meta["cost_known"], true);
        assert_eq!(meta["cost_usd"], 0.002);
    }
}

#[test]
fn anthropic_discovery_follows_only_explicit_same_service_pages() {
    let f = Fixture::new();
    let child = f
        .cmd(&["--provider", "anthropic", "--api-base", &f.base, "models"])
        .spawn()
        .unwrap();
    let request = f.request("/v1/models?limit=1000");
    reply(
        request,
        200,
        json!({"data":[
            {"id":"demo","type":"model","display_name":"Example","max_input_tokens":999}
        ],"has_more":true,"last_id":"after/a?b&c=d +#","next":"https://unrelated.invalid/"}),
    );
    let next = f.request("/v1/models?limit=1000&after_id=after%2Fa%3Fb%26c%3Dd%20%2B%23");
    assert!(!f.home.path().join("models.json").exists());
    reply(
        next,
        200,
        json!({"data":[{"id":"last"}],"has_more":false,"last_id":"last"}),
    );
    assert_eq!(success(child), "demo  (Example)\nlast\n");
    assert!(f.server.try_recv().unwrap().is_none());
    assert_eq!(
        f.read("models.json")["models"]["demo"],
        json!({"display_name":"Example","context_window":999,"visibility":"list"})
    );
}

#[test]
fn invalid_anthropic_pagination_never_publishes_partial_results() {
    for (pages, end) in [
        (2, json!({"has_more":true})),
        (2, json!({"has_more":true,"last_id":"1"})),
        (2, json!({"has_more":"true","last_id":"bad"})),
        (2, json!({"data":vec![json!({"id":"extra"});1001]})),
        (16, json!({"has_more":true,"last_id":"16"})),
    ] {
        let f = Fixture::new();
        let path = f.home.path().join("models.json");
        let before = r#"{"models":{"saved":{"context_window":1234}}}"#;
        fs::write(&path, before).unwrap();
        let child = f
            .cmd(&["--provider", "anthropic", "--api-base", &f.base, "models"])
            .spawn()
            .unwrap();
        let mut url = "/v1/models?limit=1000".to_owned();
        for cursor in 1..pages {
            reply(
                f.request(&url),
                200,
                json!({"data":[{"id":format!("model-{cursor}")}],"has_more":true,"last_id":cursor.to_string()}),
            );
            url = format!("/v1/models?limit=1000&after_id={cursor}");
        }
        let mut final_page = end;
        if final_page.get("data").is_none() {
            final_page["data"] = json!([{"id":"last"}]);
        }
        reply(f.request(&url), 200, final_page);
        let out = child.wait_with_output().unwrap();
        assert!(!out.status.success());
        assert!(out.stdout.is_empty());
        assert!(String::from_utf8_lossy(&out.stderr).contains("model list"));
        assert!(f.server.try_recv().unwrap().is_none());
        assert_eq!(fs::read_to_string(&path).unwrap(), before);
    }
}

#[test]
fn repeated_discovery_rows_refresh_only_the_fields_they_supply() {
    let f = Fixture::new();
    let child = f.cmd(&["--api-base", &f.base, "models"]).spawn().unwrap();
    reply(
        f.request("/models"),
        200,
        json!({"models":[
            {"slug":"seen","context_window":777,"display_name":"Old","input_modalities":["text"]},
            {"slug":"seen","display_name":"Current","context_window":-1},
            {"slug":"seen"}
        ]}),
    );
    success(child);
    assert_eq!(
        f.read("models.json")["models"]["seen"],
        json!({"context_window":777,"display_name":"Current","input_modalities":["text"]})
    );
}

#[test]
fn implicit_current_profile_stays_offline_until_its_endpoint_changes() {
    let f = Fixture::new();
    let path = f.home.path().join("config.json");
    let mut cfg =
        json!({"provider":"openai-chat", "auth":"none", "api_base":f.base,"model":"local"});
    let profile = cfg.clone();
    cfg["connections"] =
        json!({"current":{"name":"Current","config":profile,"models":["local","saved-first"]}});
    fs::write(&path, cfg.to_string()).unwrap();
    let mut terminal = super::terminal::Terminal::open(&f, &[]);
    terminal.wait("Ask anything");
    terminal.send("\x1bp");
    terminal.wait("saved-first");
    terminal.send("\x1b");
    terminal.wait("shortcuts");
    cfg["connections"]["current"]["models"] = json!(["local", "saved-other"]);
    fs::write(&path, cfg.to_string()).unwrap();
    terminal.send("\x1bp");
    terminal.wait_for("saved-other", "saved-first");
    terminal.send("\x1b");
    terminal.wait("shortcuts");
    assert!(f.server.try_recv().unwrap().is_none());
    cfg["connections"]["current"]["config"]["api_base"] = json!(format!("{}/changed", f.base));
    fs::write(&path, cfg.to_string()).unwrap();
    terminal.send("\x1bp");
    reply(
        f.request("/models"),
        200,
        json!({"data":[{"id":"live-name"}]}),
    );
    terminal.wait_for("live-name", "saved-other");
    terminal.send("\x1b");
    terminal.wait("shortcuts");
    terminal.finish();
    assert!(f.server.try_recv().unwrap().is_none());
}

#[test]
fn discovery_rejects_hidden_rows_and_keeps_untrusted_names_on_one_line() {
    let f = Fixture::new();
    let child = f.cmd(&["--api-base", &f.base, "models"]).spawn().unwrap();
    reply(
        f.request("/models"),
        200,
        json!({"models":[
            {"slug":"hidden","visibility":false},
            {"slug":"private","visibility":null},
            {"slug":"blank","visibility":""},
            {"slug":"invalid\nrow"},
            {"slug":"real","visibility":"list","display_name":"Good\nforged\x1b[31m"},
            {"slug":"ok"}
        ]}),
    );
    assert_eq!(success(child), "real  (Good forged)\nok\n");
    let models = f.read("models.json");
    assert_eq!(models["models"]["real"]["display_name"], "Good forged");
    assert!(models["models"].get("invalid\nrow").is_none());
}

#[test]
fn catalog_sync_diagnostics_omit_private_urls() {
    let f = Fixture::new();
    let path = "/private-catalog?key=fixture-private";
    let url = format!("{}{path}", f.base);
    let child = f
        .cmd(&["models", "--sync", "--catalog-url", &url])
        .spawn()
        .unwrap();
    reply(f.request(path), 503, json!({"error":"private body"}));
    let output = child.wait_with_output().unwrap();
    assert_eq!(output.status.code(), Some(1));
    assert!(output.stdout.is_empty());
    let error = String::from_utf8(output.stderr).unwrap();
    assert!(error.contains("503"), "{error}");
    assert!(
        !error.contains("private") && !error.contains(&f.base),
        "{error}"
    );
    assert!(!f.home.path().join("models.json").exists());
}

#[test]
fn discovery_keeps_the_rotated_login_after_a_slow_refresh() {
    let f = Fixture::new();
    f.seed(1);
    let discover = || {
        f.cmd(&["--auth", "chatgpt", "--api-base", &f.base, "models"])
            .spawn()
            .unwrap()
    };
    let child = discover();
    let mut refresh = f.request("/api/accounts/oauth/token");
    assert_eq!(super::form(&mut refresh)["refresh_token"], "refresh");
    // A server may retire the old token immediately, then take longer than
    // the five-second discovery deadline to return its replacement.
    std::thread::sleep(std::time::Duration::from_millis(5300));
    reply(
        refresh,
        200,
        json!({"refresh_token":"rotated", "access_token":"fresh","expires_in":3600}),
    );
    let finish = |process| {
        let list = f.request("/models");
        assert_eq!(super::header(&list, "Authorization"), Some("Bearer fresh"));
        reply(list, 200, json!({"models":[]}));
        assert_eq!(success(process), "");
    };
    finish(child);
    assert_eq!(
        f.read("auth.json")["accounts"]["u"]["refresh_token"],
        "rotated"
    );
    finish(discover());
}

#[test]
fn model_info_uses_the_selected_connection_and_never_runs_inference() {
    let f = Fixture::new();
    let args = [
        "--api-base",
        &f.base,
        "--model",
        "team-model",
        "--api-key-env",
        "TEAM_KEY",
    ];
    let run = |key: &str| {
        let mut cmd = f.cmd(&args);
        cmd.env("TEAM_KEY", key);
        cmd
    };
    let child = run("first-key")
        .args(["models", "--metadata"])
        .spawn()
        .unwrap();
    reply(
        f.request("/models"),
        200,
        json!({"data":[
            {"id":"team-model","context_window":272000,"max_context_window":872000,
             "effective_context_window_percent":95,"max_output_tokens":8192,
             "input_modalities":["text","image"],"model_messages":{"hidden":"service-secret"}},
            {"id":"invisible","visibility":"hide"}
        ]}),
    );
    let public = success(child);
    assert!(!public.contains("invisible") && !public.contains("service-secret"));
    let cache = f.read("models.json");
    assert!(!cache.to_string().contains("first-key"));
    let inspect = |key| {
        let mut child = run(key).stdin(Stdio::piped()).spawn().unwrap();
        writeln!(child.stdin.take().unwrap(), "/model-info --offline\n/quit").unwrap();
        success(child)
    };
    let summary = inspect("first-key");
    for expected in [
        "872,000",
        "828,400",
        "272,000",
        "8,192",
        "Discovery",
        "UTC",
        "image",
        "Pricing  unknown",
    ] {
        assert!(
            summary.contains(expected),
            "{expected} missing from {summary}"
        );
    }
    assert!(!summary.contains("first-key"));
    let other = inspect("second-key");
    assert!(
        !other.contains("872,000") && !other.contains("828,400"),
        "{other}"
    );
    assert!(f.server.try_recv().unwrap().is_none());
}

#[test]
fn discovered_efforts_reach_the_picker_and_the_request() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        json!({"api_base":f.base,"session_titles":"off"}).to_string(),
    )
    .unwrap();
    let levels = [
        "low",
        "medium",
        "high",
        "xhigh",
        "max",
        "ultra",
        "persistent",
    ];
    let models = [("gpt-6.3-astra", 7), ("gpt-6.2-sol", 6), ("gpt-6-luna", 5)];
    let listing = json!({"data":[
        {"id":models[0].0,"supported_reasoning_levels":levels.map(|effort|json!({"effort":effort}))},
        {"id":models[1].0,"supported_reasoning_levels":&levels[..6]},
        {"id":models[2].0,"supported_reasoning_levels":&levels[..5]},
        {"id":"custom-model","supported_reasoning_levels":["high","deep-v2"]}
    ]});
    let mut rows = Vec::new();
    for (model, count) in models {
        let mut t = super::terminal::Terminal::sized(&f, &["--model", model], 40, 110);
        t.wait("Ask anything");
        t.send("/model-info\r");
        reply(f.request("/models"), 200, listing.clone());
        let expected = levels[..count].join(" · ");
        t.wait(&format!("Provider efforts  {expected}"));
        t.send("/effort\r");
        t.wait(&format!("/effort {}", levels[count - 1]));
        assert!(t.visible().contains("Effort · provider discovery"));
        let screen = t.visible();
        let choices: Vec<_> = screen
            .lines()
            .filter_map(|line| {
                line.trim()
                    .trim_start_matches("❯ ")
                    .strip_prefix("/effort ")
            })
            .collect();
        assert_eq!(choices, levels[..count], "{model}: {screen}");
        let selected = choices.last().unwrap();
        t.send(&format!("{selected}\r"));
        t.wait(&format!("Reasoning effort: {selected}"));
        t.send("hello\r");
        let mut req = f.request("/responses");
        let data = body(&mut req);
        assert_eq!(data["model"], model);
        assert_eq!(data["reasoning"]["effort"], *selected);
        let rank = |s: &str| levels.iter().position(|v| *v == s).unwrap() as u64 + 1;
        let mut row: Vec<_> = choices.iter().map(|level| rank(level)).collect();
        row.push(rank(data["reasoning"]["effort"].as_str().unwrap()));
        rows.push(row);
        reply(req, 200, text("effort received"));
        t.wait("effort received");
        t.finish();
    }
    // The CLI must consult the same cached account/model evidence, not a global vocabulary.
    for (model, level) in [
        (models[0].0, "persistent"),
        (models[1].0, "ultra"),
        ("custom-model", "deep-v2"),
    ] {
        let child = f.task(&["--model", model, "--effort", level]);
        let mut req = f.request("/responses");
        assert_eq!(body(&mut req)["reasoning"]["effort"], level);
        reply(req, 200, text("ok"));
        success(child);
    }
    let rejected = f
        .task(&["--model", models[1].0, "--effort", "persistent"])
        .wait_with_output()
        .unwrap();
    assert_eq!(rejected.status.code(), Some(2));
    assert!(f.server.try_recv().unwrap().is_none());
    super::design::observe("effortPicker.json", &rows);
}

#[test]
fn model_info_is_a_terminal_command_and_checks_explicit_limits() {
    let f = Fixture::new();
    let mut t = super::terminal::Terminal::open(&f, &["--api-base", &f.base]);
    t.wait("Ask anything");
    t.send("/model-info\r");
    reply(
        f.request("/models"),
        200,
        json!({"data":[{"id":"gpt-6.3-astra","context_window":272000,"max_context_window":872000,"max_output_tokens":128000}]}),
    );
    t.wait("Price snapshot");
    assert!(t.visible().contains("872,000"), "{}", t.visible());
    assert!(t.visible().contains("255,616"));
    t.finish();
    let cache = f.read("models.json");
    let mut t = super::terminal::Terminal::open(&f, &["--api-base", &f.base]);
    t.wait("Ask anything");
    t.send("/model-info\r");
    reply(f.request("/models"), 403, json!({"error":"not available"}));
    t.wait("showing local evidence");
    t.wait("872,000");
    t.finish();
    assert_eq!(cache, f.read("models.json"));
    assert!(f.server.try_recv().unwrap().is_none());
    for (key, n) in [("context_window", 872001), ("max_output_tokens", 128001)] {
        fs::write(
            f.home.path().join("config.json"),
            json!({"api_base":f.base,(key):n}).to_string(),
        )
        .unwrap();
        let out = f.cmd(&[]).output().unwrap();
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && error.contains("connection maximum"),
            "{error}"
        );
    }
}
