//! Check model capabilities through sync, interactive selection and the wire.

// Rust guideline compliant 2026-08-12

use super::{Fixture, body, reply, success, text};
use serde_json::json;
use std::{fs, io::Write, process::Stdio};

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
