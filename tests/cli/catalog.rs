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
