//! Exercise every effort subset through the same cache and route as a model switch.

// Rust guideline compliant 2026-08-12

use super::*;
use std::fs;

#[test]
fn effort_selection_matrix() {
    let home = tempfile::tempdir().unwrap();
    let store = Store(home.path().to_owned());
    let mut route = Route {
        provider: crate::config::RESPONSES.into(),
        base: "https://local.invalid".into(),
        model: "model".into(),
        effort: String::new(),
        mode: "none".into(),
        key: None,
        gateway: Value::Null,
    };
    let mut rows = Vec::new();
    for mask in 0..(1 << LEVELS.len()) {
        let offered: Vec<_> = LEVELS
            .into_iter()
            .enumerate()
            .filter_map(|(i, level)| (mask & (1 << i) != 0).then_some(level))
            .collect();
        let cache = json!({"efforts":{"local.invalid":{"model":offered.join(" ")}}});
        fs::write(home.path().join("models.json"), cache.to_string()).unwrap();
        let mut row = Vec::new();
        for want in LEVELS {
            route.effort = want.into();
            fit(&store, &mut route);
            let result = route.effort.as_str();
            if offered.contains(&want) || offered.is_empty() {
                assert_eq!(result, want);
            } else {
                assert!(offered.contains(&result));
            }
            row.push(LEVELS.iter().position(|v| *v == result).unwrap());
        }
        rows.push(row);
    }
    crate::receipts::observe("effort.json", &rows);
}

#[test]
fn effort_sources_keep_the_connection_and_model_boundary() {
    use super::effort::Source;
    let home = tempfile::tempdir().unwrap();
    let store = Store(home.path().into());
    let mut route = Route {
        provider: crate::config::RESPONSES.into(),
        base: crate::auth::RESOURCE.into(),
        model: "gpt-6-astra".into(),
        effort: "high".into(),
        mode: "none".into(),
        key: None,
        gateway: Value::Null,
    };
    let scope = crate::transport::model_scope(&store, &route);
    let now = crate::auth::now() as u64;
    let mut rows = vec![];
    // Use an actual bundled profile and a deliberately different synchronized list.
    // The provider includes an opaque future ID, malformed entries and a duplicate.
    for case in 0..12 {
        let mut entry = json!({"id":"gpt-6-astra", "supported_reasoning_levels":[
            {"effort":"high"},"ultra","persistent","deep-v2","high","bad level","bad\nvalue"
        ]});
        let mut at = now;
        match case {
            1 => entry["supported_reasoning_levels"] = json!([]),
            2 => entry = json!({"reasoning":false}),
            3 => at = 1,
            4 => at = now + 3600,
            5 => at = 0,
            6..=9 => entry = json!({}),
            _ => (),
        }
        let mut snapshot = metadata::public_fields(&entry);
        snapshot["observed_at"] = json!(at);
        let mut cache = json!({"discovery":{(scope.clone()):{"models":{"gpt-6-astra":snapshot}}}});
        if case != 8 && case != 9 {
            cache["efforts"]["openai"]["gpt-6-astra"] =
                json!(if case == 7 { "" } else { "minimal medium" });
        }
        fs::write(home.path().join("models.json"), cache.to_string()).unwrap();
        route.model = if matches!(case, 9 | 11) {
            "other-test-model"
        } else {
            "gpt-6-astra"
        }
        .into();
        route.key = (case == 10).then(|| "ANOTHER_ACCOUNT_KEY".to_string());
        let options = effort::options(&store, &route);
        let source = match options.source {
            Source::Provider => 1,
            Source::Synced => 2,
            Source::Bundled => 3,
            Source::Unverified => 4,
        };
        let mut row = vec![source, usize::from(options.stale)];
        row.extend(options.levels.iter().map(|v| match v.as_str() {
            "minimal" => 1,
            "low" => 2,
            "medium" => 3,
            "high" => 4,
            "xhigh" => 5,
            "max" => 6,
            "ultra" => 7,
            "persistent" => 8,
            "deep-v2" => 9,
            _ => panic!("unexpected effort {v}"),
        }));
        rows.push(row);
    }
    crate::receipts::observe("effortSources.json", &rows);
}

#[test]
fn reviewed_catalog_drives_sessions_and_compaction() {
    use crate::{auth, compaction::Policy, usage::Meter};
    let home = tempfile::tempdir().unwrap();
    let store = Store(home.path().to_owned());
    let mut rows = vec![];
    for id in metadata::OPENAI.as_object().unwrap().keys() {
        let mut route = Route {
            provider: crate::config::RESPONSES.into(),
            base: auth::RESOURCE.into(),
            model: id.clone(),
            mode: "api_key".into(),
            key: None,
            gateway: Value::Null,
            effort: "high".into(),
        };
        let now = metadata::OPENAI[id]["verified_at"].as_u64().unwrap();
        let meter = Meter::resolve_at(&store, id, &Value::Null, Some(&route), now);
        let p = &meter.profile;
        let b = Policy::resolve(&Value::Null, &route.provider, id, &meter)
            .unwrap()
            .budget(0)
            .unwrap();
        let mut row = vec![
            b.window,
            p.fields["max_input_tokens"].as_u64().unwrap_or_default(),
            p.fields["max_output_tokens"].as_u64().unwrap(),
            meter.price_break().unwrap().above,
            b.limit,
        ];
        route.mode = "codex".into();
        route.base = auth::codex::BASE.into();
        let codex = Meter::resolve_at(&store, id, &Value::Null, Some(&route), now);
        row.extend([
            codex.profile.fields["context_window"]
                .as_u64()
                .unwrap_or_default(),
            codex.profile.maximum.unwrap_or_default(),
            p.price_time.unwrap(),
        ]);
        assert!(codex.profile.reference && !p.reference);
        for key in ["per_million", "long"] {
            row.extend(
                meter.pricing[key]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|v| (v.as_f64().unwrap() * 1000.0).round() as u64),
            );
        }
        rows.push(row);
    }
    crate::receipts::observe("resolvedCatalog.json", &rows);
}

#[test]
fn provider_rank_and_tier_fallback_respect_scope_and_age() {
    use crate::{auth, compaction::Policy, usage::Meter};
    let home = tempfile::tempdir().unwrap();
    let store = Store(home.path().into());
    let mut route = Route {
        provider: crate::config::RESPONSES.into(),
        base: auth::RESOURCE.into(),
        model: "gpt-6.3-astra".into(),
        mode: "api_key".into(),
        key: None,
        gateway: Value::Null,
        effort: "high".into(),
    };
    let model = route.model.clone();
    let scope = crate::transport::model_scope(&store, &route);
    let now = metadata::OPENAI[&model]["verified_at"].as_u64().unwrap();
    let catalog = json!({"limit":{"context":400000,"input":350000,"output":50000},
        "cost":{"input":1,"output":4,"cache_read":0.5,
          "tiers":[{"tier":{"type":"context","size":200000},"input":3,"output":6}]}});
    let mut data = metadata::catalog_fields(&catalog);
    data["observed_at"] = json!(now);
    let mut cache = json!({"profiles":{"openai":{(model.clone()):data}},
        "discovery":{(scope.clone()):{"models":{(model.clone()):{"observed_at":now,"context_window":600000,"max_output_tokens":4096}}}}});
    let get = |route: &Route, cache: &Value| {
        store
            .write("models.json", cache.to_string().as_bytes())
            .unwrap();
        Meter::resolve_at(&store, &route.model, &Value::Null, Some(route), now)
    };
    let initial = get(&route, &cache);
    assert_eq!(initial.profile.maximum, Some(600000));
    assert_eq!(initial.profile.fields["max_output_tokens"], 4096);
    assert_eq!(initial.price_break().unwrap().above, 272000);
    cache["discovery"][&scope]["models"][&model]["observed_at"] = json!(now - 86401);
    let old = get(&route, &cache);
    assert_eq!(old.profile.maximum, Some(1050000));
    assert_eq!(old.profile.fields["max_output_tokens"], 128000);
    // A later catalog sync takes over one second after documentation expires.
    let expiry = now + 30 * 86400;
    cache["profiles"]["openai"][&model]["observed_at"] = json!(expiry);
    store
        .write("models.json", cache.to_string().as_bytes())
        .unwrap();
    let at = |t| Meter::resolve_at(&store, &route.model, &Value::Null, Some(&route), t);
    assert_eq!(at(expiry).profile.maximum, Some(1050000));
    assert_eq!(at(expiry + 1).profile.maximum, Some(400000));
    assert_eq!(at(expiry + 1).price_break().unwrap().above, 200000);
    route.model = "new-model".into();
    cache["profiles"]["openai"]["new-model"] = data.clone();
    let fallback = get(&route, &cache);
    let budget = Policy::resolve(&Value::Null, &route.provider, &route.model, &fallback)
        .unwrap()
        .budget(0)
        .unwrap();
    assert_eq!((budget.limit, budget.window), (183616, 400000));
    assert_eq!(fallback.price_break().unwrap().multiplier, Some(3.0));
    route.base = "https://example.invalid".into();
    assert!(get(&route, &cache).price_break().is_none());
    let mut bad = catalog;
    bad["cost"]["tiers"][0]["input"] = json!(-1);
    assert!(metadata::catalog_fields(&bad).get("pricing").is_none());
}
