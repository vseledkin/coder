//! Compare provider requests and decoded replies with the isolated reference runtime.

// Rust guideline compliant 2026-08-12

use super::*;
use std::{collections::BTreeMap, process::Command};

fn fixtures(kind: &str) -> Vec<Value> {
    let temp = tempfile::tempdir().unwrap();
    let fixtures = Command::new("python3")
        .args(["-I", "-B", "tests/provider_requests.py", kind])
        .env_clear()
        .env("PATH", std::env::var_os("PATH").unwrap())
        .env("HOME", temp.path())
        .env("TMPDIR", temp.path())
        .output()
        .unwrap();
    assert!(
        fixtures.status.success(),
        "{}",
        String::from_utf8_lossy(&fixtures.stderr)
    );
    fixtures
        .stdout
        .split(|b| *b == b'\n')
        .filter(|row| !row.is_empty())
        .map(|row| serde_json::from_slice(row).unwrap())
        .collect()
}

#[test]
#[ignore = "requires the reference checkout and Python 3"]
fn reference_parity_provider_requests() {
    let temp = tempfile::tempdir().unwrap();
    let store = Store(temp.path().to_owned());
    let client = reqwest::blocking::Client::new();
    let oauth = OpenAi::new(&client);
    let mut mismatches = BTreeMap::new();
    let mut scenarios = BTreeMap::new();
    let mut failed = 0;
    for case in fixtures("requests") {
        let cfg = &case["cfg"];
        let route = Route {
            provider: cfg["provider"].as_str().unwrap().into(),
            model: cfg["model"].as_str().unwrap().into(),
            base: cfg["api_base"].as_str().unwrap().into(),
            // A Chat body can omit effort entirely, independently of "off".
            effort: match &cfg["reasoning_effort"] {
                Value::Null => String::new(),
                value => value.as_str().unwrap().into(),
            },
            mode: "none".into(),
            key: None,
            gateway: Value::Null,
        };
        let mut http = Transport::new(&store, &route, &oauth, None).unwrap();
        http.configure_request(cfg);
        http.session_id = uuid::Uuid::parse_str(case["id"].as_str().unwrap()).unwrap();
        let history = case["items"].as_array().unwrap();
        let prompt = case["prompt"].as_str().unwrap();
        let tools = case["tools"].as_array().unwrap();
        let actual = match route.provider.as_str() {
            CHAT => chat_body(&http, history, prompt, tools),
            ANTHROPIC => anthropic_body(&http, history, prompt, tools, temp.path(), &[]).0,
            RESPONSES => responses_body(&http, history, prompt, tools, case["plan"] == true),
            _ => unreachable!(),
        };
        let variants = scenarios
            .entry(route.provider.clone())
            .or_insert_with(HashSet::new);
        assert!(
            variants.insert((cfg.to_string(), !tools.is_empty(), case["plan"] == true)),
            "duplicate request fixture for {cfg}"
        );
        let expected = &case["expected"];
        if actual != *expected {
            failed += 1;
            for key in expected
                .as_object()
                .unwrap()
                .keys()
                .chain(actual.as_object().unwrap().keys())
            {
                if actual.get(key) != expected.get(key) {
                    mismatches
                        .entry(format!("{} {key}", route.provider))
                        .or_insert_with(|| {
                            format!(
                                "{} {} {} expected {} got {}",
                                route.base, route.model, route.effort, expected[key], actual[key]
                            )
                        });
                }
            }
        }
    }
    // Keep the three provider matrices independent. One enlarged family
    // must not mask a missing fixture or duplicate in another.
    for (provider, expected) in [(CHAT, 1264), (RESPONSES, 224), (ANTHROPIC, 168)] {
        assert_eq!(scenarios[provider].len(), expected, "{provider} fixtures");
    }
    let count: usize = scenarios.values().map(HashSet::len).sum();
    assert_eq!(
        failed, 0,
        "{failed}/{count} request mismatches. First per field: {mismatches:#?}"
    );
    println!("{count} request bodies matched");
}

#[test]
fn chat_effort_and_replay_follow_the_service_and_tagged_model() {
    let temp = tempfile::tempdir().unwrap();
    let store = Store(temp.path().to_owned());
    store
        .write(
            "models.json",
            br#"{"efforts":{"api.minimax.io":{"MiniMax-M4":"low high"}}}"#,
        )
        .unwrap();
    let client = reqwest::blocking::Client::new();
    let oauth = OpenAi::new(&client);
    let history = [json!({"role":"assistant","content":"answer","reasoning_content":"prior"})];
    for (host, model, replay, fields) in [
        (
            "api.minimax.io",
            "vendor/MiniMax-M4@pool",
            true,
            json!({"reasoning_effort":"high"}),
        ),
        (
            "api.minimax.io.",
            "vendor/MiniMax-M4@pool",
            true,
            json!({"reasoning_effort":"high"}),
        ),
        ("proxy.invalid", "vendor/MiniMax-M4@pool", true, json!({})),
        (
            "api.deepseek.com.",
            "hosted-reasoner",
            true,
            json!({"thinking":{"type":"enabled"}}),
        ),
        ("notdeepseek.com", "hosted-reasoner", false, json!({})),
        (
            "openrouter.ai.",
            "hosted-reasoner",
            true,
            json!({"reasoning":{"effort":"high"}}),
        ),
        ("openrouter.ai.example", "hosted-reasoner", false, json!({})),
    ] {
        let route = Route {
            provider: CHAT.into(),
            model: model.into(),
            base: format!("https://{host}/v1"),
            effort: "high".into(),
            mode: "none".into(),
            key: None,
            gateway: Value::Null,
        };
        if host.starts_with("api.minimax.io") {
            assert_eq!(crate::catalog::efforts(&store, &route), ["low", "high"]);
        }
        let http = Transport::new(&store, &route, &oauth, None).unwrap();
        let body = chat_body(&http, &history, "test", &[]);
        assert_eq!(body["model"], model, "{host}");
        assert_eq!(
            body["messages"][1]["reasoning_content"].as_str(),
            replay.then_some("prior"),
            "{host}"
        );
        for key in [
            "reasoning_effort",
            "thinking",
            "reasoning",
            "enable_thinking",
        ] {
            assert_eq!(body.get(key), fields.get(key), "{host} {key}");
        }
    }
}

#[test]
fn chat_reselects_key_but_keeps_stream_options_omitted() {
    use std::time::Duration;
    use tiny_http::{Header, Method, Response, Server};

    let tmp = tempfile::tempdir().unwrap();
    let store = Store(tmp.path().to_owned());
    let server = Server::http("127.0.0.1:0").unwrap();
    let id = uuid::Uuid::new_v4().simple();
    let name = format!("CODER_TEST_{id}");
    let route = Route {
        provider: CHAT.into(),
        model: "fixture".into(),
        base: format!("http://{}/v1", server.server_addr()),
        effort: String::new(),
        mode: "api_key".into(),
        key: Some(name.clone()),
        gateway: Value::Null,
    };
    let client = reqwest::blocking::Client::builder()
        .no_proxy()
        .build()
        .unwrap();
    let mut oauth = OpenAi::new(&client);
    oauth.base = route.base.clone();
    let http = Transport::new(&store, &route, &oauth, None).unwrap();
    let history = [json!({"role":"user","content":"probe"})];
    let original = chat_body(&http, &history, "fixture", &[]);
    assert!(original["stream"] == true);
    let mut reduced = original.clone();
    let options = reduced.as_object_mut().unwrap().remove("stream_options");
    assert!(options == Some(json!({"include_usage":true})));

    // Same transport and input both times. Rotate only after a successful
    // return, never inside the compatibility resend.
    for (call, answer) in ["first", "second"].into_iter().enumerate() {
        let key = format!("{id}-{call}");
        assert!(std::env::var_os(&name).is_none());
        assert!(matches!(store.set_key(&name, Some(key.clone())), Ok(true)));
        assert!(store.load().unwrap().saved_key(&name) == Some(key.as_str()));
        std::thread::scope(|scope| {
            let peer = scope.spawn(|| {
                let receive = |expected: &Value| {
                    let mut req = server
                        .recv_timeout(Duration::from_secs(5))
                        .unwrap()
                        .expect("missing Chat POST");
                    assert!(req.method() == &Method::Post && req.url() == "/v1/chat/completions");
                    let bearer = format!("Bearer {key}");
                    let auth = req
                        .headers()
                        .iter()
                        .filter(|h| h.field.equiv("Authorization"))
                        .map(|h| h.value.as_str());
                    assert!(auth.eq([bearer.as_str()]), "wrong Chat credential");
                    assert!(!req.headers().iter().any(|h| h.field.equiv("x-api-key")));
                    let body: Value = serde_json::from_reader(req.as_reader()).unwrap();
                    assert!(&body == expected, "wrong Chat body");
                    req
                };
                if call == 0 {
                    let error = r#"{"error":{"message":"unsupported stream_options"}}"#;
                    receive(&original)
                        .respond(Response::from_string(error).with_status_code(400))
                        .unwrap();
                }
                let delta = json!({"choices":[{
                    "index":0, "delta":{"content":answer}, "finish_reason":"stop"
                }]});
                let sse = Header::from_bytes("Content-Type", "text/event-stream").unwrap();
                let data = format!("data: {delta}\n\ndata: [DONE]\n\n");
                receive(&reduced)
                    .respond(Response::from_string(data).with_header(sse))
                    .unwrap();
            });
            let result = http.chat_request(original.clone());
            peer.join().unwrap();
            assert!(result.is_ok_and(|v| v["choices"][0]["message"]["content"] == answer));
            assert!(server.try_recv().unwrap().is_none());
        });
    }
}

#[test]
#[ignore = "requires the reference checkout and Python 3"]
fn reference_parity_provider_replies() {
    let cases = fixtures("replies");
    let mut mismatches = Vec::new();
    for case in &cases {
        let provider = case["provider"].as_str().unwrap();
        let data = case["wire"].clone();
        let mut turn = match provider {
            RESPONSES => decode_response(data),
            CHAT => decode_chat(data, &[]),
            ANTHROPIC => decode_anthropic(data),
            _ => unreachable!(),
        }
        .unwrap();
        if case["keep"] == false {
            omit_reasoning(&mut turn.items, provider);
        }
        let calls: Vec<_> = turn.calls.into_iter().map(|call| json!({
            "id":call.id, "name":call.name, "args":serde_json::from_str::<Value>(&call.args).unwrap(),
            "incomplete":call.incomplete
        })).collect();
        let actual =
            json!({"items":turn.items,"text":turn.text,"calls":calls,"cutoff":turn.cutoff});
        for key in ["items", "text", "calls", "cutoff"] {
            if actual[key] != case["expected"][key] {
                mismatches.push(format!(
                    "{provider} {} keep={} {key}: {} expected {}",
                    case["index"], case["keep"], actual[key], case["expected"][key]
                ));
            }
        }
    }
    assert!(cases.len() >= 34);
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
    println!("{} provider replies matched", cases.len());
}

#[test]
#[ignore = "requires the reference checkout and Python 3"]
fn reference_parity_pricing_and_rounding() {
    let temp = tempfile::tempdir().unwrap();
    let store = Store(temp.path().to_owned());
    let cases = fixtures("pricing");
    assert!(cases.len() >= 110, "incomplete pricing fixtures");
    store
        .write(
            "models.json",
            &serde_json::to_vec(&cases[0]["cache"]).unwrap(),
        )
        .unwrap();
    let mut failures = Vec::new();
    let mut n = 0;
    for case in cases {
        let model = case["model"].as_str().unwrap();
        let mut meter = crate::usage::Meter::new(&store, model, &case);
        for step in case["steps"].as_array().unwrap() {
            n += 1;
            let cost = meter.record(&step["usage"], false).cost;
            let meta = meter.meta();
            let same = |a: Option<f64>, b: Option<f64>| match (a, b) {
                (Some(x), Some(y)) => (x - y).abs() < 1e-12,
                (None, None) => true,
                _ => false,
            };
            if !same(cost, step["charge"].as_f64())
                || !same(meta["cost_usd"].as_f64(), step["total"].as_f64())
                || meta["cost_known"] != step["known"]
            {
                failures.push(format!(
                    "{model} input {} · expected {} total {} · got {cost:?} total {}",
                    step["usage"], step["charge"], step["total"], meta["cost_usd"]
                ));
            }
        }
    }
    assert!(
        failures.is_empty(),
        "{} of {n} price checks differed\n{}",
        failures.len(),
        failures.join("\n")
    );
    println!("{n} price checks matched");
}

#[test]
#[ignore = "requires the reference checkout and Python 3"]
fn reference_parity_offline_model_catalog() {
    let temp = tempfile::tempdir().unwrap();
    let store = Store(temp.path().to_owned());
    let cases = fixtures("catalog");
    for (name, data) in [
        ("models", include_str!("../capabilities.json")),
        ("efforts", include_str!("../efforts.json")),
    ] {
        let inventory: Value = serde_json::from_str(data).unwrap();
        assert!(
            cases[0][name] == inventory,
            "bundled {name} inventory changed"
        );
    }
    let routes = cases[0]["routes"].as_array().unwrap();
    assert!(routes.len() >= 7853);
    for case in routes {
        let route = Route {
            provider: RESPONSES.into(),
            base: case[0].as_str().unwrap().into(),
            model: case[1].as_str().unwrap().into(),
            effort: "high".into(),
            mode: "none".into(),
            key: None,
            gateway: Value::Null,
        };
        assert_eq!(
            json!(crate::catalog::efforts(&store, &route)),
            case[2],
            "{case}"
        );
    }
    println!("{} effort lookups matched", routes.len());
    let windows = cases[0]["windows"].as_object().unwrap();
    assert!(windows.len() >= 5142);
    let mut mismatches = Vec::new();
    for (model, expected) in windows {
        let meter = crate::usage::Meter::new(&store, model, &Value::Null);
        let actual = meter.meta()["context_window"].clone();
        if actual != *expected {
            mismatches.push(format!("{model} expected {expected} got {actual}"));
        }
    }
    assert!(
        mismatches.is_empty(),
        "{} of {} context windows differed, including {:?}",
        mismatches.len(),
        windows.len(),
        &mismatches[..mismatches.len().min(5)]
    );
    println!("{} context window lookups matched", windows.len());
}
