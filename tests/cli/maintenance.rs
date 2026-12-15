//! Run maintenance commands with isolated homes and a local provider.

// Rust guideline compliant 2026-08-12

use super::{Fixture, bash, body, events, header, reply, success, text};
use serde_json::json;
use std::{fs, os::unix::fs::PermissionsExt, process::Command, time::Duration};
use wait_timeout::ChildExt;

#[test]
fn check_resolves_regional_presets_and_accepts_endpoint_flags_in_either_position() {
    let f = Fixture::new();
    for args in [
        &["check", "unknown"][..],
        &["check", "--provider", "unknown"],
    ] {
        let out = f.cmd(args).output().unwrap();
        assert_eq!(out.status.code(), Some(2));
    }
    for service in ["bedrock", "bedrock-openai"] {
        let out = f
            .cmd(&["check", service])
            .env("AWS_REGION", "invalid")
            .env("AWS_DEFAULT_REGION", "eu-west-1")
            .env("HTTPS_PROXY", "http://127.0.0.1:1")
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1));
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("AWS_BEARER_TOKEN_BEDROCK"),
            "{out:?}"
        );
    }
    for (args, effort) in [
        (
            vec!["--api-base", &f.base, "--effort", "high", "check", "azure"],
            "high",
        ),
        (vec!["check", "azure", "--api-base", &f.base], "low"),
        (
            vec![
                "--effort",
                "high",
                "check",
                "azure",
                "--api-base",
                &f.base,
                "--effort",
                "medium",
            ],
            "medium",
        ),
    ] {
        let child = f
            .cmd(&args)
            .args(["--model", "deployment"])
            .env("AZURE_OPENAI_API_KEY", "do-not-forward")
            .spawn()
            .unwrap();
        let req = f.request("/models");
        assert!(header(&req, "Authorization").is_none());
        reply(req, 200, json!({"data":[{"id":"other"}]}));
        let mut req = f.request("/responses");
        assert!(header(&req, "Authorization").is_none());
        let sent = body(&mut req);
        assert_eq!(sent["model"], "deployment");
        assert_eq!(sent["reasoning"]["effort"], effort);
        events(
            req,
            json!({"type":"response.completed","response":bash("echo freehand-check && cat check_token.txt")}),
        );
        reply(f.request("/responses"), 200, text("ok"));
        assert!(success(child).contains("round trip passed"));
    }
}

#[test]
fn check_preserves_connection_options_only_at_the_configured_address() {
    let f = Fixture::new();
    let settings = json!({
        "api_base":f.base, "api_key_env":"SAVED_KEY", "model":"team-default",
        "accounts":{"team-":"example"}, "max_output_tokens":1234, "parallel_tool_calls":false,
        "model_options":{"team-selected":{"max_output_tokens":5678,"service_tier":"priority"}},
        "stream":false
    });
    fs::write(f.home.path().join("config.json"), settings.to_string()).unwrap();
    let out = f
        .cmd(&["check", "--api-key-env", "MISSING"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&out.stderr).contains("--api-key-env"));
    assert!(f.server.try_recv().unwrap().is_none());
    for (path, key) in [("", "saved"), ("/other", "override")] {
        let mut cmd = f.cmd(&[
            "--model",
            "team-default",
            "check",
            "--model",
            "team-selected",
            "--effort",
            "medium",
            "--api-base",
            &format!("{}{path}/", f.base),
        ]);
        if !path.is_empty() {
            cmd.args(["--api-key-env", "OVERRIDE_KEY"]);
        }
        let child = cmd
            .env("SAVED_KEY", "saved")
            .env("OVERRIDE_KEY", "override")
            .spawn()
            .unwrap();
        let req = f.request(&format!("{path}/models"));
        assert_eq!(
            header(&req, "Authorization").unwrap_or_default(),
            format!("Bearer {key}")
        );
        reply(req, 200, json!({"data":[{"id":"other"}]}));
        for first in [true, false] {
            let mut req = f.request(&format!("{path}/responses"));
            assert_eq!(
                header(&req, "Authorization").unwrap_or_default(),
                format!("Bearer {key}")
            );
            let data = body(&mut req);
            assert_eq!(data["reasoning"]["effort"], "medium");
            assert_eq!(data["stream"], true);
            if path.is_empty() {
                assert_eq!(data["model"], "team/selected@example");
                assert_eq!(data["max_output_tokens"], 5678);
                assert_eq!(data["service_tier"], "priority");
                assert_eq!(data["parallel_tool_calls"], false);
            } else {
                assert_eq!(data["model"], "team-selected");
                assert!(data.get("max_output_tokens").is_none());
                assert!(data.get("service_tier").is_none());
            }
            if first {
                events(
                    req,
                    json!({"type":"response.completed","response":bash("echo freehand-check && cat check_token.txt")}),
                );
            } else {
                reply(req, 200, text("ok"));
            }
        }
        assert!(success(child).contains("round trip passed"));
    }
    assert_eq!(f.read("config.json"), settings);
}

#[test]
fn check_selects_a_visible_plan_model_and_stops_without_a_model() {
    let f = Fixture::new();
    f.seed(4102444800);
    for (listed, expected) in [
        (json!([{"id":"other"},{"id":"gpt-6.1-sol"}]), "gpt-6.1-sol"),
        (json!([{"id":"other"}]), "other"),
    ] {
        let child = f
            .cmd(&["--auth", "chatgpt", "check", "--api-base", &f.base])
            .spawn()
            .unwrap();
        reply(f.request("/models"), 200, json!({"data":listed}));
        let mut req = f.request("/responses");
        let data = body(&mut req);
        events(
            req,
            json!({"type":"response.completed","response":text("no probe")}),
        );
        let out = child.wait_with_output().unwrap();
        assert_eq!(data["model"], expected);
        assert!(String::from_utf8_lossy(&out.stderr).contains("tool round trip"));
    }
    for (args, expected) in [
        (["--auth", "chatgpt"], "model list"),
        (["--provider", "openai-chat"], "--model"),
    ] {
        let mut child = f
            .cmd(&args)
            .args(["check", "--api-base", &f.base])
            .spawn()
            .unwrap();
        reply(f.request("/models"), 404, json!({}));
        if child
            .wait_timeout(Duration::from_secs(3))
            .unwrap()
            .is_none()
        {
            let _ = child.kill();
            let _ = child.wait();
            panic!("check did not stop after model discovery failed");
        }
        let out = child.wait_with_output().unwrap();
        assert_eq!(out.status.code(), Some(1));
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(expected),
            "{out:?}"
        );
        assert!(f.server.try_recv().unwrap().is_none());
    }
}

#[test]
fn update_does_not_rebuild_unrelated_cargo_installations() {
    let f = Fixture::new();
    let root = f.home.path().canonicalize().unwrap();
    let bin = root.join("bin");
    let tools = root.join("tools");
    fs::create_dir(&bin).unwrap();
    fs::create_dir(&tools).unwrap();
    fs::write(root.join("Cargo.toml"), "").unwrap();
    let key = format!(
        "coder {} (path+{})",
        env!("CARGO_PKG_VERSION"),
        reqwest::Url::from_file_path(&root).unwrap()
    );
    let cargo = bin.join("cargo");
    fs::write(&cargo, "#!/bin/sh\nexit 88\n").unwrap();
    fs::set_permissions(&cargo, fs::Permissions::from_mode(0o700)).unwrap();
    for (dir, installed_bin) in [(&tools, "coder"), (&bin, "other")] {
        let coder = dir.join("coder");
        fs::copy(env!("CARGO_BIN_EXE_coder"), &coder).unwrap();
        fs::write(
            root.join(".crates2.json"),
            json!({"installs":{(&key):{"bins":[installed_bin]}}}).to_string(),
        )
        .unwrap();
        let out = Command::new(coder)
            .arg("update")
            .env_clear()
            .env("PATH", &bin)
            .env("CODER_HOME", &root)
            .current_dir(&root)
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
        assert!(String::from_utf8_lossy(&out.stdout).contains("source build"));
    }
}

#[test]
fn gc_refuses_to_infer_orphans_from_invalid_session_or_trash_roots() {
    for name in ["sessions", "trash"] {
        let f = Fixture::new();
        let root = f.home.path();
        fs::write(root.join(name), "unavailable").unwrap();
        let trace = root.join("trace/saved");
        fs::create_dir_all(&trace).unwrap();
        fs::write(trace.join("events"), "important").unwrap();
        for args in [&["gc", "--dry-run"][..], &["gc"]] {
            let out = f.cmd(args).output().unwrap();
            assert_eq!(out.status.code(), Some(1), "{out:?}");
            assert!(!String::from_utf8_lossy(&out.stdout).contains("trace/saved"));
            assert_eq!(
                fs::read_to_string(trace.join("events")).unwrap(),
                "important"
            );
        }
    }
}

#[test]
fn doctor_reports_storage_pressure_and_proxy_overrides_offline() {
    let f = Fixture::new();
    let root = f.home.path();
    fs::write(
        root.join("config.json"),
        json!({"api_base":f.base,"auth":"none"}).to_string(),
    )
    .unwrap();
    fs::create_dir(root.join("sessions")).unwrap();
    fs::File::create(root.join("sessions/large"))
        .unwrap()
        .set_len(1_000_000_001)
        .unwrap();
    let out = success(
        f.cmd(&["doctor"])
            .env("https_proxy", "http://user:fake-password@127.0.0.1:8040")
            .spawn()
            .unwrap(),
    );
    assert!(
        out.contains("https_proxy=http://***@127.0.0.1:8040"),
        "{out}"
    );
    assert!(!out.contains("fake-password"));
    assert!(out.contains("coder gc"), "{out}");
    assert!(f.server.try_recv().unwrap().is_none());
}
