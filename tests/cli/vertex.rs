//! Exercise Vertex AI through the Google authentication library on loopback.

// Rust guideline compliant 2026-08-12

use super::*;

const ROOT: &str = "/v1/projects/my-project/locations/global";

pub(super) fn vertex(f: &Fixture, claude: bool) -> Command {
    let home = f.home.path();
    let cloud = home.join("cloud");
    fs::create_dir_all(&cloud).unwrap();
    fs::write(cloud.join("subject"), "test-subject").unwrap();
    let path = cloud.join("application_default_credentials.json");
    let creds = json!({
        "type":"external_account",
        "audience":"//iam.googleapis.com/projects/1/locations/global/workloadIdentityPools/pool/providers/test",
        "subject_token_type":"urn:ietf:params:oauth:token-type:jwt",
        "token_url":format!("{}/token",f.base),
        "credential_source":{"file":cloud.join("subject")}
    });
    fs::write(&path, creds.to_string()).unwrap();
    let (provider, model, suffix) = if claude {
        ("anthropic", "claude-opus-5-5", "")
    } else {
        ("openai-chat", "google/gemini-4-neon", "/endpoints/openapi")
    };
    let config = json!({"provider":provider,"model":model,"api_base":format!("{}{ROOT}{suffix}", f.base),
        "auth":"google","session_titles":"off","request_max_retries":1,"stream_max_retries":0});
    fs::write(home.join("config.json"), config.to_string()).unwrap();
    let mut cmd = f.cmd(&["-p", "test", "--json"]);
    cmd.env("GOOGLE_APPLICATION_CREDENTIALS", path)
        .env("ANTHROPIC_API_KEY", "wrong-key")
        .env("OPENAI_API_KEY", "wrong-key");
    cmd
}

pub(super) fn token(f: &Fixture, value: &str) {
    let mut req = f.request("/token");
    let mut body = String::new();
    req.as_reader().read_to_string(&mut body).unwrap();
    assert!(
        body.contains("test-subject") && body.contains("cloud-platform"),
        "{body}"
    );
    reply(
        req,
        200,
        json!({"access_token":value,"token_type":"Bearer","expires_in":3600,
        "issued_token_type":"urn:ietf:params:oauth:token-type:access_token"}),
    );
}

#[test]
fn gemini_refreshes_once_then_reuses_the_google_token_during_the_tool_loop() {
    let f = Fixture::new();
    let child = vertex(&f, false).arg("--allow-bash").spawn().unwrap();
    let path = format!("{ROOT}/endpoints/openapi/chat/completions");
    token(&f, "expired");
    let mut first = f.request(&path);
    assert_eq!(header(&first, "authorization"), Some("Bearer expired"));
    let original = body(&mut first);
    reply(first, 401, json!({"error":{"message":"expired"}}));
    token(&f, "current");
    let mut second = f.request(&path);
    assert_eq!(header(&second, "authorization"), Some("Bearer current"));
    assert_eq!(original, body(&mut second));
    assert_eq!(original["model"], "google/gemini-4-neon");
    reply(
        second,
        200,
        json!({"choices":[{"finish_reason":"tool_calls","message":{"role":"assistant","tool_calls":[{"id":"one","type":"function","function":{"name":"bash","arguments":"{\"command\":\"printf observed\"}"}}]}}]}),
    );
    let mut last = f.request(&path);
    assert_eq!(header(&last, "authorization"), Some("Bearer current"));
    assert!(body(&mut last)["messages"].to_string().contains("observed"));
    reply(
        last,
        200,
        json!({"choices":[{"finish_reason":"stop","message":{"role":"assistant","content":"vertex ok"}}]}),
    );
    assert!(success(child).contains("vertex ok"));
    assert!(!f.home.path().join("auth.json").exists());
}

#[test]
fn claude_streams_on_vertex_with_a_custom_gcloud_directory() {
    let f = Fixture::new();
    let child = vertex(&f, true)
        .env_remove("GOOGLE_APPLICATION_CREDENTIALS")
        .env("CLOUDSDK_CONFIG", f.home.path().join("cloud"))
        .spawn()
        .unwrap();
    token(&f, "google-token");
    let mut req = f.request(&format!(
        "{ROOT}/publishers/anthropic/models/claude-opus-5-5:streamRawPredict"
    ));
    assert_eq!(header(&req, "authorization"), Some("Bearer google-token"));
    assert_eq!(header(&req, "x-api-key"), None);
    let payload = body(&mut req);
    assert_eq!(payload["anthropic_version"], "vertex-2023-10-16");
    assert!(payload.get("model").is_none());
    assert_eq!(payload["stream"], true);
    let packets = [
        json!({"type":"message_start","message":{"type":"message","role":"assistant","content":[],"usage":{"input_tokens":6}}}),
        json!({"type":"content_block_start","index":0,"content_block":{"type":"text","text":""}}),
        json!({"type":"content_block_delta","index":0,"delta":{"type":"text_delta","text":"Claude"}}),
        json!({"type":"content_block_delta","index":0,"delta":{"type":"text_delta","text":" on Vertex"}}),
        json!({"type":"content_block_stop","index":0}),
        json!({"type":"message_delta","delta":{"stop_reason":"end_turn"},"usage":{"output_tokens":3}}),
        json!({"type":"message_stop"}),
    ];
    req.respond(
        Response::from_string(
            packets
                .iter()
                .map(|v| format!("data: {v}\n\n"))
                .collect::<String>(),
        )
        .with_header(Header::from_bytes("Content-Type", "text/event-stream").unwrap()),
    )
    .unwrap();
    let out = success(child);
    let deltas: Vec<Value> = out
        .lines()
        .map(|l| serde_json::from_str::<Value>(l).unwrap())
        .filter(|v| v["type"] == "text")
        .map(|v| v["delta"].clone())
        .collect();
    assert_eq!(deltas, vec!["Claude", " on Vertex"]);
}

#[test]
fn status_and_model_guidance_respect_named_credentials_without_contacting_google() {
    let f = Fixture::new();
    let cloud = f.home.path().join("gcloud");
    let cmd = |args: &[&str]| {
        let mut c = f.cmd(args);
        c.env("CLOUDSDK_CONFIG", &cloud)
            .env("CLOUDSDK_CORE_PROJECT", "my-project");
        c
    };
    let login = cmd(&["login", "vertex-claude"]).output().unwrap();
    assert!(login.status.success());
    assert!(
        String::from_utf8_lossy(&login.stdout)
            .contains("Vertex AI Claude in the project my-project.")
    );
    assert!(
        String::from_utf8_lossy(&login.stderr).contains("gcloud auth application-default login")
    );
    assert_eq!(
        f.read("config.json")["api_base"],
        format!("https://aiplatform.googleapis.com{ROOT}")
    );
    let missing = cmd(&["models"]).output().unwrap();
    assert!(!missing.status.success());
    assert!(
        String::from_utf8_lossy(&missing.stderr).contains("gcloud auth application-default login")
    );
    fs::create_dir(&cloud).unwrap();
    fs::write(cloud.join("application_default_credentials.json"), "{}").unwrap();
    let models = cmd(&["models"]).output().unwrap();
    assert!(!models.status.success());
    assert!(String::from_utf8_lossy(&models.stderr).contains("Enter a model ID"));
    let status = success(cmd(&["status"]).spawn().unwrap());
    assert!(status.contains("Application Default Credentials configured"));
    let missing = cmd(&["-p", "question"])
        .env("GOOGLE_APPLICATION_CREDENTIALS", "~/missing.json")
        .output()
        .unwrap();
    assert!(!missing.status.success());
    let error = String::from_utf8_lossy(&missing.stderr);
    assert!(
        error.contains("GOOGLE_APPLICATION_CREDENTIALS")
            && error.contains("missing.json")
            && error.contains("does not exist"),
        "{error}"
    );
    assert!(!f.home.path().join("auth.json").exists());
}

#[test]
fn invalid_vertex_project_and_routes_preserve_the_existing_profile() {
    let f = Fixture::new();
    fs::write(f.home.path().join("config.json"), r#"{"model":"original"}"#).unwrap();
    for project in ["", "evil.com/x", "My_Project", "1project"] {
        let out = f
            .cmd(&["login", "vertex", "--project", project])
            .output()
            .unwrap();
        assert!(!out.status.success());
        assert!(String::from_utf8_lossy(&out.stderr).contains("Google Cloud project ID"));
        assert_eq!(f.read("config.json"), json!({"model":"original"}));
    }
    for provider in ["openai-responses", "anthropic"] {
        let output = f
            .cmd(&[
                "-p",
                "test",
                "--provider",
                provider,
                "--auth",
                "google",
                "--api-base",
                &f.base,
            ])
            .output()
            .unwrap();
        assert!(!output.status.success());
        assert!(String::from_utf8_lossy(&output.stderr).contains("Vertex AI"));
    }
}

#[test]
fn second_rejection_names_gcloud_and_does_not_retry_or_leak_credentials() {
    let f = Fixture::new();
    let child = vertex(&f, false).spawn().unwrap();
    for name in ["private-first", "private-second"] {
        token(&f, name);
        let req = f.request(&format!("{ROOT}/endpoints/openapi/chat/completions"));
        reply(
            req,
            401,
            json!({"error":{"message":format!("rejected {name}")}}),
        );
    }
    let out = child.wait_with_output().unwrap();
    assert!(!out.status.success());
    let log = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        log.contains("gcloud auth application-default login"),
        "{log}"
    );
    assert!(
        !log.contains("private-") && !log.contains("wrong-key"),
        "{log}"
    );
}

#[test]
fn a_stalled_token_exchange_obeys_the_task_deadline() {
    use wait_timeout::ChildExt;
    let f = Fixture::new();
    let mut child = vertex(&f, false)
        .args(["--timeout-s", "1"])
        .spawn()
        .unwrap();
    let _pending = f.request("/token");
    assert!(
        !child
            .wait_timeout(Duration::from_secs(4))
            .unwrap()
            .expect("blocked in the token exchange")
            .success()
    );
    let output = child.wait_with_output().unwrap();
    let log = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(log.contains("time limit"), "{log}");
}

#[test]
fn a_temporary_token_stall_retries_within_the_same_turn() {
    let f = Fixture::new();
    let mut child = vertex(&f, false);
    let mut settings = f.read("config.json");
    settings["stream_idle_timeout_ms"] = json!(350);
    fs::write(f.home.path().join("config.json"), settings.to_string()).unwrap();
    let running = child.spawn().unwrap();
    let _pending = f.request("/token");
    token(&f, "second");
    let req = f.request(&format!("{ROOT}/endpoints/openapi/chat/completions"));
    assert_eq!(header(&req, "authorization"), Some("Bearer second"));
    reply(
        req,
        200,
        json!({"choices":[{"finish_reason":"stop","message":{"role":"assistant","content":"recovered"}}]}),
    );
    let out = success(running);
    assert!(
        out.contains("recovered") && out.contains("\"type\":\"retry\""),
        "{out}"
    );
}
