//! Exercise the binary against local OAuth and inference servers with isolated credentials.

// Rust guideline compliant 2026-08-12

#[path = "cli/acp.rs"]
mod acp;
#[path = "cli/antigravity.rs"]
mod antigravity;
#[path = "cli/catalog.rs"]
mod catalog;
#[path = "cli/coderscope.rs"]
mod coderscope;
#[path = "cli/codex.rs"]
mod codex;
#[path = "cli/compaction.rs"]
mod compaction;
#[path = "cli/context_policy.rs"]
mod context_policy;
#[path = "cli/copilot.rs"]
mod copilot;
#[path = "cli/delivery.rs"]
mod delivery;
#[path = "cli/design.rs"]
mod design;
#[path = "cli/docs.rs"]
mod docs;
#[path = "cli/gateway.rs"]
mod gateway;
#[path = "cli/git_parity.rs"]
mod git_parity;
#[path = "cli/goal.rs"]
mod goal;
#[path = "cli/history.rs"]
mod history;
#[path = "cli/hook_parity.rs"]
mod hook_parity;
#[path = "cli/image_parity.rs"]
mod image_parity;
#[path = "cli/inventory.rs"]
mod inventory;
#[path = "cli/invocation.rs"]
mod invocation;
#[path = "cli/limits.rs"]
mod limits;
#[path = "cli/listing.rs"]
mod listing;
#[path = "cli/maintenance.rs"]
mod maintenance;
#[path = "cli/mcp.rs"]
mod mcp;
#[path = "cli/oauth.rs"]
mod oauth;
#[path = "cli/options.rs"]
mod options;
#[path = "cli/pairs.rs"]
mod pairs;
#[path = "cli/playback.rs"]
mod playback;
#[path = "cli/product.rs"]
mod product;
#[path = "cli/progress.rs"]
mod progress;
#[path = "../src/receipts.rs"]
mod receipts;
#[path = "cli/runtime.rs"]
mod runtime;
#[path = "cli/setup.rs"]
mod setup;
#[path = "cli/sigil.rs"]
mod sigil;
#[path = "cli/sigil_authority.rs"]
mod sigil_authority;
#[path = "cli/sigil_editor.rs"]
mod sigil_editor;
#[path = "cli/sigil_editor_guard.rs"]
mod sigil_editor_guard;
#[path = "cli/sigil_guard.rs"]
mod sigil_guard;
#[path = "cli/sigil_history.rs"]
mod sigil_history;
#[path = "cli/sigil_manual.rs"]
mod sigil_manual;
#[path = "cli/sigil_mcp.rs"]
mod sigil_mcp;
#[path = "cli/sigil_provider.rs"]
mod sigil_provider;
#[path = "cli/sigil_spending.rs"]
mod sigil_spending;
#[path = "cli/sigil_task.rs"]
mod sigil_task;
#[path = "cli/sigil_task_guard.rs"]
mod sigil_task_guard;
#[path = "cli/sigil_task_lease.rs"]
mod sigil_task_lease;
#[path = "cli/sigil_terminal.rs"]
mod sigil_terminal;
#[path = "cli/sigil_tty.rs"]
mod sigil_tty;
#[path = "cli/sigil_tty_cancel.rs"]
mod sigil_tty_cancel;
#[path = "cli/sigil_tty_guard.rs"]
mod sigil_tty_guard;
#[path = "cli/sigil_wire.rs"]
mod sigil_wire;
#[path = "cli/sigil_workspace.rs"]
mod sigil_workspace;
#[path = "cli/skill_parity.rs"]
mod skill_parity;
#[path = "cli/snapshots.rs"]
mod snapshots;
#[path = "cli/spending.rs"]
mod spending;
#[path = "cli/stats_parity.rs"]
mod stats_parity;
#[path = "cli/steering.rs"]
mod steering;
#[path = "cli/summaries.rs"]
mod summaries;
#[path = "cli/task_start.rs"]
mod task_start;
#[path = "cli/task_trace.rs"]
mod task_trace;
#[path = "cli/terminal.rs"]
mod terminal;
#[path = "cli/terminal_product.rs"]
mod terminal_product;
#[path = "cli/trace_listing.rs"]
mod trace_listing;
#[cfg(feature = "vertex")]
#[path = "cli/vertex.rs"]
mod vertex;

use base64::{Engine, engine::general_purpose::URL_SAFE_NO_PAD as B64};
use reqwest::Url;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    collections::HashMap,
    fs,
    io::{BufRead, BufReader, Write},
    os::unix::fs::PermissionsExt,
    process::{Child, Command, Stdio},
    time::Duration,
};
use tiny_http::{Header, Request, Response, Server};

struct Fixture {
    home: tempfile::TempDir,
    server: Server,
    base: String,
}

fn reply(req: Request, status: u16, body: Value) {
    req.respond(
        Response::from_string(body.to_string())
            .with_status_code(status)
            .with_header(Header::from_bytes("Content-Type", "application/json").unwrap()),
    )
    .unwrap();
}

fn events(req: Request, body: Value) {
    req.respond(
        Response::from_string(format!("data: {body}\n\n"))
            .with_header(Header::from_bytes("Content-Type", "text/event-stream").unwrap()),
    )
    .unwrap();
}

fn success(child: Child) -> String {
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap()
}

fn text(s: &str) -> Value {
    json!({"status":"completed","output":[{"type":"message","role":"assistant","content":[{"type":"output_text","text":s}]}]})
}

fn header<'a>(req: &'a Request, name: &'static str) -> Option<&'a str> {
    req.headers()
        .iter()
        .find(|h| h.field.equiv(name))
        .map(|h| h.value.as_str())
}

type Params = HashMap<String, String>;

fn parse(url: &str) -> Params {
    Url::parse(url)
        .unwrap()
        .query_pairs()
        .into_owned()
        .collect()
}

fn form(req: &mut Request) -> Params {
    let mut body = String::new();
    req.as_reader().read_to_string(&mut body).unwrap();
    parse(&format!("http://localhost/?{body}"))
}

impl Fixture {
    fn new() -> Self {
        let server = Server::http("127.0.0.1:0").unwrap();
        Self {
            home: tempfile::tempdir().unwrap(),
            base: format!("http://{}", server.server_addr()),
            server,
        }
    }
    fn cmd(&self, args: &[&str]) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_coder"));
        command
            .env_clear()
            .env("PATH", "/usr/bin:/bin")
            .env("HOME", self.home.path())
            .env("CODER_HOME", self.home.path())
            .env("CODER_AUTH_BASE", &self.base)
            .current_dir(self.home.path())
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .args(args);
        command
    }
    fn read(&self, name: &str) -> Value {
        serde_json::from_slice(&fs::read(self.home.path().join(name)).unwrap()).unwrap()
    }
    fn save(&self, args: &[&str], secret: &str) {
        let mut child = self.cmd(args).stdin(Stdio::piped()).spawn().unwrap();
        writeln!(child.stdin.take().unwrap(), "{secret}").unwrap();
        assert!(!success(child).contains(secret));
    }
    #[track_caller]
    fn request(&self, path: &str) -> Request {
        let req = self
            .server
            .recv_timeout(Duration::from_secs(5))
            .unwrap()
            .expect("missing request");
        assert_eq!(req.url(), path);
        req
    }
    fn task(&self, extra: &[&str]) -> Child {
        self.cmd(&["-p", "test", "--api-base", &self.base])
            .args(extra)
            .spawn()
            .unwrap()
    }
    fn browser(&self, extra: &[&str]) -> (Child, Params) {
        let mut child = self
            .cmd(&["login", "--port", "0", "--no-browser"])
            .args(extra)
            .spawn()
            .unwrap();
        let mut lines = BufReader::new(child.stdout.take().unwrap()).lines();
        let url = lines
            .find_map(|l| l.ok().filter(|s| s.starts_with("http")))
            .unwrap();
        assert!(url.starts_with(&format!("{}/api/accounts/authorize?", self.base)));
        let p = parse(&url);
        let callback = &p["redirect_uri"];
        assert!(callback.starts_with("http://127.0.0.1:") && callback.ends_with("/auth/callback"));
        let client = reqwest::blocking::Client::builder()
            .no_proxy()
            .build()
            .unwrap();
        assert_eq!(
            client
                .get(format!("{callback}?state=bad&code=fake"))
                .send()
                .unwrap()
                .status(),
            400
        );
        let issued = if p["client_id"] == "dynamic_agent_client" {
            "&client_id=issued"
        } else {
            ""
        };
        assert_eq!(
            client
                .get(format!("{callback}?state={}&code=real{issued}", p["state"]))
                .send()
                .unwrap()
                .status(),
            200
        );
        // Drain subsequent output so closing the test's pipe cannot interrupt the login.
        std::thread::spawn(move || for _ in lines {});
        (child, p)
    }
    fn grant(&self, p: &Params, sub: &str, nonce: &str, scope: &str) {
        let req = self.request("/api/accounts/oauth/token");
        self.exchange_grant(req, p, sub, nonce, scope);
    }
    fn exchange_grant(&self, mut req: Request, p: &Params, sub: &str, nonce: &str, scope: &str) {
        assert_eq!(req.url(), "/api/accounts/oauth/token");
        let fields = form(&mut req);
        assert_eq!(fields["code"], "real");
        assert_eq!(fields["grant_type"], "authorization_code");
        assert_eq!(fields["client_id"], "issued");
        assert_eq!(fields["redirect_uri"], p["redirect_uri"]);
        assert_eq!(fields["resource"], "https://api.openai.com/v1");
        assert_eq!(p["code_challenge_method"], "S256");
        assert_eq!(
            B64.encode(Sha256::digest(fields["code_verifier"].as_bytes())),
            p["code_challenge"]
        );
        let claims = json!({"iss":self.base,"sub":sub,"aud":["issued"],"exp":4102444800_u64,"nonce":nonce,"email":"test@example.com"});
        let jwt = format!("test.{}.test", B64.encode(claims.to_string()));
        reply(
            req,
            200,
            json!({"id_token":jwt,"access_token":"access","refresh_token":"refresh","expires_in":3600,"scope":scope}),
        );
    }
    fn seed(&self, expires: u64) {
        let data = json!({"active":"u","accounts":{"u":{"subject":"u","client_id":"issued","refresh_token":"refresh","access_token":"old",
            "scopes":["chatgpt.tokens.use.direct"],"plan_usage":true,"expires_at":expires}}});
        fs::write(self.home.path().join("auth.json"), data.to_string()).unwrap();
    }
}

#[test]
fn browser_registration_revocation_and_reauthentication() {
    let f = Fixture::new();
    let (child, p) = f.browser(&[]);
    assert_eq!(p["agent_name_hint"], "Coder");
    assert_eq!(
        p["scope"],
        "openid profile email offline_access resource.invoke chatgpt.tokens.use.direct"
    );
    f.grant(&p, "user", &p["nonce"], &p["scope"]);
    success(child);
    let saved = f.read("auth.json");
    assert_eq!(saved["active"], "user");
    assert_eq!(saved["accounts"]["user"]["plan_usage"], true);
    assert_eq!(
        saved["accounts"]["user"]["ext_agent_host_id"],
        p["ext_agent_host_id"]
    );
    for (path, mode) in [("", 0o700), ("auth.json", 0o600), ("host_id", 0o600)] {
        assert_eq!(
            fs::metadata(f.home.path().join(path))
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            mode
        );
    }
    let child = f.cmd(&["logout"]).spawn().unwrap();
    reply(
        f.request("/.well-known/openid-configuration"),
        200,
        json!({"revocation_endpoint": format!("{}/revoke",f.base)}),
    );
    let mut req = f.request("/revoke");
    assert_eq!(form(&mut req)["token"], "refresh");
    req.respond(Response::empty(200)).unwrap();
    success(child);
    let saved = f.read("auth.json");
    let account = &saved["accounts"]["user"];
    assert!(account.get("refresh_token").is_none() && account.get("access_token").is_none());
    assert_eq!(account["client_id"], "issued");
    let (child, p2) = f.browser(&[]);
    assert_eq!(p2["client_id"], "issued");
    assert_eq!(p2["ext_agent_host_id"], p["ext_agent_host_id"]);
    assert_eq!(p2["login_hint"], "test@example.com");
    assert!(!p2.contains_key("agent_name_hint"));
    f.grant(&p2, "user", &p2["nonce"], &p2["scope"]);
    success(child);
}

#[test]
fn rejects_nonce_and_subject_changes_and_preserves_other_accounts() {
    let f = Fixture::new();
    let (child, p) = f.browser(&[]);
    f.grant(&p, "u", "wrong", &p["scope"]);
    assert!(!child.wait_with_output().unwrap().status.success());
    assert!(!f.home.path().join("auth.json").exists());
    f.seed(0);
    let (child, p) = f.browser(&[]);
    f.grant(&p, "second", &p["nonce"], &p["scope"]);
    assert!(!child.wait_with_output().unwrap().status.success());
    assert_eq!(f.read("auth.json")["active"], "u");
    let (child, p) = f.browser(&["--new-account"]);
    assert_eq!(p["client_id"], "dynamic_agent_client");
    f.grant(&p, "second", &p["nonce"], "openid email");
    assert!(!child.wait_with_output().unwrap().status.success());
    let data = f.read("auth.json");
    assert_eq!(data["active"], "second");
    assert_eq!(data["accounts"]["second"]["plan_usage"], false);
    assert_eq!(data["accounts"]["u"]["refresh_token"], "refresh");
}
#[test]
fn concurrent_expired_sessions_rotate_only_once() {
    let f = Fixture::new();
    f.seed(1);
    let children = [
        f.task(&["--auth", "chatgpt"]),
        f.task(&["--auth", "chatgpt"]),
    ];
    let mut req = f.request("/api/accounts/oauth/token");
    let params = form(&mut req);
    assert_eq!(params["grant_type"], "refresh_token");
    assert_eq!(params["refresh_token"], "refresh");
    assert!(!params.contains_key("scope"));
    reply(
        req,
        200,
        json!({"refresh_token":"rotated","access_token":"new","expires_in":3600}),
    );
    for _ in 0..2 {
        let req = f.request("/responses");
        assert_eq!(header(&req, "Authorization"), Some("Bearer new"));
        reply(req, 200, text("ok"));
    }
    for child in children {
        assert_eq!(success(child), "ok\n");
    }
    assert_eq!(
        f.read("auth.json")["accounts"]["u"]["refresh_token"],
        "rotated"
    );
}

#[test]
fn retries_a_401_then_forgets_only_invalid_grants() {
    let f = Fixture::new();
    f.seed(4102444800);
    let child = f.task(&["--auth", "chatgpt"]);
    let req = f.request("/responses");
    assert_eq!(header(&req, "Authorization"), Some("Bearer old"));
    reply(req, 401, json!({}));
    reply(
        f.request("/api/accounts/oauth/token"),
        200,
        json!({"refresh_token":"rotated","access_token":"new","expires_in":3600}),
    );
    let req = f.request("/responses");
    assert_eq!(header(&req, "Authorization"), Some("Bearer new"));
    reply(req, 200, text("ok"));
    success(child);
    f.seed(0);
    for (status, code, keep) in [
        (503, "temporary", true),
        (400, "refresh_token_reused", false),
    ] {
        let child = f.task(&["--auth", "chatgpt"]);
        reply(
            f.request("/api/accounts/oauth/token"),
            status,
            json!({"error":{"code":code,"message":"hidden-value"}}),
        );
        let out = child.wait_with_output().unwrap();
        assert!(!out.status.success());
        assert!(!String::from_utf8_lossy(&out.stderr).contains("hidden-value"));
        let data = f.read("auth.json");
        assert_eq!(data["accounts"]["u"].get("refresh_token").is_some(), keep);
        assert_eq!(data["accounts"]["u"]["client_id"], "issued");
    }
}

#[test]
fn service_credentials_stay_at_home_unless_named_and_environment_wins() {
    let f = Fixture::new();
    f.seed(4102444800);
    f.save(&["login", "openai"], "secret-api-key");
    let status = success(f.cmd(&["status"]).spawn().unwrap());
    assert!(status.contains("API key OPENAI_API_KEY: saved"));
    assert!(!status.contains("secret-api-key"));
    for (args, expected) in [
        (&[][..], None),
        (
            &["--api-key-env", "OPENAI_API_KEY"][..],
            Some("Bearer secret-api-key"),
        ),
    ] {
        let child = f.task(args);
        let req = f.request("/responses");
        assert_eq!(header(&req, "Authorization"), expected);
        reply(req, 200, text("ok"));
        success(child);
    }
    let child = f
        .cmd(&[
            "-p",
            "test",
            "--api-base",
            &f.base,
            "--api-key-env",
            "OPENAI_API_KEY",
        ])
        .env("OPENAI_API_KEY", "from-env")
        .spawn()
        .unwrap();
    let req = f.request("/responses");
    assert_eq!(header(&req, "Authorization"), Some("Bearer from-env"));
    reply(req, 200, text("ok"));
    success(child);
    success(f.cmd(&["logout", "openai"]).spawn().unwrap());
    let data = f.read("auth.json");
    assert!(data["api_keys"]["OPENAI_API_KEY"].is_null());
    assert_eq!(data["accounts"]["u"]["refresh_token"], "refresh");
}

#[test]
fn provider_profiles_keep_existing_settings_and_route_anthropic_keys() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        r#"{"model":"old","theme":"dark"}"#,
    )
    .unwrap();
    f.save(&["login", "anthropic"], "anthropic-secret");
    f.save(&["login", "openai"], "openai-secret");
    let settings = f.read("config.json");
    assert_eq!(settings["provider"], "anthropic");
    assert_eq!(settings["connections"]["current"]["config"]["model"], "old");
    assert_eq!(settings["theme"], "dark");
    let child = f.task(&["--api-key-env", "ANTHROPIC_API_KEY"]);
    let req = f.request("/v1/messages");
    assert_eq!(header(&req, "x-api-key"), Some("anthropic-secret"));
    assert!(header(&req, "Authorization").is_none());
    reply(
        req,
        200,
        json!({"stop_reason":"end_turn","content":[{"type":"text","text":"here"}]}),
    );
    assert_eq!(success(child), "here\n");
    f.save(&["login", "openai", "--default"], "new-secret");
    assert_eq!(f.read("config.json")["model"], "old");
    f.save(&["login", "--key-env", "MY_KEY"], "saved-custom");
    let child = f.task(&[
        "--api-key-env",
        "MY_KEY",
        "--model",
        "override",
        "--effort",
        "low",
    ]);
    let mut req = f.request("/responses");
    assert_eq!(header(&req, "Authorization"), Some("Bearer saved-custom"));
    let body: Value = serde_json::from_reader(req.as_reader()).unwrap();
    assert_eq!(body["model"], "override");
    assert_eq!(body["reasoning"]["effort"], "low");
    reply(req, 200, text("done"));
    success(child);
}

#[test]
fn astra_high_round_trip_runs_bash_and_replays_only_sendable_history() {
    let f = Fixture::new();
    let child = f.task(&["--allow-bash"]);
    let mut req = f.request("/responses");
    let body: Value = serde_json::from_reader(req.as_reader()).unwrap();
    assert_eq!(body["model"], "gpt-6.3-astra");
    assert_eq!(body["reasoning"]["effort"], "high");
    assert_eq!(body["store"], false);
    assert_eq!(body["tools"][0]["name"], "bash");
    events(
        req,
        json!({"type":"response.completed","response":{"status":"completed","output":[
            {"type":"reasoning","id":"rm","encrypted_content":"opaque","summary":[]},
            {"type":"reasoning","id":"skip"},
            {"type":"function_call","id":"local","call_id":"a","name":"bash","arguments":json!({"command":"printf result; exit 3"}).to_string()},
            {"type":"function_call","call_id":"b","name":"bash","arguments":"{}"}
        ]}}),
    );
    let mut req = f.request("/responses");
    let next: Value = serde_json::from_reader(req.as_reader()).unwrap();
    assert_eq!(body["prompt_cache_key"], next["prompt_cache_key"]);
    let input = &next["input"];
    assert_eq!(input[1]["encrypted_content"], "opaque");
    assert!(input[2].get("id").is_none());
    assert_eq!(input[4]["call_id"], "a");
    assert!(
        input[4]["output"]
            .as_str()
            .unwrap()
            .contains("result\n[exit 3,")
    );
    assert_eq!(input[5]["call_id"], "b");
    assert!(
        input[5]["output"]
            .as_str()
            .unwrap()
            .contains("Nothing was run")
    );
    events(
        req,
        json!({"type":"response.completed","response":text("done")}),
    );
    assert_eq!(success(child), "done\n");
}

#[test]
fn incomplete_stream_and_disabled_shell_never_execute_commands() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        r#"{"stream_max_retries":0}"#,
    )
    .unwrap();
    let call = json!({"type":"function_call","call_id":"a","name":"bash","arguments":json!({"command":"touch marker"}).to_string()});
    let child = f.task(&["--allow-bash"]);
    events(
        f.request("/responses"),
        json!({"type":"response.output_item.done","item":call}),
    );
    assert!(!child.wait_with_output().unwrap().status.success());
    let child = f.task(&["--max-turns", "1"]);
    reply(
        f.request("/responses"),
        200,
        json!({"status":"completed","output":[call]}),
    );
    let out = child.wait_with_output().unwrap();
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("--max-turns"));
    assert!(!f.home.path().join("marker").exists());
}

#[test]
fn model_lists_hide_unlisted_entries_and_accept_standard_ids() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        json!({"api_base":f.base}).to_string(),
    )
    .unwrap();
    for (body, expected) in [
        (
            json!({"models":[{"slug":"one","display_name":"First"},{"slug":"hidden","visibility":"hide"}]}),
            "one  (First)\n",
        ),
        (json!({"data":[{"id":"two"}]}), "two\n"),
    ] {
        let child = f.cmd(&["models"]).spawn().unwrap();
        reply(f.request("/models"), 200, body);
        assert_eq!(success(child), expected);
    }
}
#[test]
fn missing_credentials_and_malformed_settings_stop_before_a_request() {
    let f = Fixture::new();
    let out = f.cmd(&["--print", "test"]).output().unwrap();
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("coder login openai"));
    let path = f.home.path().join("config.json");
    fs::write(&path, "{broken").unwrap();
    let out = f
        .cmd(&["login", "anthropic", "--default"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(fs::read_to_string(path).unwrap(), "{broken");
    assert!(!f.home.path().join("auth.json").exists());
}

#[test]
fn copilot_requires_consent_before_starting_an_adapter_and_only_caches_metadata() {
    let f = Fixture::new();
    let path = f.home.path().join("adapter");
    fs::write(
        &path,
        r#"#!/bin/sh
read -r request
echo "$request" > adapter-request
echo '{"login":{"url":"https://github.com/login/device","code":"ABC"}}'
echo '{"result":{"authenticated":true,"login":"test-user","private":"discard"}}'
"#,
    )
    .unwrap();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).unwrap();
    let mut cmd = f.cmd(&["login", "copilot", "--no-browser"]);
    cmd.env("CODER_COPILOT_PYTHON", &path);
    assert!(!cmd.output().unwrap().status.success());
    assert!(!f.home.path().join("adapter-request").exists());
    let out = success(
        cmd.args(["--allow-plaintext", "--default"])
            .spawn()
            .unwrap(),
    );
    assert!(out.contains("ABC"));
    assert_eq!(
        f.read("adapter-request"),
        json!({"operation":"login","allow_plaintext":true})
    );
    assert_eq!(
        f.read("copilot-status.json"),
        json!({"authenticated":true,"login":"test-user"})
    );
    assert_eq!(f.read("config.json")["provider"], "copilot");
    assert!(!f.home.path().join("auth.json").exists());
}

#[test]
fn regional_presets_validate_the_host_before_saving() {
    let f = Fixture::new();
    let out = f
        .cmd(&["login", "azure", "--resource", "malicious.example/"])
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(!f.home.path().join("auth.json").exists());
    f.save(
        &[
            "login",
            "azure",
            "--resource",
            "example",
            "--deployment",
            "prod",
        ],
        "azure-secret",
    );
    let cfg = f.read("config.json");
    assert_eq!(
        cfg["api_base"],
        "https://example.openai.azure.com/openai/v1"
    );
    assert_eq!(cfg["model"], "prod");
    assert_eq!(cfg["api_key_env"], "AZURE_OPENAI_API_KEY");
    assert!(!cfg.to_string().contains("azure-secret"));
    f.save(
        &[
            "login",
            "bedrock-openai",
            "--region",
            "us-west-2",
            "--default",
        ],
        "bedrock-secret",
    );
    assert_eq!(
        f.read("config.json")["api_base"],
        "https://bedrock-runtime.us-west-2.amazonaws.com/openai/v1"
    );
}

#[test]
fn vertex_sign_in_uses_project_and_no_api_key() {
    let f = Fixture::new();
    let out = f
        .cmd(&["login", "vertex"])
        .env("GOOGLE_CLOUD_PROJECT", "sample-project")
        .output()
        .unwrap();
    assert!(!f.home.path().join("auth.json").exists());
    if cfg!(feature = "vertex") {
        assert!(out.status.success());
        let config = f.read("config.json");
        assert_eq!(config["auth"], "google");
        assert_eq!(
            config["api_base"],
            "https://aiplatform.googleapis.com/v1/projects/sample-project/locations/global/endpoints/openapi"
        );
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("gcloud auth application-default login")
        );
    } else {
        assert!(!out.status.success());
        assert!(!f.home.path().join("config.json").exists());
    }
}

#[test]
fn chat_gateway_names_its_key_and_gets_a_tool_result_in_chat_format() {
    let f = Fixture::new();
    f.save(&["login", "--key-env", "GATEWAY_KEY"], "chat-secret");
    let child = f.task(&[
        "--provider",
        "openai-chat",
        "--api-key-env",
        "GATEWAY_KEY",
        "--model",
        "test",
        "--allow-bash",
    ]);
    let req = f.request("/chat/completions");
    assert_eq!(header(&req, "Authorization"), Some("Bearer chat-secret"));
    reply(
        req,
        200,
        json!({"usage":{"prompt_tokens":150,"prompt_cache_hit_tokens":50,"completion_tokens":20,"cost":0.123},"choices":[{"finish_reason":"tool_calls","message":{"role":"assistant","tool_calls":[
            {"id":"a","type":"function","function":{"name":"bash","arguments":json!({"command":"sleep 10","timeout_s":1}).to_string()}}
        ]}}]}),
    );
    let mut req = f.request("/chat/completions");
    let body: Value = serde_json::from_reader(req.as_reader()).unwrap();
    let messages = body["messages"].as_array().unwrap();
    let [.., tool, meter] = messages.as_slice() else {
        panic!("missing result and usage")
    };
    assert_eq!(tool["tool_call_id"], "a");
    assert_eq!(tool["content"], "[killed after 1s timeout]");
    assert_eq!(meter["role"], "user");
    assert!(
        meter["content"]
            .as_str()
            .unwrap()
            .contains("total in 150 (cached 50) out 20 | $0.12")
    );
    reply(
        req,
        200,
        json!({"choices":[{"finish_reason":"stop","message":{"role":"assistant","content":"finished"}}]}),
    );
    assert_eq!(success(child), "finished\n");
}
// Use the real CLI and a real shell to modify the same file named in the prompt.
fn bash(command: &str) -> Value {
    json!({"status":"completed","output":[{"type":"function_call","name":"bash","call_id":"edit",
        "arguments":json!({"command":command}).to_string()}]})
}

fn body(req: &mut Request) -> Value {
    serde_json::from_reader(req.as_reader()).unwrap()
}

#[test]
fn editable_context_preserves_the_tool_result_and_accounts_for_both_astra_price_tiers() {
    let f = Fixture::new();
    let child = f.task(&["--allow-bash"]);
    let mut req = f.request("/responses");
    let initial = body(&mut req);
    let session = runtime::session(&f).canonicalize().unwrap();
    let meta: Value =
        serde_json::from_slice(&fs::read(session.join(".state/meta.json")).unwrap()).unwrap();
    assert_eq!(initial["prompt_cache_key"], meta["session_id"]);
    let path = session.join("transcript.json");
    let expected = include_str!("../src/prompt.md")
        .replace("{transcript_path}", path.to_str().unwrap())
        .replace("{image_part}", "an input_image part");
    assert_eq!(initial["instructions"], expected);
    assert_eq!(
        fs::read_to_string(session.join("prompt.md")).unwrap(),
        include_str!("../src/prompt.md")
    );
    let read = |name: &str| {
        serde_json::from_slice::<Value>(&fs::read(session.join(name)).unwrap()).unwrap()
    };
    assert_eq!(read("transcript.json")["items"], initial["input"]);
    let image = "data:image/png;base64,iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAQAAAC1HAwCAAAAC0lEQVR42mNk+A8AAQUBAScY42YAAAAASUVORK5CYII=";
    let replacement = json!({"type":"message","role":"user","content":[
        {"type":"input_text","text":"Shorter summary"},{"type":"input_image","image_url":image}]});
    let command = format!(
        r#"printf '%s' '[{replacement}]' > "$CODER_SESSION/transcript.json"
printf other > "$CODER_SESSION/prompt.md"
printf 'edited successfully'"#
    );
    let usage = |n: u64| {
        json!({"input_tokens":n,"output_tokens":1000,"input_tokens_details":{
        "cached_tokens":100000,"cache_write_tokens":12000,"cache_write_tokens_details":{"ttl_30m_tokens":8000,"ttl_12h_tokens":4000}}})
    };
    let mut first = bash(&command);
    first["usage"] = usage(272000);
    reply(req, 200, first);
    let mut req = f.request("/responses");
    let next = body(&mut req);
    assert_eq!(next["instructions"], expected);
    let input = &next["input"];
    assert_eq!(input[0], replacement);
    assert_eq!(input[1]["call_id"], "edit");
    assert_eq!(input[2]["call_id"], "edit");
    assert!(
        input[2]["output"]
            .as_str()
            .unwrap()
            .starts_with("edited successfully")
    );
    assert_eq!(input[4]["role"], "developer");
    assert!(input[4]["content"][0]["text"].as_str().unwrap().contains("turn 1 | context 272,000 / 1,050,000 tokens | total in 272,000 (cached 100,000) out 1,000 | $1.52"));
    assert_eq!(read("transcript.json")["items"], *input);
    let mut final_reply = text("viewed");
    final_reply["usage"] = usage(272001);
    reply(req, 200, final_reply);
    assert_eq!(success(child), "viewed\n");
    let meta = read(".state/meta.json");
    assert_eq!(meta["status"], "done");
    assert_eq!(meta["transcript_edits"], 1);
    assert_eq!(meta["transcript_edit_pending"], false);
    assert_eq!(meta["input_tokens"], 544001);
    assert_eq!(meta["cached_tokens"], 200000);
    assert!((meta["cost_usd"].as_f64().unwrap() - 4.540016).abs() < 1e-9);
    let transcript = read("transcript.json");
    assert_eq!(transcript["items"][5]["content"][0]["text"], "viewed");
    assert!(
        transcript["items"][6]["content"][0]["text"]
            .as_str()
            .unwrap()
            .contains("turn 2")
    );
}

#[test]
fn malformed_edits_keep_context_and_rejected_edits_recover_without_replaying_bash() {
    for rejection in ["syntax", "http", "stream"] {
        let f = Fixture::new();
        let child = f.task(&["--allow-bash"]);
        let mut req = f.request("/responses");
        let original = body(&mut req);
        let raw = if rejection == "syntax" {
            "{bad"
        } else {
            r#"{"items":[{"type":"function_call_output","call_id":"orphan","output":"invalid"}]}"#
        };
        let command = format!(
            r#"printf x >> count
printf '%s' '{raw}' > "$CODER_SESSION/transcript.json""#
        );
        reply(req, 200, bash(&command));
        let mut req = f.request("/responses");
        let mut input = body(&mut req);
        if rejection != "syntax" {
            assert_eq!(input["input"][0]["call_id"], "orphan");
            if rejection == "http" {
                reply(req, 400, json!({}));
            } else {
                events(
                    req,
                    json!({"type":"response.failed","response":{"error":{"code":"validation_error","message":"No tool call found for function call output"}}}),
                );
            }
            req = f.request("/responses");
            input = body(&mut req);
        }
        assert_eq!(input["input"][0], original["input"][0]);
        assert_eq!(input["input"][2]["type"], "function_call_output");
        assert_eq!(input["input"][2]["call_id"], "edit");
        let notice = if rejection == "syntax" {
            "could not be loaded"
        } else {
            "transcript was restored"
        };
        assert!(input["input"].to_string().contains(notice));
        reply(req, 200, text("recovered"));
        success(child);
        assert_eq!(
            fs::read_to_string(f.home.path().join("count")).unwrap(),
            "x"
        );
    }
}

#[test]
fn project_context_obeys_trust_and_walks_from_root_to_current_folder() {
    let f = Fixture::new();
    let root = f.home.path().join("project");
    let cwd = root.join("sub");
    fs::create_dir_all(&cwd).unwrap();
    fs::create_dir(root.join(".git")).unwrap();
    fs::write(f.home.path().join("AGENTS.md"), "personal instructions").unwrap();
    fs::write(root.join("AGENTS.md"), "repo instructions").unwrap();
    fs::write(root.join("CLAUDE.md"), "lower precedence").unwrap();
    fs::write(cwd.join("CLAUDE.md"), "nested instructions").unwrap();
    for decision in ["initial", "trust", "untrust"] {
        if decision != "initial" {
            success(f.cmd(&[decision]).current_dir(&cwd).spawn().unwrap());
        }
        let child = f
            .cmd(&["-p", "test", "--allow-bash", "--api-base", &f.base])
            .current_dir(&cwd)
            .spawn()
            .unwrap();
        let mut req = f.request("/responses");
        let data = body(&mut req);
        let task = data["input"][0]["content"][0]["text"].as_str().unwrap();
        assert!(task.contains("personal instructions") && task.ends_with("</context>\n\ntest\n"));
        assert!(!task.contains("lower precedence"));
        assert_eq!(task.contains("repo instructions"), decision == "trust");
        assert_eq!(task.contains("nested instructions"), decision == "trust");
        if decision == "trust" {
            assert!(task.find("repo instructions") < task.find("nested instructions"));
        }
        reply(req, 200, text("ok"));
        success(child);
    }
}
#[test]
fn anthropic_tool_results_precede_usage_and_include_cache_tokens_in_context() {
    let f = Fixture::new();
    let child = f.task(&[
        "--allow-bash",
        "--provider",
        "anthropic",
        "--model",
        "claude-opus-5-5",
    ]);
    let mut req = f.request("/v1/messages");
    let first = body(&mut req);
    assert!(
        first["system"]
            .as_str()
            .unwrap()
            .contains("as an image block")
    );
    reply(
        req,
        200,
        json!({"stop_reason":"tool_use",
        "usage":{"input_tokens":40,"cache_read_input_tokens":500,"cache_creation_input_tokens":60,"output_tokens":20},
        "content":[{"type":"tool_use","id":"tool1","name":"bash","input":{"command":"echo sample"}}]}),
    );
    let mut req = f.request("/v1/messages");
    let next = body(&mut req);
    let result = &next["messages"][2];
    assert_eq!(result["role"], "user");
    assert_eq!(result["content"][0]["tool_use_id"], "tool1");
    assert_eq!(result["content"].as_array().unwrap().len(), 1);
    let status = &next["messages"][3];
    assert_eq!(status["role"], "system");
    let line = status["content"].as_str().unwrap();
    let meta: Value =
        serde_json::from_slice(&fs::read(runtime::session(&f).join(".state/meta.json")).unwrap())
            .unwrap();
    assert_eq!(meta["compaction_usage"]["tokens"], 600);
    assert!(line.contains("context 600 /") && line.contains("total in 600 (cached 500) out 20"));
    reply(
        req,
        200,
        json!({"stop_reason":"end_turn","content":[{"type":"text","text":"ok"}]}),
    );
    assert_eq!(success(child), "ok\n");
}

#[test]
fn coder_home_precedence_and_legacy_credentials() {
    let f = Fixture::new();
    let home = f.home.path();
    let fresh = home.join(".coder");
    let legacy = home.join(".freehand");
    let status = || {
        let mut cmd = f.cmd(&["status"]);
        cmd.env_remove("CODER_HOME");
        cmd
    };
    fs::create_dir(&legacy).unwrap();
    fs::write(
        legacy.join("auth.json"),
        r#"{"api_keys":{"OPENAI_API_KEY":"legacy-fixture"}}"#,
    )
    .unwrap();
    let original = fs::read(legacy.join("auth.json")).unwrap();
    let output = status().output().unwrap();
    assert!(!output.status.success());
    assert!(fresh.is_dir());
    assert_eq!(
        fresh.metadata().unwrap().permissions().mode() & 0o777,
        0o700
    );
    assert_eq!(fs::read(legacy.join("auth.json")).unwrap(), original);
    assert!(!fresh.join("auth.json").exists());
    let out = status().output().unwrap();
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stdout).contains(".coder/auth.json"));
    let out = success(status().env("CODER_HOME", &legacy).spawn().unwrap());
    assert!(out.contains(".freehand/auth.json"));
    assert!(out.contains("OPENAI_API_KEY: saved") && !out.contains("legacy-fixture"));
    let out = status().env("CODER_HOME", "").output().unwrap();
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stdout).contains(".coder/auth.json"));
    for (dir, name) in [(&fresh, "personal"), (&legacy, "legacy")] {
        let skill = dir.join("skills").join(name);
        fs::create_dir_all(&skill).unwrap();
        fs::write(
            skill.join("SKILL.md"),
            format!("---\nname: {name}\n---\nexample"),
        )
        .unwrap();
    }
    let run = |arg: &str| success(f.cmd(&[arg]).env_remove("CODER_HOME").spawn().unwrap());
    run("trust");
    let list = run("skills");
    assert!(list.contains("/personal") && !list.contains("/legacy"));
}

#[test]
fn new_install_uses_coder_name_and_home() {
    let f = Fixture::new();
    let version = success(f.cmd(&["--version"]).spawn().unwrap());
    assert_eq!(version.trim(), concat!("coder ", env!("CARGO_PKG_VERSION")));
    let mut child = f
        .cmd(&["login", "openai"])
        .env_remove("CODER_HOME")
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    writeln!(child.stdin.take().unwrap(), "fresh-fixture").unwrap();
    success(child);
    assert!(f.home.path().join(".coder/auth.json").is_file());
    assert!(!f.home.path().join(".freehand").exists());
}

#[test]
fn changing_the_endpoint_does_not_forward_saved_credentials() {
    let f = Fixture::new();
    f.seed(4102444800);
    let path = f.home.path().join("config.json");
    for (mode, endpoint, explicit, expected) in [
        ("api_key", "https://api.openai.com/v1", false, None),
        (
            "api_key",
            "https://api.openai.com/v1",
            true,
            Some("Bearer fake-key"),
        ),
        ("api_key", f.base.as_str(), false, Some("Bearer fake-key")),
        ("chatgpt", "https://api.openai.com/v1", false, None),
        ("google", "https://gateway.invalid/v1", false, None),
    ] {
        let mut cfg = json!({"api_base":endpoint,"auth":mode});
        if mode == "api_key" {
            cfg["api_key_env"] = json!("NAMED_KEY");
        }
        if mode == "google" {
            cfg["provider"] = json!("openai-chat");
        }
        fs::write(&path, cfg.to_string()).unwrap();
        let mut cmd = f.cmd(&["--api-base", &format!("{}/", f.base)]);
        if explicit {
            cmd.args(["--api-key-env", "NAMED_KEY"]);
        }
        let child = cmd
            .arg("models")
            .env("NAMED_KEY", "fake-key")
            .env("OPENAI_API_KEY", "never-implicit")
            .spawn()
            .unwrap();
        let request = f.request("/models");
        assert_eq!(header(&request, "authorization"), expected, "{mode}");
        reply(request, 200, json!({"data":[]}));
        assert_eq!(success(child), "");
        assert_eq!(f.read("config.json"), cfg);
    }
}

#[test]
fn logout_clears_partial_tokens_without_changing_other_accounts_or_settings() {
    let f = Fixture::new();
    let other = json!({"subject":"other","client_id":"other-client","refresh_token":"keep-refresh","access_token":"keep-access"});
    let data = json!({"active":"one","accounts":{
        "one":{"subject":"one","client_id":"registration","access_token":"partial","id_token":"identity","expires_at":1},
        "other":other},"api_keys":{"OPENAI_API_KEY":"remove","CUSTOM":"keep"}});
    fs::write(f.home.path().join("auth.json"), data.to_string()).unwrap();
    let cfg = f.home.path().join("config.json");
    fs::write(&cfg, "{broken").unwrap();
    let log = success(f.cmd(&["logout"]).spawn().unwrap());
    assert!(log.contains("Signed out locally"), "{log}");
    assert!(success(f.cmd(&["logout"]).spawn().unwrap()).contains("Not signed in"));
    success(f.cmd(&["logout", "openai"]).spawn().unwrap());
    let saved = f.read("auth.json");
    assert_eq!(saved["active"], "one");
    assert_eq!(
        saved["accounts"]["one"],
        json!({"subject":"one","client_id":"registration"})
    );
    assert_eq!(saved["accounts"]["other"], other);
    assert_eq!(saved["api_keys"], json!({"CUSTOM":"keep"}));
    assert_eq!(fs::read(cfg).unwrap(), b"{broken");
    assert!(f.server.try_recv().unwrap().is_none());
}

#[test]
fn invalid_key_entries_do_not_disable_valid_credentials() {
    let f = Fixture::new();
    let keys =
        json!({"OPENAI_API_KEY":"good-private","EMPTY":"","DAMAGED":null,"FUTURE":{"version":2}});
    fs::write(
        f.home.path().join("auth.json"),
        json!({"api_keys":keys}).to_string(),
    )
    .unwrap();
    let status = success(f.cmd(&["status"]).spawn().unwrap());
    assert!(status.contains("OPENAI_API_KEY: saved"), "{status}");
    for private in ["good-private", "EMPTY", "DAMAGED", "FUTURE"] {
        assert!(!status.contains(private));
    }
    let child = f.task(&["--api-key-env", "OPENAI_API_KEY"]);
    let req = f.request("/responses");
    assert_eq!(header(&req, "authorization"), Some("Bearer good-private"));
    reply(req, 200, text("ok"));
    assert_eq!(success(child), "ok\n");
    f.save(&["login", "--key-env", "CUSTOM"], "added");
    success(f.cmd(&["logout", "--key-env", "CUSTOM"]).spawn().unwrap());
    assert_eq!(f.read("auth.json")["api_keys"], keys);
}

#[test]
fn status_keeps_untrusted_account_labels_on_one_line() {
    let f = Fixture::new();
    f.seed(4102444800);
    let mut data = f.read("auth.json");
    data["accounts"]["u"]["email"] = json!("test@example.org\nsecond\x1b[31m");
    data["api_keys"] = json!({"BAD\nNAME":"fake-credential"});
    fs::write(f.home.path().join("auth.json"), data.to_string()).unwrap();
    fs::write(
        f.home.path().join("config.json"),
        json!({"provider":"custom\tname\x1b[31m"}).to_string(),
    )
    .unwrap();
    let status = success(f.cmd(&["status"]).spawn().unwrap());
    assert!(status.contains("Provider of new sessions: custom name\n"));
    assert!(
        status.starts_with("Signed in with ChatGPT as test@example.org second\n"),
        "{status}"
    );
    assert!(
        !status.contains('\x1b') && !status.contains("BAD") && !status.contains("fake-credential")
    );
}
