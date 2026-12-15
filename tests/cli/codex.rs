//! Exercise opt-in Codex account linking against a local stdio app server.

// Rust guideline compliant 2026-08-12

use super::{
    B64, Engine, Fixture, body, design::observe, header, json, reply, success, terminal::Terminal,
    text,
};
use std::{fs, os::unix::fs::PermissionsExt, process::Command};

fn setup(f: &Fixture, initial: &str) {
    let root = f.home.path();
    let home = root.join("other codex");
    fs::create_dir(&home).unwrap();
    fs::write(
        home.join("config.toml"),
        "cli_auth_credentials_store = 'keyring'",
    )
    .unwrap();
    let bin = root.join("bin");
    fs::create_dir(&bin).unwrap();
    let jwt = |workspace: &str| {
        format!("e30.{}.signature",B64.encode(json!({"exp":4_102_444_800u64,"sub":"codex-fixture-user","https://api.openai.com/auth":{"chatgpt_account_id":workspace}}).to_string()))
    };
    fs::write(root.join("method"), initial).unwrap();
    fs::write(root.join("sample"), jwt("workspace-one")).unwrap();
    fs::write(root.join("other"), jwt("workspace-two")).unwrap();
    let script = bin.join("codex");
    fs::write(&script,r#"#!/bin/sh
set -eu
test -z "${OPENAI_API_KEY:-}"
echo "$*" >> "$HOME/commands"
if [ "$1" = login ]; then
  test ! -e "$HOME/cancel" || exit 1
  test "$(dirname "$CODEX_HOME")" -ef "$CODER_HOME"
  test ! "$CODEX_HOME" -ef "$HOME/other codex"
  printf '{"auth_mode":"chatgpt","tokens":{"access_token":"%s","refresh_token":"private-fixture"}}' "$(cat "$HOME/sample")" > "$CODEX_HOME/auth.json"
  exit 0
fi
test "$1" = app-server
test "$CODEX_HOME" -ef "$HOME/other codex"
read -r init
echo '{"id":1,"result":{"userAgent":"coder/0.177.4 (demo)"}}'
read -r initialized
read -r request
case "$request" in *getAuthStatus*'"includeToken":false'*) ;; *) exit 1 ;; esac
echo '{"method":"account/updated","params":{}}'
case "$(cat "$HOME/method")" in
  none) mode=null; token=null ;;
  key) mode='"apikey"'; token='"key-not-for-coder"' ;;
  broken) echo '{"id":2,"error":{"message":"hidden-server-text"}}'; exit 0 ;;
  *) mode='"chatgpt"'; token="\"$(cat "$HOME/sample")\"" ;;
esac
printf '{"id":2,"result":{"authMethod":%s,"authToken":null,"requiresOpenaiAuth":true}}\n' "$mode"
read -r request
case "$request" in *getAuthStatus*'"includeToken":true'*) ;; *) exit 1 ;; esac
printf '{"id":3,"result":{"authMethod":%s,"authToken":%s,"requiresOpenaiAuth":true}}\n' "$mode" "$token"
"#).unwrap();
    fs::set_permissions(&script, fs::Permissions::from_mode(0o700)).unwrap();
}

fn cmd(f: &Fixture, args: &[&str]) -> Command {
    let mut c = f.cmd(args);
    c.env("CODEX_HOME", f.home.path().join("other codex")).env(
        "PATH",
        std::env::join_paths([f.home.path().join("bin"), "/usr/bin".into(), "/bin".into()])
            .unwrap(),
    );
    c
}

#[test]
fn login_reuses_or_starts_codex_without_importing_secrets() {
    let mut rows = vec![];
    for (initial, fresh, device, cancel, success) in [
        ("chatgpt", false, false, false, true),
        ("none", false, false, false, true),
        ("none", false, true, false, true),
        ("chatgpt", true, false, true, false),
        ("none", false, false, true, false),
        ("key", false, false, false, false),
        ("broken", false, false, false, false),
        ("key", true, true, false, true),
    ] {
        let f = Fixture::new();
        setup(&f, initial);
        let root = f.home.path();
        if cancel {
            fs::write(root.join("cancel"), "").unwrap();
        }
        let mut c = cmd(&f, &["login", "codex"]);
        c.env("OPENAI_API_KEY", "environment-key");
        if fresh {
            c.arg("--new-account");
        }
        if device {
            c.arg("--no-browser");
        }
        let out = c.output().unwrap();
        assert_eq!(out.status.success(), success, "{out:?}");
        let log = fs::read_to_string(root.join("commands")).unwrap();
        let launched = log.lines().filter(|line| line.starts_with("login")).count();
        let mut captures =
            String::from_utf8(out.stdout).unwrap() + &String::from_utf8(out.stderr).unwrap();
        for name in ["auth.json", "config.json"] {
            captures.push_str(&fs::read_to_string(root.join(name)).unwrap_or_default());
        }
        for secret in [
            "workspace-one",
            "codex-fixture-user",
            "signature",
            "key-not-for-coder",
            "environment-key",
            "hidden-server-text",
        ] {
            assert!(!captures.contains(secret));
        }
        let linked = root.join("auth.json").exists();
        let switched = root.join("config.json").exists();
        assert_eq!((linked, switched), (success, success));
        if success {
            assert_eq!(
                f.read("auth.json").as_object().unwrap()["codex_account_fingerprint"]
                    .as_str()
                    .unwrap()
                    .len(),
                64
            );
            let cfg = f.read("config.json");
            assert_eq!(cfg["auth"], "codex");
            assert_eq!(cfg["api_base"], "https://chatgpt.com/backend-api/codex");
            assert_eq!(cfg["provider"], "openai-responses");
        }
        let expected_launch = fresh || initial == "none";
        assert_eq!(launched, usize::from(expected_launch));
        assert_eq!(
            log.contains("login --device-auth"),
            expected_launch && device
        );
        rows.push(vec![
            launched as u64,
            log.contains("login --device-auth").into(),
            out.status.success().into(),
            linked.into(),
            switched.into(),
        ]);
    }
    observe("codexLogin.json", &rows);
}

#[test]
fn setup_and_logout_leave_codex_in_control() {
    let f = Fixture::new();
    setup(&f, "chatgpt");
    let mut t = Terminal::run(&mut cmd(&f, &[]), 25, 105);
    t.wait("Set up Coder");
    t.wait("Continue with ChatGPT (codex)");
    t.send(&"\x1b[B".repeat(5));
    t.wait("❯ Continue with ChatGPT (codex)");
    t.send("\r");
    t.wait("Ask anything");
    t.send("/status\r");
    t.wait("ChatGPT (codex)");
    t.finish();
    assert_eq!(f.read("config.json")["auth"], "codex");
    assert!(success(cmd(&f, &["status"]).spawn().unwrap()).contains("ChatGPT (codex)"));
    let before = fs::read(f.home.path().join("commands")).unwrap();
    assert!(success(cmd(&f, &["logout"]).spawn().unwrap()).contains("Disconnected Codex"));
    assert_eq!(fs::read(f.home.path().join("commands")).unwrap(), before);
    assert!(
        f.read("auth.json")
            .get("codex_account_fingerprint")
            .is_none()
    );
    assert!(!cmd(&f, &["models"]).output().unwrap().status.success());
}

#[test]
fn codex_refuses_external_routes_and_changed_workspaces() {
    let f = Fixture::new();
    setup(&f, "chatgpt");
    success(cmd(&f, &["login", "codex"]).spawn().unwrap());
    let root = f.home.path();
    let before = fs::read(root.join("commands")).unwrap();
    let bad = cmd(&f, &["--auth", "codex", "--api-base", &f.base, "models"])
        .output()
        .unwrap();
    assert!(!bad.status.success());
    assert!(String::from_utf8_lossy(&bad.stderr).contains("Codex Responses endpoint"));
    assert_eq!(fs::read(root.join("commands")).unwrap(), before);
    let child = cmd(&f, &["--api-base", &f.base, "-p", "alternate"])
        .spawn()
        .unwrap();
    let mut req = f.request("/responses");
    assert!(header(&req, "Authorization").is_none());
    assert!(header(&req, "ChatGPT-Account-Id").is_none());
    assert!(body(&mut req)["input"].is_array());
    reply(req, 200, text("done"));
    success(child);
    assert_eq!(fs::read(root.join("commands")).unwrap(), before);
    fs::copy(root.join("other"), root.join("sample")).unwrap();
    let changed = cmd(&f, &["models"])
        .env("HTTPS_PROXY", "http://127.0.0.1:1")
        .output()
        .unwrap();
    assert!(!changed.status.success());
    let err = String::from_utf8_lossy(&changed.stderr);
    assert!(err.contains("workspace changed"), "{err}");
    assert!(!err.contains("signature"));
}

#[test]
fn native_sign_ins_stay_independent_of_the_codex_link() {
    use std::{io::Write, process::Stdio};

    let f = Fixture::new();
    setup(&f, "chatgpt");
    let root = f.home.path();
    f.seed(4_102_444_800);
    let mut save = cmd(&f, &["login", "openai"])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    writeln!(save.stdin.take().unwrap(), "native-key").unwrap();
    success(save);
    let original = f.read("auth.json");
    let native_requests = || {
        for (mode, bearer) in [("chatgpt", "Bearer old"), ("api_key", "Bearer native-key")] {
            let mut c = cmd(&f, &["--auth", mode, "--api-base", &f.base, "-p", "native"]);
            if mode == "api_key" {
                c.args(["--api-key-env", "OPENAI_API_KEY"]);
            }
            let child = c.spawn().unwrap();
            let req = f.request("/responses");
            assert_eq!(header(&req, "Authorization"), Some(bearer));
            assert!(header(&req, "ChatGPT-Account-Id").is_none());
            reply(req, 200, text("native result"));
            assert!(success(child).contains("native result"));
        }
    };
    native_requests();
    assert!(!root.join("commands").exists());
    success(cmd(&f, &["login", "codex"]).spawn().unwrap());
    let linked = f.read("auth.json");
    let config = f.read("config.json");
    for key in ["active", "accounts", "api_keys"] {
        assert_eq!(linked[key], original[key]);
    }
    fs::write(root.join("cancel"), "").unwrap();
    assert!(
        !cmd(&f, &["login", "codex", "--new-account"])
            .output()
            .unwrap()
            .status
            .success()
    );
    assert_eq!(f.read("auth.json"), linked);
    assert_eq!(f.read("config.json"), config);
    let commands = fs::read(root.join("commands")).unwrap();
    native_requests();
    success(cmd(&f, &["logout", "codex"]).spawn().unwrap());
    assert_eq!(f.read("auth.json"), original);
    let (child, params) = f.browser(&["--new-account"]);
    f.grant(&params, "native", &params["nonce"], &params["scope"]);
    success(child);
    let cfg = f.read("config.json");
    assert_ne!(cfg["auth"], "codex");
    assert!(cfg["api_base"].is_null());
    assert_eq!(f.read("auth.json")["active"], "native");
    assert_eq!(fs::read(root.join("commands")).unwrap(), commands);
}

#[test]
fn file_login_uses_coders_own_prompt_tools_and_model() {
    for agent in [false, true] {
        let f = Fixture::new();
        let home = f.home.path().join(".codex");
        fs::create_dir(&home).unwrap();
        fs::write(
            home.join("config.toml"),
            "model = 'foreign-model'\ndeveloper_instructions = 'foreign-prompt'\n",
        )
        .unwrap();
        let claims = json!({"exp":4_102_444_800u64,"sub":"local",
            "https://api.openai.com/auth":{"chatgpt_account_id":"workspace"}});
        let access = format!("e30.{}.signature", B64.encode(claims.to_string()));
        let path = home.join("auth.json");
        let mut saved = json!({"tokens":{"access_token":access,"account_id":"workspace",
            "refresh_token":"never-import"},"other_sessions":[{"tokens":{"access_token":"inactive"}}]});
        if agent {
            saved["auth_mode"] = json!("chatgpt");
        }
        fs::write(&path, saved.to_string()).unwrap();
        // No Codex executable exists on this PATH. A closed loopback proxy
        // prevents a live request while Coder records the outgoing body.
        success(f.cmd(&["login", "codex"]).spawn().unwrap());
        let mut command = f.cmd(&["--model", "native-model", "--timeout-s", "1", "-p", "hello"]);
        if agent {
            command.arg("--allow-bash");
        }
        let out = command
            .env("HTTPS_PROXY", "http://127.0.0.1:1")
            .output()
            .unwrap();
        assert!(!out.status.success());
        let trace = success(f.cmd(&["trace", "--request", "1"]).spawn().unwrap());
        let payload: serde_json::Value = serde_json::from_str(&trace).unwrap();
        assert_eq!(payload["model"], "native-model");
        if agent {
            let session = super::runtime::session(&f).canonicalize().unwrap();
            let transcript = session.join("transcript.json");
            let expected = include_str!("../../src/prompt.md")
                .replace("{transcript_path}", transcript.to_str().unwrap())
                .replace("{image_part}", "an input_image part");
            assert_eq!(payload["instructions"], expected);
            assert_eq!(payload["tools"][0]["name"], "bash");
        } else {
            assert_eq!(
                payload["instructions"],
                "You are Coder. No tools are available. Answer the user's request directly."
            );
            assert_eq!(payload["tools"], json!([]));
        }
        success(f.cmd(&["logout", "codex"]).spawn().unwrap());
        assert_eq!(fs::read_to_string(&path).unwrap(), saved.to_string());
        assert_eq!(fs::read_dir(&home).unwrap().count(), 2);
        saved["auth_mode"] = json!("apikey");
        saved["OPENAI_API_KEY"] = json!("do-not-link");
        fs::write(&path, saved.to_string()).unwrap();
        let rejected = f.cmd(&["login", "codex"]).output().unwrap();
        assert!(!rejected.status.success());
        assert!(!String::from_utf8_lossy(&rejected.stderr).contains("do-not-link"));
        assert!(
            f.read("auth.json")
                .get("codex_account_fingerprint")
                .is_none()
        );
        let captures =
            trace + &f.read("auth.json").to_string() + &f.read("config.json").to_string();
        for secret in [
            &access[..],
            "never-import",
            "foreign-prompt",
            "foreign-model",
            "inactive",
        ] {
            assert!(!captures.contains(secret));
        }
    }
}

#[test]
fn codex_lifecycle_keeps_external_and_native_credentials_intact() {
    use std::os::unix::fs::MetadataExt;
    let mut rows = Vec::new();
    for external in 0..4 {
        for action in 0..3 {
            let f = Fixture::new();
            setup(&f, "none");
            f.seed(4_102_444_800);
            let initial = f.read("auth.json");
            let root = f.home.path();
            let shared = root.join("other codex");
            let standalone = shared.join("auth.json");
            fs::write(shared.join("config.toml"), "").unwrap();
            let local = root.join("codex/auth.json");
            success(cmd(&f, &["login", "codex"]).spawn().unwrap());
            assert!(!standalone.exists());
            assert_eq!(fs::metadata(&local).unwrap().mode() & 0o777, 0o600);
            assert_eq!(
                fs::metadata(local.parent().unwrap()).unwrap().mode() & 0o777,
                0o700
            );
            assert_eq!(f.read("auth.json")["codex_private"], true);
            let saved = fs::read(&local).unwrap();
            let login = fs::read(root.join("commands")).unwrap();
            success(cmd(&f, &["login", "codex"]).spawn().unwrap());
            assert_eq!(fs::read(root.join("commands")).unwrap(), login);
            if external != 0 {
                let user = if external == 2 {
                    "different-user"
                } else {
                    "codex-fixture-user"
                };
                let workspace = if external == 3 {
                    "different-workspace"
                } else {
                    "workspace-one"
                };
                let payload = B64.encode(
                    json!({"sub":user,"exp":4_102_444_800u64,
                    "https://api.openai.com/auth":{"chatgpt_account_id":workspace}})
                    .to_string(),
                );
                fs::write(
                    &standalone,
                    json!({"auth_mode":"chatgpt","tokens":{
                    "access_token":format!("e30.{payload}.distinct"),"refresh_token":"external"}})
                    .to_string(),
                )
                .unwrap();
            }
            let original = fs::read(&standalone).ok();
            let models = || {
                cmd(&f, &["models"])
                    .env("HTTPS_PROXY", "http://127.0.0.1:1")
                    .output()
                    .unwrap()
            };
            let request = models();
            assert!(!request.status.success());
            assert!(!String::from_utf8_lossy(&request.stderr).contains("workspace changed"));
            let source = || {
                let data = f.read("auth.json");
                if data.get("codex_account_fingerprint").is_none() {
                    0
                } else if data["codex_private"] == true {
                    1
                } else {
                    2
                }
            };
            let selected = source();
            assert_eq!(selected, if external == 1 { 2 } else { 1 });
            assert_eq!(fs::read(&local).unwrap(), saved);
            if action != 0 {
                let service = if action == 1 { "codex" } else { "codex-local" };
                success(cmd(&f, &["logout", service]).spawn().unwrap());
            }
            let current = f.read("auth.json");
            rows.push(vec![
                external,
                action,
                selected,
                source(),
                local.exists().into(),
                (fs::read(&standalone).ok() == original).into(),
                (current["active"] == initial["active"]
                    && current["accounts"] == initial["accounts"])
                    .into(),
            ]);
            assert_eq!(fs::read(&standalone).ok(), original);
            if external == 1 && action == 0 {
                fs::remove_file(&standalone).unwrap();
                let after = models();
                assert!(String::from_utf8_lossy(&after.stderr).contains("Run coder login codex"));
                assert_eq!(source(), 2);
            }
        }
    }
    observe("codexLifecycle.json", &rows);
}
