//! Exercise trusted hooks and environment filters through actual Bash calls.

// Rust guideline compliant 2026-08-12

use super::{Fixture, bash, body, reply, success, text};
use serde_json::{Value, json};
use std::{fs, io::Write, process::Stdio};

fn manual(f: &Fixture, settings: Value) -> String {
    fs::write(f.home.path().join("config.json"), settings.to_string()).unwrap();
    let mut child = f
        .cmd(&["--plain", "--allow-bash", "--api-base", &f.base])
        .env("EXAMPLE_TOKEN", "synthetic")
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    writeln!(
        child.stdin.take().unwrap(),
        "!! printf '%s' \"$EXAMPLE_TOKEN\" > ran\n/quit"
    )
    .unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success(), "{output:?}");
    String::from_utf8(output.stderr).unwrap()
}

#[test]
fn pre_bash_limits_and_refusals_stop_the_command() {
    for (spec, reason) in [
        (
            json!({"command":"sleep 2","timeout_s":" 1 "}),
            "hook timed out after 1s",
        ),
        (json!("exit 7"), "hook exited with status 7"),
        (json!("echo hidden; echo policy >&2; exit 1"), "policy"),
        (json!("echo '  ' >&2; echo refusal; exit 1"), "refusal"),
    ] {
        let f = Fixture::new();
        let log = manual(
            &f,
            json!({"hooks": {
                "pre_bash":[spec, "touch later"],
                "post_bash":"touch observed"
            }}),
        );
        assert!(log.contains(&format!("blocked by hook: {reason}")), "{log}");
        assert_eq!(log.matches("blocked by hook:").count(), 1, "{log}");
        assert!(!log.contains("hidden"));
        for name in ["later", "ran", "observed"] {
            assert!(!f.home.path().join(name).exists(), "{name} after {reason}");
        }
    }
}

#[test]
fn malformed_environment_options_never_restore_full_inheritance() {
    for policy in [
        json!({"inherit":false}),
        json!({"ignore_default_excludes":"false"}),
        json!({"set":["EXAMPLE_TOKEN=redacted"]}),
    ] {
        let f = Fixture::new();
        let log = manual(&f, json!({"shell_environment_policy":policy}));
        assert!(log.contains("shell_environment_policy."), "{log}");
        assert!(!f.home.path().join("ran").exists());
    }
}

#[test]
fn environment_patterns_and_observers_survive_real_bash() {
    let f = Fixture::new();
    let home = f.home.path();
    let settings = json!({
        "hooks":{
            "on_session_start":["exit 1","cat >> events"],
            "pre_bash":"cat >> events",
            "post_bash":["exit 2","cat >> events"],
            "post_turn":["exit 3","cat >> events"]
        },
        "shell_environment_policy":{
            "include_only":["HOME","PATH","sample****var"],
            "exclude":["sam***private*"],
            "set":{"EXTRA":"override"}
        }
    });
    fs::write(home.join("config.json"), settings.to_string()).unwrap();
    let child = f
        .cmd(&["-p", "test", "--api-base", &f.base, "--allow-bash"])
        .env("SAMPLE_PRIVATE_VAR", "exclude")
        .env("SAMPLE_NORMAL_VAR", "keep")
        .env("UNRELATED", "omit")
        .spawn()
        .unwrap();
    let command =
        r#"printf '%s' "$SAMPLE_PRIVATE_VAR:$SAMPLE_NORMAL_VAR:$UNRELATED:$EXTRA"; exit 8"#;
    reply(f.request("/responses"), 200, bash(command));
    let mut req = f.request("/responses");
    let response = body(&mut req);
    reply(req, 200, text("done"));
    assert_eq!(success(child), "done\n");
    let tool = response["input"]
        .as_array()
        .unwrap()
        .iter()
        .find(|item| item["type"] == "function_call_output" && item["call_id"] == "edit")
        .expect("missing result for the requested command");
    assert_eq!(
        tool["output"].as_str().unwrap().lines().next(),
        Some(":keep::override")
    );
    let rows = fs::read_to_string(home.join("events"))
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str::<Value>(line).unwrap())
        .collect::<Vec<_>>();
    assert_eq!(
        rows.iter()
            .map(|e| e["event"].as_str().unwrap())
            .collect::<Vec<_>>(),
        ["on_session_start", "pre_bash", "post_bash", "post_turn"]
    );
    for row in &rows {
        assert_eq!(row["cwd"], json!(home.canonicalize().unwrap()));
        assert_eq!(row["session"], rows[0]["session"]);
    }
    assert_eq!(rows[1]["command"], command);
    assert_eq!(rows[2]["command"], command);
    assert_eq!(rows[2]["exit_code"], 8);
    assert_eq!(rows[3]["status"], "done");
    for (field, scale) in [
        (&rows[2]["duration_s"], 1000.),
        (&rows[3]["elapsed_s"], 10.),
    ] {
        let value = field.as_f64().unwrap() * scale;
        assert!((value - value.round()).abs() < 1e-8, "{field}");
    }
}

#[test]
fn login_profiles_cannot_restore_filtered_variables() {
    for filtered in [true, false] {
        let f = Fixture::new();
        fs::write(
            f.home.path().join(".bash_profile"),
            "export EXAMPLE_TOKEN=profile\n",
        )
        .unwrap();
        let settings = if filtered {
            json!({"shell_environment_policy":{"ignore_default_excludes":false}})
        } else {
            json!({})
        };
        manual(&f, settings);
        let sent = fs::read_to_string(f.home.path().join("ran")).unwrap();
        assert_eq!(sent, if filtered { "" } else { "profile" });
    }
}
