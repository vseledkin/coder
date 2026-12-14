//! Optional Google Cloud credentials and the Freehand Copilot SDK adapter.

// Rust guideline compliant 2026-08-12

mod bridge;
mod google;
use crate::{
    Login,
    auth::{Store, field},
    config,
};
use anyhow::{Result, ensure};
pub(crate) use bridge::Failure;
pub(crate) use google::{google_ready, vertex};
use serde_json::{Value, json};
use std::env;
use std::process::{Command, Stdio};

const INSTALL: &str = "Install the Freehand Copilot SDK adapter (freehand-ai[copilot]) and set CODER_COPILOT_PYTHON to its Python executable.";

/// Per-conversation SDK state survives reopening the transcript between ACP requests.
#[derive(Clone, Default)]
pub(crate) struct Clients {
    pub google: google::Google,
    pub copilot: bridge::Bridge,
}

pub fn ready(store: &Store) -> bool {
    let cached = store
        .read("copilot-status.json", Value::Null)
        .unwrap_or_default();
    let configured = cached["authenticated"] == true
        || ["COPILOT_GITHUB_TOKEN", "GH_TOKEN", "GITHUB_TOKEN"]
            .iter()
            .any(|k| env::var(k).is_ok_and(|s| !s.is_empty()));
    configured
        && (crate::app_env("COPILOT_PYTHON").is_some()
            || Command::new("python3")
                .args(["-I", "-c", "import copilot, freehand.copilot_bridge"])
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status()
                .is_ok_and(|s| s.success()))
}

pub fn login(store: &Store, args: &Login) -> Result<()> {
    if !args.allow_plaintext {
        println!(
            "The Copilot runtime keeps your sign-in in a file under {} instead of the keychain.",
            store.0.join("copilot-sdk").display()
        );
        ensure!(
            matches!(
                config::read_line("Keep the sign-in in that file?", "N")?
                    .to_lowercase()
                    .as_str(),
                "y" | "yes"
            ),
            "No sign-in started. Pass --allow-plaintext to agree to file storage."
        );
    }
    let result = invoke(
        store,
        json!({"operation":"login","allow_plaintext":true}),
        !args.no_browser,
    )?;
    ensure!(
        result["authenticated"] == true,
        "GitHub Copilot sign-in was not completed."
    );
    println!(
        "Signed in with GitHub Copilot as {}.",
        field(&result, "login").unwrap_or("your GitHub account")
    );
    if args.default {
        config::switch(store, json!({"provider":"copilot"}), "GitHub Copilot")?;
    }
    Ok(())
}

pub fn logout(store: &Store) -> Result<()> {
    let result = invoke(store, json!({"operation":"logout"}), false)?;
    ui_println!("Removed the active Copilot-managed sign-in.");
    if result["authenticated"] == true {
        ui_println!("Another credential source remains active.");
    }
    Ok(())
}

pub fn invoke(store: &Store, request: Value, browser: bool) -> Result<Value> {
    let result = bridge::invoke(store, &request, browser)?;
    if request["operation"] != "call" {
        let status = result.get("status").unwrap_or(&result);
        store.write("copilot-status.json",&serde_json::to_vec(&json!({
            "authenticated":status["authenticated"]==true,"login":field(status,"login").unwrap_or("")
        }))?)?;
    }
    Ok(result)
}
