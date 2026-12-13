//! Optional Google Cloud credentials and the Freehand Copilot SDK adapter.

// Rust guideline compliant 2026-08-12

use crate::{
    Login,
    auth::{Store, field},
    config,
};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::env;
use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};
use wait_timeout::ChildExt;

const INSTALL: &str = "Install the Freehand Copilot SDK adapter (freehand-ai[copilot]) and set CODER_COPILOT_PYTHON to its Python executable.";
const GOOGLE: &str = "Enable Vertex AI with cargo build --features vertex.";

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
    println!("Removed the active Copilot-managed sign-in.");
    if result["authenticated"] == true {
        println!("Another credential source remains active.");
    }
    Ok(())
}

pub fn invoke(store: &Store, request: Value, browser: bool) -> Result<Value> {
    let mut command =
        Command::new(crate::app_env("COPILOT_PYTHON").unwrap_or_else(|| "python3".into()));
    for (key, _) in env::vars_os() {
        let name = key.to_string_lossy();
        if name.starts_with("COPILOT_PROVIDER")
            || matches!(&*name, "GITHUB_COPILOT_API_TOKEN" | "COPILOT_API_URL")
        {
            command.env_remove(key);
        }
    }
    let mut child = command
        .env("FREEHAND_HOME", &store.0)
        .args(["-I", "-u", "-m", "freehand.copilot_bridge"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .context(INSTALL)?;
    let result = (|| -> Result<Value> {
        writeln!(child.stdin.take().context(INSTALL)?, "{request}")?;
        let stdout = child.stdout.take().context(INSTALL)?;
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            for line in BufReader::new(stdout).lines().map_while(Result::ok) {
                if tx.send(line).is_err() {
                    break;
                }
            }
        });
        let deadline = Instant::now()
            + Duration::from_secs(if request["operation"] == "login" {
                600
            } else {
                300
            });
        loop {
            let line = rx
                .recv_timeout(deadline.saturating_duration_since(Instant::now()))
                .context(INSTALL)?;
            let event: Value = serde_json::from_str(&line)?;
            ensure!(
                event.get("error").is_none(),
                "Copilot SDK request failed. {INSTALL}"
            );
            if let Some(login) = event.get("login") {
                let url = field(login, "url").context("Missing verification URL")?;
                ensure!(
                    url.trim_end_matches('/') == "https://github.com/login/device",
                    "Unexpected verification URL"
                );
                println!(
                    "Open {url} and enter code {}.",
                    field(login, "code").context("Missing device code")?
                );
                if browser {
                    let _ = webbrowser::open(url);
                }
            }
            if let Some(result) = event.get("result") {
                return Ok(result.clone());
            }
        }
    })();
    if result.is_err() || child.wait_timeout(Duration::from_secs(2))?.is_none() {
        let _ = child.kill();
    }
    let _ = child.wait();
    let result = result?;
    if request["operation"] != "call" {
        let status = result.get("status").unwrap_or(&result);
        store.write("copilot-status.json",&serde_json::to_vec(&json!({
            "authenticated":status["authenticated"]==true,"login":field(status,"login").unwrap_or("")
        }))?)?;
    }
    Ok(result)
}

pub fn vertex(store: &Store, args: &Login) -> Result<()> {
    ensure!(cfg!(feature = "vertex"), GOOGLE);
    let preset = config::preset(args)?;
    let label = field(&config::SERVICES[&args.service], "label").context("Unknown service")?;
    config::switch(store, preset, label)?;
    println!("New sessions use {label}.");
    if let Some(path) = env::var_os("GOOGLE_APPLICATION_CREDENTIALS")
        && !std::path::Path::new(&path).is_file()
    {
        eprintln!("The file named by GOOGLE_APPLICATION_CREDENTIALS does not exist.");
    } else if !adc_path().is_some_and(|p| p.is_file()) {
        eprintln!("Not signed in to Google Cloud. Run gcloud auth application-default login.");
    }
    Ok(())
}

fn adc_path() -> Option<std::path::PathBuf> {
    env::var_os("GOOGLE_APPLICATION_CREDENTIALS")
        .map(std::path::PathBuf::from)
        .or_else(|| {
            env::var_os("CLOUDSDK_CONFIG")
                .map(std::path::PathBuf::from)
                .or_else(|| env::home_dir().map(|p| p.join(".config/gcloud")))
                .map(|p| p.join("application_default_credentials.json"))
        })
}

#[derive(Default)]
pub struct Google {
    #[cfg(feature = "vertex")]
    session: std::cell::RefCell<
        Option<(
            tokio::runtime::Runtime,
            google_cloud_auth::credentials::AccessTokenCredentials,
        )>,
    >,
}

impl Google {
    #[cfg(feature = "vertex")]
    pub fn token(&self, force: bool) -> Result<String> {
        use google_cloud_auth::credentials;
        const SCOPE: [&str; 1] = ["https://www.googleapis.com/auth/cloud-platform"];
        let mut session = self.session.borrow_mut();
        if force || session.is_none() {
            let rt = tokio::runtime::Builder::new_current_thread()
                .enable_all()
                .build()?;
            let creds = rt.block_on(async {
                // The SDK's default search omits gcloud's custom configuration directory.
                let result = if env::var_os("GOOGLE_APPLICATION_CREDENTIALS").is_none()
                    && env::var_os("CLOUDSDK_CONFIG").is_some()
                    && let Some(path) = adc_path().filter(|p| p.is_file())
                {
                    let data = serde_json::from_slice(&std::fs::read(path)?)?;
                    credentials::user_account::Builder::new(data)
                        .with_scopes(SCOPE)
                        .build_access_token_credentials()
                } else {
                    credentials::Builder::default()
                        .with_scopes(SCOPE)
                        .build_access_token_credentials()
                };
                result.map_err(|_| anyhow::anyhow!("Run gcloud auth application-default login."))
            })?;
            *session = Some((rt, creds));
        }
        let (rt, creds) = session.as_ref().context("Missing Google credentials")?;
        rt.block_on(creds.access_token()).map(|t| t.token).map_err(|_|anyhow::anyhow!(
            "Could not refresh Google credentials. Run gcloud auth application-default login."
        ))
    }

    #[cfg(not(feature = "vertex"))]
    pub fn token(&self, _force: bool) -> Result<String> {
        anyhow::bail!(GOOGLE)
    }
}
