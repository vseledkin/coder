//! Guide terminal users through folder trust, service choice, and private sign-in.

// Rust guideline compliant 2026-08-12

pub(crate) mod models;

use crate::{
    Cli, Login,
    auth::{Store, field},
    config::{self, Route, SERVICES},
    oauth::OpenAi,
    project::Project,
    sdk,
    terminal::{
        self,
        dialog::{self, Questions},
    },
    transport,
};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::env;

fn options<const N: usize>(pairs: [(&str, &str); N]) -> Vec<dialog::Choice> {
    pairs
        .into_iter()
        .map(|(id, label)| (id.into(), label.into()))
        .collect()
}

pub(crate) fn trust(store: &Store) -> Result<bool> {
    let project = Project::current()?;
    let folder = project
        .root
        .to_str()
        .context("Project path must be UTF-8")?;
    if project.decision(&config::settings(store)?).is_some() {
        return Ok(true);
    }
    let _questions = Questions;
    let decision = dialog::select(
        "Do you trust the files in this folder?",
        &format!(
            "{folder:?}\nBash runs with your permissions either way. Coder has no sandbox. Use a container for untrusted code."
        ),
        options([
            ("yes", "Yes, load AGENTS.md and project skills"),
            ("no", "No, leave project instructions and skills out"),
        ]),
        false,
    );
    let Some(choice) = decision else {
        return Ok(false);
    };
    crate::project::set_trust(store, choice == "yes")?;
    Ok(true)
}

fn choose(missing: bool) -> Option<String> {
    let choice = dialog::select(
        if missing { "Set up Coder" } else { "Sign in" },
        "Choose how to connect. Use /login to reopen this menu.",
        options([
            ("chatgpt", "Continue with ChatGPT"),
            ("codex", "Continue with ChatGPT (codex)"),
            ("openai", "Paste an OpenAI API key"),
            ("anthropic", "Paste an Anthropic API key"),
            ("other", "Another service"),
            ("copilot", "Continue with GitHub Copilot"),
            ("antigravity", "Continue with Google (Antigravity)"),
        ]),
        false,
    )?;
    if choice != "other" {
        return Some(choice);
    }
    let mut rows = SERVICES
        .as_object()?
        .iter()
        .filter(|(id, _)| !matches!(id.as_str(), "openai" | "anthropic"))
        .map(|(id, spec)| (id.clone(), field(spec, "label").unwrap_or(id).to_owned()))
        .collect::<Vec<_>>();
    rows.push(("gateway".into(), "A gateway or a local server".into()));
    dialog::select(
        "Which service?",
        "Type a name to filter services.",
        rows,
        true,
    )
}

pub(crate) struct SignIn {
    pub message: String,
    pub next: Option<(Route, Value)>,
}

impl SignIn {
    fn notice(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            next: None,
        }
    }
}

pub(crate) fn sign_in(
    store: &Store,
    route: &Route,
    requested: &str,
    empty: bool,
) -> Result<SignIn> {
    let _questions = Questions;
    let missing = transport::preflight(store, route).is_err();
    let selected;
    let service = if requested.is_empty() {
        let Some(choice) = choose(missing) else {
            return Ok(SignIn::notice(if missing {
                "Use /login when you're ready to sign in."
            } else {
                "Sign-in canceled."
            }));
        };
        selected = choice;
        selected.as_str()
    } else {
        requested
    };
    let signed_in = |message: String, preset: &Value| -> Result<SignIn> {
        let settings = config::settings(store)?;
        let mut next = Route::new(&Cli::default(), &settings)?;
        // A successful login must not silently select a different profile, even
        // if another process changed the home default while the dialog was open.
        ensure!(
            config::same_connection(&settings, preset),
            "The default connection changed. Use /provider to choose one."
        );
        if service == "openai" && transport::uses_plan(store, &next) {
            next.mode = "api_key".into();
        }
        destination(store, route, next, settings, empty, message, None)
    };
    match service {
        "antigravity" => {
            crate::antigravity::command()?;
            terminal::login(service, store)
                .context("Google sign-in did not complete. Retry /login antigravity.")?;
            return Ok(SignIn::notice(
                "Google sign-in completed. Choose Antigravity in /model. Coder defaults are unchanged.",
            ));
        }
        "gateway" => {
            return Ok(SignIn::notice(format!(
                "Set api_base and provider in {} or configure gateway for multiple APIs. Save an optional key with coder login --key-env NAME.",
                store.0.join("config.json").display()
            )));
        }
        "codex" => {
            if !crate::auth::codex::link_existing(store)? {
                terminal::login(service, store)?;
            }
            return signed_in(
                "Linked ChatGPT (codex) for new sessions.".into(),
                &json!({"provider":config::RESPONSES,"api_base":crate::auth::codex::BASE,"auth":"codex"}),
            );
        }
        "chatgpt" | "copilot" => {
            if service == "copilot"
                && dialog::select(
                    "Keep the GitHub sign-in in a file?",
                    "The Copilot SDK stores credentials in a local file outside your keychain.",
                    options([
                        ("yes", "Continue to the GitHub device code"),
                        ("no", "Cancel"),
                    ]),
                    false,
                )
                .as_deref()
                    != Some("yes")
            {
                return Ok(SignIn::notice("Copilot sign-in canceled."));
            }
            terminal::login(service, store)?;
            let preset = if service == "chatgpt" {
                let cfg = json!({"provider":config::RESPONSES});
                if !config::same_connection(&config::settings(store)?, &cfg) {
                    config::switch_profile(store, &cfg, "OpenAI", None)?;
                }
                cfg
            } else {
                json!({"provider":"copilot"})
            };
            return signed_in(format!("Signed in with {service}."), &preset);
        }
        _ => {}
    }
    let spec = SERVICES
        .get(service)
        .context("Unknown service. Use /login to see available services.")?;
    let label = field(spec, "label").context("Missing service name")?;
    let args = Login {
        service: service.into(),
        ..Login::default()
    };
    if spec["auth"] == "google" {
        let preset = sdk::vertex(store, &args)?;
        return signed_in(format!("New sessions use {label}."), &preset);
    }
    let name = field(spec, "api_key_env").context("Missing key name")?;
    let preset = config::preset(&args)?;
    let Some(key) = dialog::password(&format!("{label} API key")) else {
        return Ok(SignIn::notice("No key given. Nothing was saved."));
    };
    let data = store.load()?;
    let others = data.signed_in()
        || data.codex_link().is_some()
        || config::names().any(|n| data.key(n).is_some())
        || sdk::ready(store);
    store.set_key(name, Some(key))?;
    let mut message = format!(
        "{label} API key saved in {}.",
        store.0.join("auth.json").display()
    );
    if env::var(name).is_ok_and(|s| !s.is_empty()) {
        message.push_str(&format!(" The environment variable {name} takes priority."));
    }
    let settings = config::settings(store)?;
    let deployment = field(&preset, "model").filter(|_| spec["deployment"] == true);
    if !config::same_connection(&settings, &preset)
        || deployment.is_some_and(|model| settings["model"] != model)
    {
        if others && matches!(service, "openai" | "anthropic") {
            match dialog::select(
                &format!("Use {label} for new sessions?"),
                "Your key has been saved.",
                options([
                    ("yes", "Yes, change the default"),
                    ("no", "No, keep the current provider"),
                    ("here", "Use only in this conversation"),
                ]),
                false,
            )
            .as_deref()
            {
                Some("yes") => (),
                Some("here") => {
                    let mut next = Route::new(&Cli::default(), &preset)?;
                    if service == "openai" {
                        next.mode = "api_key".into();
                    }
                    return destination(store, route, next, preset, empty, message, None);
                }
                _ => return Ok(SignIn::notice(message)),
            }
        }
        config::switch_profile(store, &preset, label, deployment)?;
        message.push_str(&format!(" New sessions use {label}."));
    }
    signed_in(message, &preset)
}

/// Resolve a saved profile without carrying over launch overrides or changing defaults.
pub(crate) fn provider(store: &Store, route: &Route, empty: bool) -> Result<SignIn> {
    let _questions = Questions;
    let mut settings = config::settings(store)?;
    let mut choices = options([("", "Current default")]);
    for (id, profile) in settings["connections"].as_object().into_iter().flatten() {
        if !id.is_empty() && settings["active_connection"] != *id && profile["config"].is_object() {
            let name = field(profile, "name").unwrap_or(id);
            choices.push((id.clone(), terminal::clean(name)));
        }
    }
    if choices.len() > 1 {
        let Some(id) = dialog::select(
            "Use which connection?",
            "Only this conversation will change.",
            choices,
            true,
        ) else {
            return Ok(SignIn::notice("Connection unchanged."));
        };
        if !id.is_empty() {
            settings = settings["connections"][&id]["config"].clone();
            settings["active_connection"] = json!(id);
        }
    }
    let next = Route::new(&Cli::default(), &settings)?;
    destination(store, route, next, settings, empty, String::new(), None)
}

fn destination(
    store: &Store,
    route: &Route,
    mut next: Route,
    settings: Value,
    empty: bool,
    mut message: String,
    model_target: Option<&str>,
) -> Result<SignIn> {
    transport::check_credentials(store, &next)?;
    if model_target.is_none() && route.permits_refresh(&next) {
        // Rotating a key on this connection preserves the session's model.
        if message.is_empty() {
            message.push_str("Already using this connection.");
        }
        return Ok(SignIn::notice(message));
    }
    crate::catalog::fit(store, &mut next);
    if !empty {
        let label = model_target
            .map(str::to_owned)
            .unwrap_or_else(|| transport::credential_label(store, &next));
        let choice = dialog::select(
            "Switch this conversation?",
            &format!(
                "{} ({}) · {label}\nFuture requests will share earlier messages and tool output with this provider.\nPrivate reasoning and provider-only records will be omitted.",
                next.model, next.provider
            ),
            options([
                ("keep", "Keep the current connection"),
                ("switch", "Switch and keep history"),
            ]),
            false,
        );
        if choice.as_deref() != Some("switch") {
            message.push_str(" Connection unchanged.");
            return Ok(SignIn::notice(message));
        }
    }
    message.push_str(&format!(
        " This session now uses {} ({}).",
        next.model, next.provider
    ));
    Ok(SignIn {
        message,
        next: Some((next, settings)),
    })
}

pub(crate) fn sign_out(store: &Store, api: &OpenAi, route: &Route, service: &str) -> Result<()> {
    let _questions = Questions;
    let data = store.load()?;
    let mut entries = Vec::new();
    if crate::antigravity::linked(store) {
        entries.push((
            "antigravity".into(),
            "Google Antigravity · unlink Coder only".into(),
        ));
    }
    if data.has_local_tokens() {
        entries.push(("chatgpt".to_owned(), "ChatGPT sign-in".to_owned()));
    }
    for name in data.saved_names() {
        let label = SERVICES
            .as_object()
            .into_iter()
            .flat_map(|m| m.values())
            .find(|v| v["api_key_env"] == name)
            .and_then(|v| field(v, "label"))
            .unwrap_or(name);
        entries.push((format!("key:{name}"), format!("{label} API key")));
    }
    if store.read("copilot-status.json", serde_json::Value::Null)?["authenticated"] == true {
        entries.push(("copilot".into(), "GitHub Copilot sign-in".into()));
    }
    if data.codex_link().is_some() {
        entries.push((
            "codex".into(),
            "ChatGPT (codex) · disconnect Coder only".into(),
        ));
    }
    let id = match service {
        "chatgpt" | "copilot" | "codex" | "antigravity" => service.to_string(),
        "" => match entries.as_slice() {
            [] => {
                ui_println!("No saved credentials to remove.");
                return Ok(());
            }
            [(id, _)] => id.clone(),
            _ => {
                let Some(id) = dialog::select(
                    "Remove which credential?",
                    "Environment variables remain unchanged.",
                    entries.clone(),
                    false,
                ) else {
                    return Ok(());
                };
                id
            }
        },
        _ => {
            let name = field(&SERVICES[service], "api_key_env").context("Unknown saved service")?;
            format!("key:{name}")
        }
    };
    if let Some(name) = id.strip_prefix("key:") {
        let label = entries
            .iter()
            .find(|(key, _)| key == &id)
            .map(|(_, label)| label.as_str())
            .unwrap_or(name);
        ensure!(store.set_key(name, None)?, "No saved {label}.");
        ui_println!("Removed the saved {label}.");
    } else {
        crate::logout(store, api, &id, None)?;
    }
    if transport::preflight(store, route).is_err() {
        ui_println!("Use /login to sign in before sending another message.");
    }
    Ok(())
}
