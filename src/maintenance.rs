//! Offline diagnostics, local maintenance, and an isolated provider connectivity check.

// Rust guideline compliant 2026-08-12

mod retention;

use crate::{
    Cli, agent,
    auth::{Store, field},
    config::{self, Route},
    control::Control,
    history::Record,
    oauth::OpenAi,
    session::{OpenMode, Session},
    transport,
};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    collections::HashSet,
    env, fs,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
    process::Command,
};

fn children(path: &Path) -> Result<Vec<PathBuf>> {
    if path.is_symlink() || !path.is_dir() {
        return Ok(Vec::new());
    }
    let mut paths = fs::read_dir(path)?
        .map(|e| e.map(|e| e.path()))
        .collect::<std::io::Result<Vec<_>>>()?;
    paths.sort();
    Ok(paths)
}
fn size(path: &Path) -> Result<u64> {
    if path.is_symlink() {
        return Ok(0);
    }
    if path.is_file() {
        return Ok(path.metadata()?.len());
    }
    let mut total = 0;
    for child in children(path)? {
        total += size(&child)?;
    }
    Ok(total)
}

pub(crate) fn doctor(store: &Store, settings: &Value, cli: &Cli) -> Result<()> {
    ui_println!(
        "Coder {} doctor · {}",
        env!("CARGO_PKG_VERSION"),
        env::consts::OS
    );
    let path = env::var_os("PATH").unwrap_or_default();
    let available = |name: &str| {
        env::split_paths(&path).any(|p| {
            p.join(name)
                .metadata()
                .is_ok_and(|m| m.is_file() && m.permissions().mode() & 0o111 != 0)
        })
    };
    for name in ["git", "bash", "node", "osascript", "wl-paste", "xclip"] {
        ui_println!(
            "{name} · {}",
            if available(name) { "found" } else { "missing" }
        );
    }
    ui_println!(
        "Editor · {}",
        if env::var_os("VISUAL")
            .or_else(|| env::var_os("EDITOR"))
            .is_some()
        {
            "configured"
        } else {
            "unset"
        }
    );
    let proxies = ["HTTP_PROXY", "HTTPS_PROXY", "ALL_PROXY", "NO_PROXY"]
        .into_iter()
        .flat_map(|key| [key.to_owned(), key.to_ascii_lowercase()])
        .filter_map(|k| {
            let value = env::var(&k).ok().filter(|v| !v.trim().is_empty())?;
            let value = if let Some((before, host)) = value.rsplit_once('@') {
                let scheme = before.split_once("://").map(|(s, _)| s).filter(|s| {
                    s.bytes()
                        .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'+' | b'-' | b'.'))
                });
                format!(
                    "{}***@{host}",
                    scheme.map_or_else(String::new, |s| format!("{s}://"))
                )
            } else {
                value
            };
            Some(format!("{k}={}", crate::terminal::clean(&value)))
        })
        .collect::<Vec<_>>();
    ui_println!(
        "Proxy · {}",
        if proxies.is_empty() {
            "none".into()
        } else {
            proxies.join(", ")
        }
    );
    let route = Route::new(cli, settings)?;
    let credentials = transport::check_credentials(store, &route);
    ui_println!(
        "Credentials · {}",
        if credentials.is_ok() {
            "configured"
        } else {
            "missing or invalid"
        }
    );
    let mut ok = available("bash") && credentials.is_ok();
    for name in ["auth.json", "web.json"] {
        let path = store.0.join(name);
        if path.try_exists()? {
            let mode = path.metadata()?.permissions().mode() & 0o777;
            let private = mode & 0o077 == 0 && !path.is_symlink();
            ok &= private;
            ui_println!(
                "{name} · {mode:o} · {}",
                if private {
                    "private"
                } else {
                    "check permissions"
                }
            );
        }
    }
    ui_println!("Local disk usage");
    let mut total = 0;
    for name in ["sessions", "trash", "snapshots", "trace", "web.log"] {
        let bytes = size(&store.0.join(name))?;
        ui_println!("{name} · {bytes} bytes");
        total += bytes;
    }
    if total > 1_000_000_000 {
        ui_println!("{total} bytes in use. Run `coder gc --dry-run` to preview cleanup.");
    }
    ensure!(ok, "Review the checks above");
    Ok(())
}

fn old(path: &Path, days: f64) -> bool {
    !path.is_symlink()
        && path
            .metadata()
            .and_then(|m| m.modified())
            .ok()
            .and_then(|t| t.elapsed().ok())
            .is_some_and(|d| d.as_secs_f64() > days * 86400.)
}

// An unreadable or linked timestamp is not evidence that a session is old.
fn expired(entry: &Path, marker: &Path, days: f64) -> bool {
    match fs::symlink_metadata(marker) {
        Ok(meta) => meta.is_file() && old(marker, days),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => old(entry, days),
        Err(_) => false,
    }
}

pub(crate) fn gc(store: &Store, days: f64, dry: bool) -> Result<()> {
    ensure!(
        days.is_finite() && days >= 0.,
        "Set a nonnegative day count"
    );
    let home = &store.0;
    let sessions = home.join("sessions");
    // A missing root is normal. A damaged or inaccessible one is not evidence
    // that every trace belongs to an orphaned session.
    for name in ["sessions", "trash"] {
        match fs::symlink_metadata(home.join(name)) {
            Ok(meta) => ensure!(meta.is_dir(), "Invalid {name} directory"),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
            Err(e) => return Err(e.into()),
        }
    }
    let mut keep = HashSet::new();
    let mut freed = 0;
    let mut remove = |path: &Path| -> Result<()> {
        let bytes = size(path)?;
        if !dry {
            if path.is_dir() && !path.is_symlink() {
                fs::remove_dir_all(path)?;
            } else {
                fs::remove_file(path)?;
            }
        }
        ui_println!(
            "{} {} ({bytes} bytes)",
            if dry { "would remove" } else { "removed" },
            path.strip_prefix(home)?.display()
        );
        freed += bytes;
        Ok(())
    };
    for entry in children(&home.join("trash"))? {
        if !entry.is_symlink() {
            if entry.is_file() && old(&entry, days) {
                remove(&entry)?;
                continue;
            }
            let state = entry.join(".state");
            if entry.is_dir()
                && !state.is_symlink()
                && let Ok(_guard) = retention::guard(&state.join("session.lock"), false)
                && expired(&entry, &entry.join(".trashed-at"), days)
            {
                remove(&entry)?;
                continue;
            }
        }
        if let Some(name) = entry.file_name().and_then(|v| v.to_str()) {
            keep.insert(name.to_owned());
            if let Some((id, ts)) = name.rsplit_once('-')
                && ts.len() == 10
                && ts.bytes().all(|c| c.is_ascii_digit())
            {
                keep.insert(id.into());
            }
        }
    }
    for entry in children(&sessions)? {
        if let Some(id) = entry.file_name().and_then(|v| v.to_str()) {
            keep.insert(id.to_string());
        }
        if entry.is_symlink()
            || !entry.is_dir()
            || entry.join("log").is_symlink()
            || entry.join(".state").is_symlink()
        {
            continue;
        }
        let meta = entry.join(".state/meta.json");
        let out = entry.join("log/outputs");
        if !expired(&entry, &meta, days) || children(&out)?.is_empty() {
            continue;
        }
        let state = entry.join(".state");
        if !dry && !state.try_exists()? && fs::create_dir(&state).is_err() {
            continue;
        }
        if let Ok(_guard) = retention::guard(&state.join("session.lock"), !dry)
            // A turn may have finished between the age check and the lock.
            && !meta.is_symlink() && (!meta.try_exists()? || old(&meta, days))
        {
            remove(&out)?;
        }
    }
    for entry in children(&home.join("trace"))? {
        if !entry.is_symlink()
            && entry.is_dir()
            && entry
                .file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|id| !keep.contains(id) && !sessions.join(id).exists())
        {
            remove(&entry)?;
        }
    }
    for repo in children(&home.join("snapshots"))? {
        if repo.is_symlink() || !repo.is_dir() {
            continue;
        }
        let file = repo.join("workdir");
        let stale = || {
            file.is_file()
                && !file.is_symlink()
                && fs::read_to_string(&file).is_ok_and(|work| retention::missing_workdir(&work))
        };
        // Creating a legacy repository's first lock changes its timestamp.
        let candidate = old(&repo, days) && stale();
        let maintain = !dry && repo.join("HEAD").is_file();
        if !candidate && !maintain {
            continue;
        }
        let lock = repo.join("freehand.lock");
        let had_lock = lock.exists();
        let Ok(_guard) = retention::guard(&lock, !dry) else {
            continue;
        };
        if candidate && (!had_lock || old(&repo, days)) && stale() {
            remove(&repo)?;
        } else if maintain {
            crate::snapshots::maintain(&repo);
        }
    }
    for item in children(home)? {
        if item.is_file()
            && !item.is_symlink()
            && item
                .file_name()
                .is_some_and(|v| v.to_string_lossy().starts_with("web.log."))
        {
            remove(&item)?;
        }
    }
    ui_println!(
        "{} {freed} bytes.",
        if dry { "Would free" } else { "Freed" }
    );
    Ok(())
}

pub(crate) fn update() -> Result<()> {
    let exe = env::current_exe()?;
    let root = exe
        .parent()
        .and_then(Path::parent)
        .context("Missing executable directory")?;
    let manifest = root.join(".crates2.json");
    // A copied executable can share a grandparent with a Cargo installation.
    // Only the installed binary may rebuild that checkout.
    if exe == root.join("bin/coder") && manifest.is_file() {
        let db: Value = serde_json::from_slice(&fs::read(manifest)?)?;
        if let Some(source) = db["installs"]
            .as_object()
            .and_then(|m| {
                m.iter().find_map(|(name, entry)| {
                    let installed = entry.get("bins").is_none_or(|bins| {
                        bins.as_array()
                            .is_some_and(|v| v.iter().any(|bin| bin == "coder"))
                    });
                    (installed && name.starts_with("coder ") && name.contains("(path+file:"))
                        .then_some(name)
                })
            })
            .and_then(|name| name.split_once("(path+"))
            .and_then(|(_, s)| s.strip_suffix(')'))
            .and_then(|s| reqwest::Url::parse(s).ok())
            .and_then(|url| url.to_file_path().ok())
        {
            ensure!(
                source.join("Cargo.toml").is_file(),
                "Source checkout missing at {}",
                source.display()
            );
            ui_println!("Rebuilding Coder from {}", source.display());
            let status = Command::new("cargo")
                .args(["install", "--locked", "--path"])
                .arg(&source)
                .arg("--root")
                .arg(root)
                .status()?;
            ensure!(status.success(), "Cargo installation failed");
            return Ok(());
        }
    }
    ui_println!(
        "Coder {} runs from a source build. Refresh the checkout and run make install.",
        env!("CARGO_PKG_VERSION")
    );
    Ok(())
}

#[derive(clap::Args)]
pub(crate) struct Check {
    #[arg(value_parser = check_service)]
    service: Option<String>,
    #[arg(long, value_parser = [config::RESPONSES, config::CHAT, config::ANTHROPIC, "copilot"])]
    provider: Option<String>,
    #[arg(long)]
    api_base: Option<String>,
    #[arg(long)]
    api_key_env: Option<String>,
    #[arg(long)]
    model: Option<String>,
    #[arg(long, value_parser = ["low", "medium", "high"], help = "Reasoning effort (default low)")]
    effort: Option<String>,
}

fn check_service(name: &str) -> Result<String, String> {
    config::SERVICES[name]
        .is_object()
        .then(|| name.to_owned())
        .ok_or_else(|| format!("Unknown service {name}"))
}

pub(crate) const CHECK_COMMAND: &str = "echo freehand-check && cat check_token.txt";

pub(crate) fn check(
    mut cli: Cli,
    store: &Store,
    settings: &Value,
    oauth: &OpenAi,
    args: Check,
) -> Result<()> {
    cli.model = args.model.or(cli.model);
    cli.provider = args.provider.or(cli.provider);
    cli.api_base = args.api_base.or(cli.api_base);
    cli.api_key_env = args.api_key_env.or(cli.api_key_env);
    if cli.api_key_env.is_some() && cli.auth.is_none() {
        cli.auth = Some("api_key".into());
    }
    // Resolve both positions of --api-base before validating template fields.
    // Route::new clears inherited credentials when the address changes.
    let cfg = match args.service {
        Some(ref service) if config::checks_saved_deployment(service, &cli, settings)? => {
            settings.clone()
        }
        Some(service) if cli.api_base.is_none() => config::resolve_preset(
            &crate::Login {
                service,
                ..Default::default()
            },
            |_, default| Ok(default.to_owned()),
        )
        .context("Pass the service address with --api-base")?,
        Some(service) => config::SERVICES[service].clone(),
        None => settings.clone(),
    };
    let effort = args.effort.or(cli.effort).unwrap_or_else(|| "low".into());
    ensure!(
        matches!(effort.as_str(), "low" | "medium" | "high"),
        "check accepts low, medium or high effort"
    );
    cli.effort = Some(effort);
    cli.prompt = Some(format!(
        "Call the bash tool with exactly this command and reply with its output: {CHECK_COMMAND}"
    ));
    cli.allow_bash = true;
    cli.timeout_s = Some(90);
    let mut route = Route::new(&cli, &cfg)?;
    transport::check_credentials(store, &route)?;
    if cli.api_key_env.is_some() && route.mode == "api_key" {
        ensure!(
            transport::key_in_use(store, &route).is_some(),
            "Missing the key named by --api-key-env"
        );
    }
    let plan = transport::uses_plan(store, &route);
    if let Ok(url) = reqwest::Url::parse(&route.base) {
        ui_println!(
            "Checking {} at {}",
            route.provider,
            url.origin().ascii_serialization()
        );
    }
    match agent::discover_models(store, &route, oauth) {
        Ok(models) => {
            ensure!(!models.is_empty(), "No visible models");
            ui_println!("{} models listed", models.len());
            if plan && cli.model.is_none() {
                route.model = models
                    .iter()
                    .find(|(id, _)| id == "gpt-6.1-sol")
                    .unwrap_or(&models[0])
                    .0
                    .clone();
            } else if route.model.is_empty() {
                route.model = models[0].0.clone();
            }
        }
        Err(_) if plan => anyhow::bail!("ChatGPT model listing failed"),
        Err(_) => ui_println!("Model listing unavailable. Trying the configured model."),
    }
    ensure!(
        !route.model.trim().is_empty(),
        "Pass --model MODEL when no model is configured or listed"
    );
    let temp = tempfile::tempdir()?;
    let scratch = Store(temp.path().canonicalize()?);
    let work = scratch.0.join("work");
    fs::create_dir(&work)?;
    fs::write(work.join("check_token.txt"), "ok\n")?;
    let mut record = Record::new(&route, true, work.clone(), "Check")?;
    record.cwd = work.clone();
    let mut local = json!({"mid_turn_steering":false,"request_max_retries":0,"stream_max_retries":0,"unbounded_connection_retries":false});
    // Exercise the configured deployment and model options without forwarding
    // them to an unrelated endpoint or enabling hooks in the scratch session.
    if !plan && route.matches_connection(&cfg) {
        for key in [
            "provider",
            "gateway",
            "accounts",
            "model_options",
            "max_output_tokens",
            "request_extra",
            "send_reasoning",
            "service_tier",
            "prompt_cache_key",
            "parallel_tool_calls",
        ] {
            if let Some(value) = cfg.get(key) {
                local[key] = value.clone();
            }
        }
    }
    let mut session = Session::open(&scratch, &local, record, OpenMode::New, false)?;
    let mut control = Control::new(&cli)?;
    control.configure(&cli, &local)?;
    control.check_dir = Some(work);
    control.begin();
    session.user(
        &scratch,
        &local,
        &route,
        cli.prompt.as_deref().context("Missing check task")?,
        None,
        crate::session::Delivery::Turn,
    )?;
    let answer = agent::run(store, &local, &route, oauth, &mut session, 6, &control)?;
    ui_println!("Streaming · {} events", control.check_stream.get());
    if route.provider != "copilot" && route.mode != "google" {
        ensure!(
            control.check_stream.get() > 0,
            "Provider did not stream any events"
        );
    }
    ensure!(
        session.meter.meta()["model_calls"].as_u64().unwrap_or(0) >= 2
            && control.check_tool.get()
            && !answer.is_empty(),
        "Provider did not complete the tool round trip"
    );
    if plan {
        ensure!(
            session.items.iter().any(|item| item["role"] == "developer"),
            "Missing developer status message"
        );
        let http = transport::Transport::new(store, &route, oauth, Some(&control))?;
        check_reasoning(&http)?;
        ui_println!("Encrypted reasoning and developer status messages accepted.");
    }
    ui_println!(
        "{} · Bash tool round trip passed · {}",
        route.model,
        session.meter.line()
    );
    Ok(())
}

/// Verify that a plan accepts its own encrypted reasoning on a follow-up request.
fn check_reasoning(http: &transport::Transport<'_>) -> Result<()> {
    let user = |text| crate::session::message(config::RESPONSES, "user", text);
    let ask = |items: &[Value]| {
        let body = json!({"model":http.deployment,"instructions":"You are a careful assistant.",
            "store":false,"stream":true,"reasoning":{"effort":"high"},
            "include":["reasoning.encrypted_content"],"input":items});
        http.request("/responses", Some(&body), None)
    };
    let mut items = vec![user(
        "A train arrives at 14:12. After 38 minutes, the next leg takes 2 hours 55 minutes. What time does the trip end? Give the time only.",
    )];
    let first = ask(&items)?;
    let output = first["output"]
        .as_array()
        .context("Missing diagnostic response")?;
    for item in output
        .iter()
        .filter(|i| i["type"] == "reasoning" && field(i, "encrypted_content").is_some())
    {
        let mut kept = item.clone();
        if let Some(fields) = kept.as_object_mut() {
            fields.retain(|k, _| {
                matches!(k.as_str(), "type" | "id" | "summary" | "encrypted_content")
            });
        }
        items.push(kept);
    }
    ensure!(items.len() > 1, "No encrypted reasoning item returned");
    for item in output.iter().filter(|i| i["type"] == "message") {
        items.push(json!({"type":"message","role":"assistant","content":item["content"]}));
    }
    items.push(user("Add 1 hour and 5 minutes. Give the time only."));
    ensure!(
        ask(&items)?["status"] == "completed",
        "Encrypted reasoning check failed"
    );
    Ok(())
}
