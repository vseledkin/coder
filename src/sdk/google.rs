//! Discover Google Cloud credentials and refresh Vertex AI access tokens.

// Rust guideline compliant 2026-08-12

use crate::control::Control;
use crate::{
    Login,
    auth::{Store, field},
    config,
};
use anyhow::{Context, Result, ensure};
use std::{env, path::PathBuf};

const INSTALL: &str = "Enable Vertex AI with cargo build --features vertex.";
const LOGIN: &str = "Not signed in to Google Cloud. Run `gcloud auth application-default login`.";

pub(crate) fn vertex(store: &Store, args: &Login) -> Result<serde_json::Value> {
    ensure!(cfg!(feature = "vertex"), INSTALL);
    let preset = config::preset(args)?;
    let label = field(&config::SERVICES[&args.service], "label").context("Unknown service")?;
    let project = field(&preset, "api_base")
        .and_then(|base| base.split_once("/projects/"))
        .and_then(|(_, path)| path.split('/').next())
        .context("Missing Google Cloud project ID")?
        .to_owned();
    config::switch_profile(store, &preset, label, None)?;
    ui_println!("New sessions use {label} in the project {project}.");
    if let Err(error) = google_ready() {
        ui_eprintln!("{error}");
    }
    Ok(preset)
}

fn named_file() -> Option<PathBuf> {
    let path = env::var_os("GOOGLE_APPLICATION_CREDENTIALS")
        .filter(|p| !p.is_empty())
        .map(PathBuf::from)?;
    if let Ok(relative) = path.strip_prefix("~")
        && let Some(home) = env::home_dir()
    {
        return Some(home.join(relative));
    }
    Some(path)
}

fn cloud_config() -> Option<PathBuf> {
    env::var_os("CLOUDSDK_CONFIG")
        .filter(|p| !p.is_empty())
        .map(PathBuf::from)
}

fn adc_path() -> Option<PathBuf> {
    named_file().or_else(|| {
        cloud_config()
            .or_else(|| env::home_dir().map(|p| p.join(".config/gcloud")))
            .map(|p| p.join("application_default_credentials.json"))
    })
}

/// Check only file availability. The first request verifies the sign-in.
pub(crate) fn google_ready() -> Result<()> {
    ensure!(cfg!(feature = "vertex"), INSTALL);
    if let Some(path) = named_file() {
        ensure!(
            path.is_file(),
            "GOOGLE_APPLICATION_CREDENTIALS names {}, which does not exist.",
            path.display()
        );
    } else {
        ensure!(adc_path().is_some_and(|path| path.is_file()), LOGIN);
    }
    Ok(())
}

#[derive(Default, Clone)]
pub(crate) struct Google {
    #[cfg(feature = "vertex")]
    session: std::sync::Arc<std::sync::Mutex<Option<Refresh>>>,
}

// The Google SDK starts a refresh task on the runtime that builds the credentials.
// Both must live across prompts, including when a transport is replaced.
#[cfg(feature = "vertex")]
struct Refresh {
    credentials: google_cloud_auth::credentials::AccessTokenCredentials,
    runtime: tokio::runtime::Runtime,
}

#[cfg(feature = "vertex")]
impl Refresh {
    fn start() -> Result<Self> {
        let runtime = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()?;
        let credentials = runtime.block_on(async { credentials() })?;
        Ok(Self {
            credentials,
            runtime,
        })
    }
}

#[cfg(feature = "vertex")]
fn credentials() -> Result<google_cloud_auth::credentials::AccessTokenCredentials> {
    use google_cloud_auth::credentials as adc;
    const SCOPE: [&str; 1] = ["https://www.googleapis.com/auth/cloud-platform"];
    // Prefer the SDK's ADC search, including machine credentials in unattended tasks.
    // The Rust SDK does not expand ~ or consult CLOUDSDK_CONFIG.
    let custom = match env::var_os("GOOGLE_APPLICATION_CREDENTIALS") {
        Some(path) if !path.is_empty() && !std::path::Path::new(&path).starts_with("~") => None,
        None if cloud_config().is_none() => None,
        _ => adc_path(),
    };
    let result = if let Some(path) = custom {
        let data: serde_json::Value =
            serde_json::from_slice(&std::fs::read(path).context(LOGIN)?).context(LOGIN)?;
        match field(&data, "type") {
            Some("authorized_user") => adc::user_account::Builder::new(data)
                .with_scopes(SCOPE)
                .build_access_token_credentials(),
            Some("external_account") => adc::external_account::Builder::new(data)
                .with_scopes(SCOPE)
                .build_access_token_credentials(),
            Some("external_account_authorized_user") => {
                adc::external_account_authorized_user::Builder::new(data)
                    .build_access_token_credentials()
            }
            Some("impersonated_service_account") => adc::impersonated::Builder::new(data)
                .with_scopes(SCOPE)
                .build_access_token_credentials(),
            Some("service_account") => adc::service_account::Builder::new(data)
                .with_access_specifier(adc::service_account::AccessSpecifier::from_scopes(SCOPE))
                .build_access_token_credentials(),
            _ => anyhow::bail!(LOGIN),
        }
    } else {
        adc::Builder::default()
            .with_scopes(SCOPE)
            .build_access_token_credentials()
    };
    result.map_err(|_| anyhow::anyhow!(LOGIN))
}

impl Google {
    #[cfg(feature = "vertex")]
    pub(crate) fn token(&self, force: bool, control: Option<&Control>) -> Result<String> {
        let mut slot = self.session.lock().map_err(|_| anyhow::anyhow!(LOGIN))?;
        // A timed-out refresh can still be blocked inside the SDK. Keep the
        // credentials only on success so a retry starts a new exchange.
        let session = match slot.take() {
            Some(cached) if !force => cached,
            _ => Refresh::start()?,
        };
        let result = session
            .runtime
            .block_on(Control::cancellable(control, async {
                let idle = control.map_or(std::time::Duration::from_secs(300), |c| c.idle);
                tokio::time::timeout(idle, session.credentials.access_token())
                    .await
                    .map_err(|_| crate::transport::google_unavailable())
            }))?;
        match result {
            Ok(token) => {
                *slot = Some(session);
                Ok(token.token)
            }
            Err(e) if e.is_transient() => Err(crate::transport::google_unavailable()),
            Err(_) => anyhow::bail!(
                "Could not refresh the Google Cloud sign-in. Run gcloud auth application-default login."
            ),
        }
    }

    #[cfg(not(feature = "vertex"))]
    pub(crate) fn token(&self, _force: bool, _control: Option<&Control>) -> Result<String> {
        anyhow::bail!(INSTALL)
    }
}
