//! Route credentials to the selected provider and read complete HTTP responses.

// Rust guideline compliant 2026-08-12

mod failure;
mod faults;
pub(crate) use failure::clean as safe_message;
mod live;
mod proxy;
mod retry;
use crate::control::Control;
use crate::{
    auth::{Store, codex, field},
    config::{ANTHROPIC, RESPONSES, Route},
    oauth::OpenAi,
    sdk,
};
use anyhow::{Context, Result, bail, ensure};
use reqwest::{Client, StatusCode};
use retry::{Cause, Recovery, Retry, interrupted};
use serde_json::Value;
use serde_json::json;
use std::{cell::RefCell, time::Duration};

/// Failed session exchange: one HTTP receipt or a socket's ordered reports.
/// Never retain retry/repair causes or format untrusted usage in diagnostics.
pub(crate) struct Reported {
    pub(crate) reports: Vec<Value>,
    pub(crate) plan_limit: bool,
    pub(crate) refusal: Option<crate::agent::Refusal>,
    status: Option<u16>,
}

impl std::fmt::Display for Reported {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.status {
            Some(status) => write!(
                f,
                "Model request failed with reported usage (HTTP {status})"
            ),
            None => f.write_str("Model stream stopped with reported usage"),
        }
    }
}

impl std::fmt::Debug for Reported {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Display::fmt(self, f)
    }
}

impl std::error::Error for Reported {}

/// One actual POST only. A validated success discards this fallback.
#[derive(Default)]
struct Capture {
    chat: bool,
    enabled: bool,
    status: u16,
    usage: Option<Value>,
}

impl Capture {
    fn note(&mut self, envelope: &Value) {
        let trailer = self.chat && envelope["choices"].as_array().is_some_and(Vec::is_empty);
        if !self.enabled || (self.usage.is_some() && !trailer) {
            return;
        }
        // Do not mistake quota/configuration usage or echoed input for a bill.
        // Leave validation of partial counts and cache splits to the meter.
        // The Responses object owns the bill; use an outer gateway
        // report only if the inner object has no recognized usage.
        if let Some(usage) = [&envelope["response"]["usage"], &envelope["usage"]]
            .into_iter()
            .find(|u| {
                [
                    "input_tokens",
                    "prompt_tokens",
                    "output_tokens",
                    "completion_tokens",
                    "total_tokens",
                    "cache_read_input_tokens",
                    "cache_creation_input_tokens",
                    "prompt_cache_hit_tokens",
                ]
                .iter()
                .any(|k| u[*k].is_u64())
                    || crate::usage::Meter::reported_cost(u).is_some()
            })
        {
            self.usage = Some(usage.clone());
        }
    }

    fn failure(self, error: anyhow::Error) -> anyhow::Error {
        match self.usage {
            Some(usage) => Reported {
                reports: vec![usage],
                plan_limit: error.is::<PlanLimit>(),
                refusal: None,
                status: Some(self.status),
            }
            .into(),
            None => error,
        }
    }
}

/// Evidence for a summary, independent of whether its content is usable.
#[derive(Default)]
pub(crate) enum Submission {
    #[default]
    Unsent,
    Rejected,
    Uncertain,
    Reported(Value),
}

impl Submission {
    pub(crate) fn retryable(&self) -> bool {
        matches!(self, Self::Unsent | Self::Rejected)
    }

    pub(crate) fn failure(&mut self, status: Option<u16>, envelope: &Value) {
        // A gateway timeout or server error does not certify rejection.
        if matches!(
            status,
            Some(400 | 401 | 403 | 404 | 405 | 413 | 415 | 422 | 429)
        ) {
            *self = Self::Rejected;
        }
        self.evidence(envelope);
    }

    fn evidence(&mut self, envelope: &Value) {
        if let Some(usage) = [&envelope["usage"], &envelope["response"]["usage"]]
            .into_iter()
            .find(|u| u.as_object().is_some_and(|m| !m.is_empty()))
        {
            *self = Self::Reported(usage.clone());
        }
    }
}

/// A request validation failure that can be retried after reverting an edit.
#[derive(Debug)]
pub struct InvalidInput(pub StatusCode);

impl std::fmt::Display for InvalidInput {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Provider rejected input (HTTP {})", self.0)
    }
}

impl std::error::Error for InvalidInput {}

#[derive(Debug)]
pub(crate) struct InvalidReasoning;

#[derive(Debug)]
pub(crate) struct PlanLimit;

impl std::fmt::Display for PlanLimit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Usage limit reached on your ChatGPT plan or its allocation for Coder. Manage usage at https://chatgpt.com/settings/usage")
    }
}

impl std::error::Error for PlanLimit {}

impl std::fmt::Display for InvalidReasoning {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Provider rejected prior reasoning")
    }
}
impl std::error::Error for InvalidReasoning {}
fn check_reasoning(error: &str) -> Result<()> {
    if error.contains("invalid_encrypted_content")
        || error.contains("encrypted content could not be verified")
        || (error.contains("thinking")
            && error.contains("signature")
            && [
                "invalid",
                "not valid",
                "does not match",
                "verification failed",
            ]
            .iter()
            .any(|s| error.contains(s)))
    {
        return Err(InvalidReasoning.into());
    }
    Ok(())
}

#[derive(Debug)]
pub struct InvalidImage(pub StatusCode);
impl std::fmt::Display for InvalidImage {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("The provider rejected image data")
    }
}
impl std::error::Error for InvalidImage {}
fn invalid_image(error: &str) -> bool {
    if let Some((_, detail)) = error.split_once("image data")
        && ["invalid", "valid image", "decode"]
            .iter()
            .any(|s| detail.contains(s))
    {
        return true;
    }
    [
        "invalid_image",
        "invalid image",
        "image parsing",
        "unsupported image",
        "image too large",
        "image exceeds",
        "image could not be processed",
        "could not process image",
        "image format is not supported",
        "image_url normalization",
        "invalid base64",
        "image data is invalid",
        "image data could not be decoded",
        "image data does not match",
        "failed to decode image",
        "image decode",
        "not a valid image",
        "unable to process image",
    ]
    .iter()
    .any(|s| error.contains(s))
        && error.contains("image")
}

#[derive(PartialEq)]
enum Credential {
    Plan(String),
    Codex(String),
    Google,
    Key(String),
    None,
}

pub fn preflight(store: &Store, route: &Route) -> Result<()> {
    if route.mode == "google" {
        return sdk::google_ready();
    }
    if route.provider == "copilot" {
        ensure!(sdk::ready(store), "Run coder login copilot.");
    } else if route.key.is_some()
        || route.mode == "codex"
        || route.own()
        || route.regional_service()?.is_some()
    {
        select(store, route)?;
    }
    Ok(())
}

pub(crate) fn key_in_use<'a>(store: &Store, route: &'a Route) -> Option<&'a str> {
    if route.provider != "copilot" && matches!(select(store, route), Ok(Credential::Key(_))) {
        return route.key.as_deref();
    }
    None
}

pub fn credential_label(store: &Store, route: &Route) -> String {
    credential_description(store, route).1
}

/// A concise billing method for the picker and the detailed credential source.
/// Resolve both from the same selection; a profile name is not an auth mode.
pub(crate) fn credential_description(store: &Store, route: &Route) -> (&'static str, String) {
    if route.provider == "copilot" {
        let label = if sdk::ready(store) {
            "GitHub Copilot"
        } else {
            "Not signed in"
        };
        return (label, label.to_owned());
    }
    let via = if route.own() {
        String::new()
    } else {
        reqwest::Url::parse(&route.base)
            .ok()
            .and_then(|url| {
                let host = url.host_str()?;
                Some(format!(
                    " via {host}{}",
                    url.port().map(|p| format!(":{p}")).unwrap_or_default()
                ))
            })
            .unwrap_or_default()
    };
    let method = match select(store, route) {
        Ok(Credential::Key(_)) => {
            if let Some(k) = route.key.as_deref() {
                let source = if std::env::var(k).is_ok_and(|s| !s.is_empty()) {
                    "in the environment"
                } else {
                    "saved"
                };
                return ("API key", format!("{k} {source}{via}"));
            }
            "API key"
        }
        Ok(Credential::Plan(_)) => "ChatGPT plan",
        Ok(Credential::Codex(_)) => "ChatGPT (codex)",
        Ok(Credential::Google) if sdk::google_ready().is_ok() => "Google Cloud",
        Ok(Credential::None) => "No API key",
        _ => "Not signed in",
    };
    (method, format!("{method}{via}"))
}

pub(crate) fn check_credentials(store: &Store, route: &Route) -> Result<()> {
    if route.provider == "copilot" {
        return preflight(store, route);
    }
    preflight(store, route)?;
    select(store, route).map(|_| ())
}

pub(crate) fn uses_plan(store: &Store, route: &Route) -> bool {
    matches!(
        select(store, route),
        Ok(Credential::Plan(_) | Credential::Codex(_))
    )
}

/// Partition discovery by the endpoint and the identity used to list models.
/// Only the digest is persisted. A gateway can serve multiple inference protocols.
pub(crate) fn model_scope(store: &Store, route: &Route) -> String {
    use sha2::{Digest, Sha256};
    let route = route.discovery();
    let mut digest = Sha256::new();
    digest.update(
        json!([
            route.provider,
            route.base,
            route.mode,
            route.key,
            route.gateway
        ])
        .to_string(),
    );
    match select(store, &route) {
        Ok(Credential::Plan(id)) => digest.update(format!("plan:{id}")),
        Ok(Credential::Codex(id)) => digest.update(format!("codex:{id}")),
        Ok(Credential::Key(key)) => {
            digest.update(b"key:");
            digest.update(key);
        }
        _ if route.provider == "copilot" => {
            let revision = std::fs::metadata(store.0.join("copilot-status.json"))
                .and_then(|m| m.modified())
                .ok();
            digest.update(format!("copilot:{revision:?}"));
        }
        _ => (),
    }
    crate::session::hex(&digest.finalize())
}

fn select(store: &Store, route: &Route) -> Result<Credential> {
    // Resumed sessions and the gateway discovery route can bypass Route::new.
    crate::config::check_address(&route.base)?;
    if route.mode == "codex" {
        ensure!(
            route.base == codex::BASE
                && route.provider == RESPONSES
                && route.gateway.is_null()
                && route.key.is_none(),
            "Codex credentials can only be used with the Codex Responses endpoint."
        );
        let link = store
            .load()?
            .codex_link()
            .context("Run coder login codex to link your ChatGPT session.")?
            .to_owned();
        return Ok(Credential::Codex(link));
    }
    if route.mode == "none" {
        return Ok(Credential::None);
    }
    if route.mode == "google" {
        return Ok(Credential::Google);
    }
    let data = store.load()?;
    let key = route.key.as_deref().and_then(|name| data.key(name));
    let named = route.key.as_deref().is_some_and(|k| k != "OPENAI_API_KEY") && key.is_some();
    if route.provider == RESPONSES
        && (route.mode == "chatgpt"
            || (route.mode == "auto" && route.own() && !named && data.signed_in()))
    {
        ensure!(
            data.signed_in(),
            "To sign in with ChatGPT, run `coder login`."
        );
        return Ok(Credential::Plan(data.active.context("Run coder login.")?));
    }
    ensure!(
        matches!(route.mode.as_str(), "auto" | "api_key"),
        "Invalid authentication mode for provider"
    );
    if let Some(key) = key {
        return Ok(Credential::Key(key));
    }
    if let Some(service) = route.regional_service()? {
        if let Some(name) = route.key.as_deref() {
            bail!("Missing {name}. Run coder login {service} or set {name}.");
        }
        let name = field(&crate::config::SERVICES[service], "api_key_env")
            .context("Missing service key name")?;
        bail!("No key selected for {service}. Pass --api-key-env {name} for this address.");
    }
    if route.provider == ANTHROPIC
        && let Some(name) = route.key.as_deref()
    {
        bail!("No Anthropic API key. Run coder login anthropic or set {name}.");
    }
    if !route.own()
        && let Some(name) = &route.key
    {
        bail!(
            "Missing {name}. Set {name}, run coder login --key-env {name}, or select another key with --api-key-env."
        );
    }
    if !route.own() {
        return Ok(Credential::None);
    }
    if route.provider == ANTHROPIC {
        let key = route.key.as_deref().unwrap_or("ANTHROPIC_API_KEY");
        bail!("No Anthropic API key. Run coder login anthropic or set {key}.");
    }
    bail!(
        "Not signed in. Run coder login for ChatGPT, coder login openai, or coder login anthropic. You can also set OPENAI_API_KEY."
    );
}

#[derive(Debug)]
pub struct Overflow;
impl std::fmt::Display for Overflow {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Provider context window exceeded")
    }
}
impl std::error::Error for Overflow {}

#[derive(Debug)]
struct UnsupportedStreamOptions;
impl std::fmt::Display for UnsupportedStreamOptions {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Provider rejected stream_options")
    }
}
impl std::error::Error for UnsupportedStreamOptions {}

#[cfg(feature = "vertex")]
pub(crate) fn google_unavailable() -> anyhow::Error {
    Retry::new(
        Cause::Network,
        "Could not reach Google Cloud to refresh the sign-in.",
    )
    .into()
}

fn notice_fallback(control: &Control) {
    let message = "WebSocket unavailable. Continuing over HTTP with follow-ups between steps.";
    ui_eprintln!("{message}");
    if let Some(sink) = &control.acp {
        sink.retry();
    }
    if control.json {
        ui_println!("{}", json!({"type":"transport_fallback","message":message}));
    }
}

/// Successful model time excludes retries and the waits between attempts.
#[derive(Default, Clone, Copy)]
pub(crate) struct Timing {
    pub auth: Option<&'static str>,
    pub latency_s: f64,
    pub throttle_waits: u64,
    pub throttle_wait_s: f64,
}

/// Each completed response is followed by the messages its continuation consumed.
type Continuations = std::cell::RefCell<Vec<(crate::agent::Turn, Vec<crate::terminal::Input>)>>;

pub struct Transport<'a> {
    pub(crate) timing: std::cell::Cell<Timing>,
    pub store: &'a Store,
    pub route: &'a Route,
    pub oauth: &'a OpenAi<'a>,
    pub control: Option<&'a Control>,
    /// Background requests share cancellation support, without turn retries or UI events.
    pub(crate) preview: Option<&'a Control>,
    pub summary_cap: Option<u64>,
    session_bound: bool,
    pub(crate) submission: RefCell<Submission>,
    pub output_cap: Option<u64>,
    pub service_tier: Option<String>,
    pub deployment: String,
    pub request_extra: Value,
    pub send_reasoning: Value,
    omit_stream_options: std::cell::Cell<bool>,
    pub steering: bool,
    pub stream: bool,
    pub cache_key: bool,
    pub session_id: uuid::Uuid,
    pub parallel_tools: bool,
    pub reasoning_summary: Option<String>,
    pub trace: Option<std::sync::Arc<crate::trace::Trace>>,
    pub continued: Continuations,
    client: Client,
    clients: sdk::Clients,
    runtime: tokio::runtime::Runtime,
}

impl<'a> Transport<'a> {
    pub fn new(
        store: &'a Store,
        route: &'a Route,
        oauth: &'a OpenAi,
        control: Option<&'a Control>,
    ) -> Result<Self> {
        let runtime = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()?;
        let client = proxy::http_client(&route.base)
            .redirect(reqwest::redirect::Policy::none())
            .user_agent(concat!("coder/", env!("CARGO_PKG_VERSION")))
            .http1_title_case_headers()
            .connect_timeout(Duration::from_secs(30))
            .build()?;
        Ok(Self {
            timing: Default::default(),
            store,
            route,
            oauth,
            control,
            preview: None,
            summary_cap: None,
            session_bound: false,
            submission: Default::default(),
            output_cap: None,
            service_tier: None,
            deployment: route.deployment(&Value::Null),
            request_extra: Value::Null,
            send_reasoning: Value::Null,
            omit_stream_options: std::cell::Cell::new(false),
            steering: false,
            stream: true,
            cache_key: true,
            session_id: uuid::Uuid::new_v4(),
            parallel_tools: true,
            reasoning_summary: None,
            trace: None,
            continued: Default::default(),
            client,
            runtime,
            clients: sdk::Clients::default(),
        })
    }

    pub fn configure_session(&mut self, s: &crate::session::Session) -> Result<()> {
        if self.route.provider == "copilot" {
            crate::config::check_copilot_settings(&s.record.config)?;
        }
        self.configure_request(&s.record.config);
        self.clients = s.clients.clone();
        self.session_id = uuid::Uuid::parse_str(
            field(&s.extra, "session_id").context("Missing provider session ID")?,
        )?;
        self.trace = s.trace().cloned();
        self.session_bound = true;
        Ok(())
    }

    pub(crate) fn configure_request(&mut self, cfg: &Value) {
        self.stream = cfg["stream"] != false;
        self.cache_key = cfg["prompt_cache_key"] != false;
        self.parallel_tools = cfg["parallel_tool_calls"] != false;
        self.deployment = self.route.deployment(&cfg["accounts"]);
        self.reasoning_summary = field(cfg, "reasoning_summary").map(str::to_owned);
        self.output_cap = cfg["max_output_tokens"].as_u64().filter(|&n| n > 0);
        self.request_extra = cfg["request_extra"].clone();
        self.send_reasoning = cfg["send_reasoning"].clone();
        self.service_tier = cfg["service_tier"].as_str().map(str::to_owned);
    }

    pub fn configure_steering(&mut self, setting: &Value) {
        self.steering = live::enabled(self.route, setting);
    }

    pub(crate) fn copilot_request(&self, body: &Value) -> Result<Value> {
        self.with_retries("copilot", Some(body), || {
            self.timing.set(Timing {
                auth: Some("copilot"),
                ..self.timing.get()
            });
            let result = self.clients.copilot.call(
                self.store,
                body,
                self.control.or(self.preview),
                self.summary_cap.map(|_| &self.submission),
            );
            if let Err(e) = &result
                && let Some(failure) = e.downcast_ref::<sdk::Failure>()
                && matches!(failure.status, 408 | 409 | 429 | 500..=599)
            {
                return Err(Retry {
                    cause: if failure.status >= 500 {
                        Cause::Server
                    } else {
                        Cause::Stream
                    },
                    status: Some(failure.status),
                    delay: None,
                    reason: failure.to_string(),
                }
                .into());
            }
            result
        })
    }

    pub(crate) fn chat_request(&self, mut body: Value) -> Result<Value> {
        // Removing stream_options replays the same history. Reset the retry
        // budget for the new body, not the credential selected for that history.
        let mut first = None;
        let mut send =
            |body: &Value| self.request_pinned("/chat/completions", Some(body), None, &mut first);
        if self.omit_stream_options.get() || body["stream"] == false {
            body.as_object_mut()
                .context("Invalid chat request")?
                .remove("stream_options");
        }
        match send(&body) {
            Err(e)
                if e.is::<UnsupportedStreamOptions>()
                    && !body["stream_options"].is_null()
                    && (self.summary_cap.is_none() || self.submission.borrow().retryable()) =>
            {
                self.omit_stream_options.set(true);
                body.as_object_mut()
                    .context("Invalid chat request")?
                    .remove("stream_options");
                send(&body)
            }
            result => result,
        }
    }

    pub fn request(
        &self,
        path: &str,
        body: Option<&Value>,
        session: Option<&str>,
    ) -> Result<Value> {
        self.request_pinned(path, body, session, &mut None)
    }

    fn request_pinned(
        &self,
        path: &str,
        body: Option<&Value>,
        session: Option<&str>,
        first: &mut Option<Credential>,
    ) -> Result<Value> {
        // Re-read credentials after a retry delay. A token may rotate for
        // the same account, but logout or an account switch stops replay.
        self.with_retries(path, body, || {
            let source = select(self.store, self.route).map_err(|err| {
                if first.is_some() {
                    err.context("Provider credentials changed. Retry with the intended account.")
                } else {
                    err
                }
            })?;
            ensure!(
                first.as_ref().is_none_or(|old| old == &source),
                "Provider credentials changed. Retry with the intended account."
            );
            self.attempt(first.get_or_insert(source), path, body, session, None)
        })
    }

    /// Limit every page to the time left for the entire model list.
    pub(crate) fn model_page(&self, path: &str, deadline: std::time::Instant) -> Result<Value> {
        let source = select(self.store, self.route)?;
        self.attempt(&source, path, None, None, Some(deadline))
    }

    fn with_retries(
        &self,
        path: &str,
        body: Option<&Value>,
        mut attempt: impl FnMut() -> Result<Value>,
    ) -> Result<Value> {
        let Some(control) = self.control else {
            return attempt();
        };
        let mut recovery = Recovery::default();
        loop {
            control.check()?;
            let websocket = self.steering
                && self.summary_cap.is_none()
                && path == "/responses"
                && body.is_some()
                && control.can_steer();
            let mut send = || {
                let start = std::time::Instant::now();
                let result = attempt()?;
                self.timing.set(Timing {
                    latency_s: start.elapsed().as_secs_f64(),
                    ..self.timing.get()
                });
                Ok(result)
            };
            let result = match (&self.trace, body) {
                (Some(trace), Some(body)) => trace.record(body, send),
                _ => send(),
            };
            let err = match result {
                Ok(value) => return Ok(value),
                Err(e) => e,
            };
            // Check cancellation after the session has consumed this receipt.
            if err.is::<Reported>() {
                return Err(err);
            }
            control.check()?;
            // Never turn a lost, potentially billed summary into a single
            // apparently successful charge by replaying it behind the meter.
            if self.summary_cap.is_some() && !self.submission.borrow().retryable() {
                return Err(err);
            }
            let Some(retry) = err.downcast_ref::<Retry>() else {
                return Err(err);
            };
            if let Some(wait) = recovery.retry(control, retry, websocket)?
                && matches!(retry.status, Some(429 | 500..=599))
            {
                let mut timing = self.timing.get();
                timing.throttle_waits += 1;
                timing.throttle_wait_s += wait;
                self.timing.set(timing);
            }
        }
    }

    fn attempt(
        &self,
        source: &Credential,
        path: &str,
        body: Option<&Value>,
        session: Option<&str>,
        list_deadline: Option<std::time::Instant>,
    ) -> Result<Value> {
        let r = self.route;
        self.timing.set(Timing {
            auth: Some(match source {
                Credential::Plan(_) | Credential::Codex(_) => "chatgpt",
                Credential::Google => "google",
                Credential::Key(_) => "api_key",
                Credential::None => "none",
            }),
            ..self.timing.get()
        });
        let url = format!("{}{path}", r.base);
        let mut rejected = None;
        loop {
            let mut req = match body {
                Some(body) => self
                    .client
                    .post(&url)
                    .header("Content-Type", "application/json")
                    .body(crate::trace::wire::bytes(body)?),
                None => {
                    let remaining = list_deadline.map_or(Duration::from_secs(5), |end| {
                        end.saturating_duration_since(std::time::Instant::now())
                    });
                    ensure!(
                        !remaining.is_zero(),
                        "Connection check timed out. Try again later."
                    );
                    self.client.get(&url).timeout(remaining)
                }
            };
            if self.control.is_none() && body.is_some() {
                req = req.timeout(Duration::from_secs(15));
            }
            if let Some(id) = session {
                req = req.header("session_id", id);
            } else if path == "/chat/completions"
                && reqwest::Url::parse(&url).ok().is_some_and(|url| {
                    crate::catalog::service_host(&url).is_some_and(|host| {
                        host == "openrouter.ai" || host.ends_with(".openrouter.ai")
                    })
                })
            {
                req = req.header("x-session-id", self.session_id.to_string());
            }
            let mut workspace = None;
            let token = match source {
                Credential::Codex(link) => {
                    ensure!(
                        matches!(path, "/responses" | "/models"),
                        "Unsupported Codex request."
                    );
                    let grant = codex::token(
                        self.store,
                        link,
                        rejected.as_deref(),
                        self.control.or(self.preview),
                    )?;
                    req = grant.authorize(req, path);
                    workspace = Some(grant.workspace);
                    Some(grant.bearer)
                }
                Credential::Plan(subject) => {
                    Some(self.store.token(self.oauth, subject, rejected.as_deref())?)
                }
                Credential::Google => Some(
                    self.clients
                        .google
                        .token(rejected.is_some(), self.control.or(self.preview))?,
                ),
                Credential::Key(key) => Some(key.clone()),
                Credential::None => None,
            };
            if r.provider == ANTHROPIC && !matches!(source, Credential::Google) {
                req = req.header("anthropic-version", "2023-06-01");
                if let Some(key) = &token {
                    req = req.header("x-api-key", key);
                }
            } else if !matches!(source, Credential::Codex(_))
                && let Some(key) = &token
            {
                req = req.bearer_auth(key);
            }

            // Credential acquisition may have blocked after a preview was dismissed.
            if let Some(preview) = self.preview {
                preview.check()?;
            }
            let refresh = self.preview.is_none()
                && rejected.is_none()
                && matches!(
                    source,
                    Credential::Plan(_) | Credential::Codex(_) | Credential::Google
                );
            if self.steering
                && self.summary_cap.is_none()
                && path == "/responses"
                && let (Some(control), Some(body)) = (self.control, body)
                && control.can_steer()
            {
                let result = self.runtime.block_on(live::request(
                    control,
                    &url,
                    token.as_deref(),
                    workspace.as_deref(),
                    session,
                    body,
                    &self.continued,
                ));
                match result {
                    Ok(Some(data)) => return Ok(data),
                    Ok(None) => {}
                    Err(e) => {
                        let Some(tokio_tungstenite::tungstenite::Error::Http(reply)) =
                            e.downcast_ref::<tokio_tungstenite::tungstenite::Error>()
                        else {
                            return Err(e);
                        };
                        if reply.status() == StatusCode::UNAUTHORIZED && refresh {
                            rejected = token;
                            continue;
                        }
                        let host = reqwest::Url::parse(&url)?;
                        let delay = reply
                            .headers()
                            .get("retry-after")
                            .and_then(|s| retry::retry_after(s.to_str().ok()?, crate::auth::now()));
                        return self.provider_failure(
                            host.host_str().unwrap_or("Provider"),
                            reply.status(),
                            &String::from_utf8_lossy(reply.body().as_deref().unwrap_or_default()),
                            delay,
                            token.as_deref(),
                        );
                    }
                }
                control.ws_off.set(true);
                notice_fallback(control);
            }
            // Keep final evidence outside the cancellable future, not on the
            // reusable transport. No capture on discovery or socket upgrades.
            let mut capture = Capture {
                chat: path == "/chat/completions",
                enabled: self.session_bound
                    && self.summary_cap.is_none()
                    && self.preview.is_none()
                    && body.is_some()
                    && model_path(path),
                ..Default::default()
            };
            let result = if body.is_none() {
                self.runtime.block_on(discovery(req, refresh))
            } else {
                self.runtime.block_on(Control::cancellable(
                    self.control.or(self.preview),
                    self.exchange(req, token.as_deref(), refresh, &mut capture),
                ))
            };
            let result = match result {
                Err(error) => return Err(capture.failure(error)),
                Ok(result) => result,
            };
            if let Some(mut value) = result {
                if let Err(error) = validate_reply(path, &mut value) {
                    if self.summary_cap.is_some() {
                        self.submission.borrow_mut().evidence(&value);
                    }
                    capture.note(&value);
                    // A gateway may flag a failed JSON response by status
                    // and code alone. Keep the typed stop beside its charge.
                    if capture.usage.is_some()
                        && value["status"] == "failed"
                        && let Err(limit) = failure::Detail::parse(&value)
                    {
                        return Err(capture.failure(limit.into()));
                    }
                    return Err(capture.failure(error));
                }
                return Ok(value);
            }
            rejected = token;
        }
    }

    async fn exchange(
        &self,
        req: reqwest::RequestBuilder,
        token: Option<&str>,
        refresh: bool,
        capture: &mut Capture,
    ) -> Result<Option<Value>> {
        let idle = self.control.map_or(Duration::from_secs(300), |c| c.idle);
        let submission = self.summary_cap.map(|_| &self.submission);
        if let Some(state) = submission {
            state.replace(Submission::Uncertain);
        }
        let response = tokio::time::timeout(idle, req.send())
            .await
            .map_err(|_| Retry::new(Cause::Network, "Timed out waiting for provider headers"))?
            .map_err(|error| {
                // Redirects are disabled. A build or connection failure precedes HTTP submission.
                if let Some(state) = submission
                    && (error.is_builder() || error.is_connect())
                {
                    state.replace(Submission::Unsent);
                }
                Retry::network(error)
            })?;
        let status = response.status();
        capture.status = status.as_u16();
        if !status.is_success()
            && let Some(state) = submission
        {
            state
                .borrow_mut()
                .failure(Some(status.as_u16()), &Value::Null);
        }
        let unauthorized = status == StatusCode::UNAUTHORIZED && refresh;
        if unauthorized && submission.is_none() && !capture.enabled {
            return Ok(None);
        }
        if !status.is_success() {
            let host = response.url().host_str().unwrap_or("Provider").to_owned();
            let delay = response
                .headers()
                .get("retry-after")
                .and_then(|s| retry::retry_after(s.to_str().ok()?, crate::auth::now()));
            let (body, complete) =
                failure::body(response, idle.min(Duration::from_secs(5)), capture.enabled).await;
            if (submission.is_some() || (capture.enabled && complete))
                && let Ok(envelope) = serde_json::from_str(&body)
            {
                if let Some(state) = submission {
                    state.borrow_mut().evidence(&envelope);
                } else {
                    capture.note(&envelope);
                }
            }
            if unauthorized
                && capture.usage.is_none()
                && submission.is_none_or(|state| state.borrow().retryable())
            {
                return Ok(None);
            }
            return self.provider_failure(&host, status, &body, delay, token);
        }
        Ok(Some(
            decode(response, self.control, submission, capture).await?,
        ))
    }

    /// Apply the same provider diagnostics and retry policy to failed HTTP
    /// requests and refused WebSocket upgrades.
    fn provider_failure<T>(
        &self,
        host: &str,
        status: StatusCode,
        body: &str,
        delay: Option<f64>,
        token: Option<&str>,
    ) -> Result<T> {
        let detail = failure::Detail::parse(&serde_json::from_str(body).unwrap_or_default())?;
        let reason = detail.describe(self.route, host, status, token);
        let error = body.to_ascii_lowercase();
        if status.is_server_error() && overflow(&error) {
            return Err(Overflow.into());
        }
        let delay = delay.or(detail.delay);
        if !detail.terminal()
            && (status.is_server_error()
                || matches!(status.as_u16(), 408 | 409)
                || status.as_u16() == 429 && (detail.rate_limited || delay.is_some()))
        {
            return Err(Retry {
                cause: if status.is_server_error() {
                    Cause::Server
                } else {
                    Cause::Stream
                },
                status: Some(status.as_u16()),
                delay,
                reason,
            }
            .into());
        }
        if matches!(status.as_u16(), 400 | 413 | 422) {
            if self.route.provider == crate::config::CHAT
                && status == StatusCode::BAD_REQUEST
                && error.contains("stream_options")
            {
                return Err(UnsupportedStreamOptions.into());
            }
            if status == StatusCode::BAD_REQUEST && error.contains("effort") {
                bail!("{reason}");
            }
            check_reasoning(&error)?;
            if (status == StatusCode::PAYLOAD_TOO_LARGE && !throttled(&error)) || overflow(&error) {
                return Err(Overflow.into());
            }
            if invalid_image(&error) {
                return Err(InvalidImage(status).into());
            }
            if status == StatusCode::BAD_REQUEST || detail.rejects_history() {
                return Err(anyhow::Error::new(InvalidInput(status)).context(reason));
            }
        }
        bail!(reason);
    }
}

// A picker must never display a service's untrusted response or exception text.
async fn discovery(req: reqwest::RequestBuilder, refresh: bool) -> Result<Option<Value>> {
    fn network(error: reqwest::Error) -> anyhow::Error {
        if error.is_timeout() {
            anyhow::anyhow!("Connection check timed out. Try again later.")
        } else if error.is_decode() {
            anyhow::anyhow!("Could not read the model list. Enter a model ID manually.")
        } else {
            anyhow::anyhow!(
                "Could not reach the service. Check the address, network and TLS certificates."
            )
        }
    }
    let response = req.send().await.map_err(network)?;
    match response.status().as_u16() {
        200..=299 => Ok(Some(response.json().await.map_err(network)?)),
        401 if refresh => Ok(None),
        401 => bail!("Authentication failed (HTTP 401). Check the API key or sign in again."),
        403 => bail!("Access denied (HTTP 403). Check this credential's permissions."),
        status @ (404 | 405) => bail!(
            "Model list endpoint not found or unsupported (HTTP {status}). Check the address; a model ID can still be entered manually."
        ),
        408 | 504 => bail!("Connection check timed out. Try again later."),
        status => bail!("The service could not list models (HTTP {status}). Try again later."),
    }
}

fn model_path(path: &str) -> bool {
    matches!(path, "/responses" | "/chat/completions" | "/v1/messages")
        || path.ends_with(":rawPredict")
        || path.ends_with(":streamRawPredict")
}

// Some gateways return HTTP 200 for interrupted JSON bodies and upstream errors.
fn validate_reply(path: &str, value: &mut Value) -> Result<()> {
    let messages = path == "/v1/messages"
        || path.ends_with(":rawPredict")
        || path.ends_with(":streamRawPredict");
    if !model_path(path) {
        return Ok(());
    }
    if !value["error"].is_null() {
        return failure::reply(value, None);
    }
    let complete = if messages {
        field(value, "stop_reason").is_some() && value["content"].is_array()
    } else if path == "/responses" {
        matches!(field(value, "status"), Some("completed" | "incomplete"))
            && value["output"].is_array()
    } else {
        // Match the streaming decoder. Keep usage for the full request, but
        // never forward an alternative's text, refusal or tool calls.
        let Some(slot) = crate::chat::primary(value)? else {
            return Err(interrupted());
        };
        let choices = value["choices"].as_array_mut().ok_or_else(interrupted)?;
        choices.swap(0, slot);
        choices.truncate(1);
        choices[0]["message"].is_object() && field(&choices[0], "finish_reason").is_some()
    };
    if !complete {
        return Err(interrupted());
    }
    Ok(())
}

fn throttled(message: &str) -> bool {
    ["rate limit", "rate_limit", "too many requests", "throttl"]
        .iter()
        .any(|s| message.contains(s))
}

fn overflow(message: &str) -> bool {
    // A quota error can also quote the prompt size. Replacing history
    // would spend another request without making any capacity available.
    static OVERFLOW: std::sync::LazyLock<regex::Regex> = std::sync::LazyLock::new(|| {
        regex::Regex::new(concat!(
            r"context[_ ](?:length|window).*(?:exceed|limit)|exceeds.*context (?:window|length)|",
            r"maximum context|prompt (?:is )?too long|input token count.*exceeds|",
            r"maximum prompt length|exceeded model token limit|too many input tokens|",
            r"reduce the length of the messages|exceeds the available context size|",
            r"exceeded the model's context size"
        ))
        .expect("context overflow pattern")
    });
    !throttled(message) && OVERFLOW.is_match(message)
}

// Socket traffic restarts the idle wait. Heartbeats do not buy more time
// against the separate four-interval limit on streams without reply data.
struct StreamIdle {
    idle: Duration,
    progress: tokio::time::Instant,
}

impl StreamIdle {
    fn remaining(&self, now: tokio::time::Instant) -> Duration {
        (self.idle * 4)
            .saturating_sub(now.duration_since(self.progress))
            .min(self.idle)
    }

    fn packet(&mut self, kind: &str, now: tokio::time::Instant) {
        if !matches!(kind, "ping" | "keepalive") {
            self.progress = now;
        }
    }
}

#[test]
fn heartbeat_deadlines_follow_reply_progress() {
    let start = tokio::time::Instant::now();
    let mut rows = Vec::new();
    for kind in ["ping", "keepalive", "response.output_text.delta"] {
        let mut stream = StreamIdle {
            idle: Duration::from_millis(150),
            progress: start,
        };
        let at = |ms| start + Duration::from_millis(ms);
        for ms in [100, 200, 300, 400, 500] {
            stream.packet(kind, at(ms));
        }
        let row = [500, 599, 600, 1099, 1100].map(|ms| stream.remaining(at(ms)).as_millis());
        assert_eq!(row[2] > 0, kind == "response.output_text.delta");
        rows.push(row);
    }
    crate::receipts::observe("heartbeatDeadlines.json", &rows);
}

async fn decode(
    mut response: reqwest::Response,
    control: Option<&Control>,
    submission: Option<&RefCell<Submission>>,
    capture: &mut Capture,
) -> Result<Value> {
    let mut sse = response
        .headers()
        .get("content-type")
        .and_then(|h| h.to_str().ok())
        .and_then(|v| v.split(';').next())
        .is_some_and(|v| v.trim().eq_ignore_ascii_case("text/event-stream"));
    let retry_after = response
        .headers()
        .get("retry-after")
        .and_then(|h| retry::retry_after(h.to_str().ok()?, crate::auth::now()));
    let idle = control.map_or(Duration::from_secs(300), |c| c.idle);
    // A silent summary still uses the configured idle deadline.
    let control = control.filter(|_| submission.is_none());
    let mut bytes = Vec::new();
    let mut event = String::new();
    let mut data = String::new();
    let mut decoder = crate::stream::Decoder::default();
    let mut stream = StreamIdle {
        idle,
        progress: tokio::time::Instant::now(),
    };
    loop {
        let remaining = if sse {
            stream.remaining(tokio::time::Instant::now())
        } else {
            idle
        };
        if remaining.is_zero() {
            return Err(interrupted());
        }
        let chunk = tokio::time::timeout(remaining, response.chunk())
            .await
            .map_err(|_| interrupted())?
            .map_err(|_| interrupted())?;
        if let Some(part) = &chunk {
            bytes.extend_from_slice(part);
            if !sse {
                // Headerless gateways may send an event ID, reconnection
                // interval or blank line before the first data event.
                let start = bytes.trim_ascii_start();
                sse = ["event:", "data:", "id:", "retry:", ":"]
                    .iter()
                    .any(|field| start.starts_with(field.as_bytes()));
            }
        } else if !sse {
            let value: Value = serde_json::from_slice(&bytes).map_err(|_| {
                Retry::new(
                    Cause::Malformed,
                    "The provider response could not be parsed.",
                )
            })?;
            if !value["error"].is_null()
                || matches!(field(&value, "type"), Some("response.failed" | "error"))
            {
                if let Some(state) = submission {
                    state.borrow_mut().evidence(&value);
                }
                capture.note(&value);
                return failure::reply(&value, retry_after);
            }
            return Ok(value);
        } else {
            bytes.extend_from_slice(b"\n\n");
        }
        if !sse {
            continue;
        }
        let mut consumed = 0;
        for line in bytes.split_inclusive(|b| *b == b'\n') {
            if !line.ends_with(b"\n") {
                break;
            }
            consumed += line.len();
            let line = std::str::from_utf8(line)?.trim_end_matches(['\r', '\n']);
            if let Some(part) = line.strip_prefix("data:") {
                data.push_str(part.trim_start());
                data.push('\n');
            } else if let Some(name) = line.strip_prefix("event:") {
                event = name.trim().into();
            } else if line.is_empty() && data.is_empty() {
                event.clear();
            } else if line.is_empty() {
                if data.trim() == "[DONE]" {
                    return decoder.finish(true, control).ok_or_else(interrupted);
                }
                let packet: Value = serde_json::from_str(&data).map_err(|_| interrupted())?;
                let kind = if !packet["error"].is_null() {
                    "error"
                } else {
                    field(&packet, "type").unwrap_or(&event)
                };
                stream.packet(kind, tokio::time::Instant::now());
                // Only final usage is evidence: an Anthropic message_start
                // or an intermediate delta can contain partial counters.
                let terminal = matches!(
                    kind,
                    "response.failed" | "error" | "response.completed" | "response.incomplete"
                );
                let trailer = packet["choices"].as_array().is_some_and(Vec::is_empty);
                if let Some(state) = submission
                    && (terminal || trailer)
                {
                    state.borrow_mut().evidence(&packet);
                }
                if terminal {
                    capture.note(&packet);
                } else if capture.chat && capture.enabled && packet["usage"].is_object() {
                    // A primary finish can carry the final usage itself. A
                    // later recognized trailer supersedes it, never adds to it.
                    if trailer
                        || crate::chat::primary(&packet)?.is_some_and(|i| {
                            field(&packet["choices"][i], "finish_reason").is_some()
                        })
                    {
                        capture.note(&packet);
                    }
                } else if kind == "message_stop" {
                    capture.note(decoder.message_envelope());
                }
                match kind {
                    "response.failed" | "error" => return failure::reply(&packet, retry_after),
                    _ => {
                        if let Some(mut done) = decoder.push(kind, &packet, control)? {
                            // The decoder unwraps Responses events. Keep a
                            // gateway's outer-only report for normal settlement,
                            // including a later semantic decode failure.
                            if matches!(kind, "response.completed" | "response.incomplete")
                                && let Some(usage) = &capture.usage
                                && done["usage"] != *usage
                            {
                                done["usage"] = usage.clone();
                            }
                            if kind == "message_stop" {
                                // Allow a Messages server to finish trailing keepalives
                                // and return the HTTP connection to the pool. A missing
                                // EOF must never invalidate an already completed reply.
                                let _ = tokio::time::timeout(
                                    idle.min(Duration::from_millis(250)),
                                    async { while let Ok(Some(_)) = response.chunk().await {} },
                                )
                                .await;
                            }
                            return Ok(done);
                        }
                    }
                }
                event.clear();
                data.clear();
            }
        }
        bytes.drain(..consumed);
        if chunk.is_none() {
            return decoder.finish(false, control).ok_or_else(interrupted);
        }
    }
}

pub(crate) fn failure_status(error: &anyhow::Error) -> Option<u16> {
    error
        .downcast_ref::<Retry>()
        .and_then(|r| r.status)
        .or_else(|| error.downcast_ref::<Reported>().and_then(|e| e.status))
        .or_else(|| error.downcast_ref::<InvalidInput>().map(|i| i.0.as_u16()))
        .or_else(|| error.downcast_ref::<InvalidImage>().map(|i| i.0.as_u16()))
}
