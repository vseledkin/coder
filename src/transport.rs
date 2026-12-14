//! Route credentials to the selected provider and read complete HTTP responses.

// Rust guideline compliant 2026-08-12

mod live;
use crate::control::Control;
use crate::{
    auth::{Store, field},
    config::{ANTHROPIC, RESPONSES, Route},
    oauth::OpenAi,
    sdk,
};
use anyhow::{Context, Result, bail, ensure};
use reqwest::{Client, StatusCode};
use serde_json::Value;
use serde_json::json;
use std::time::Duration;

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
pub struct InvalidImage;
impl std::fmt::Display for InvalidImage {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("The provider rejected image data")
    }
}
impl std::error::Error for InvalidImage {}
fn invalid_image(error: &str) -> bool {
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

enum Credential {
    Plan,
    Google,
    Key(String),
    None,
}

pub fn preflight(store: &Store, route: &Route) -> Result<()> {
    if route.provider == "copilot" {
        ensure!(sdk::ready(store), "Run coder login copilot.");
    } else if route.own() {
        if route.mode == "chatgpt" {
            ensure!(store.load()?.signed_in(), "Run coder login.");
        }
        select(store, route)?;
    }
    Ok(())
}

pub fn credential_label(store: &Store, route: &Route) -> String {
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
    let label = match select(store, route) {
        Ok(Credential::Key(_)) => {
            if let Some(k) = route.key.as_deref() {
                let source = if std::env::var(k).is_ok_and(|s| !s.is_empty()) {
                    "in the environment"
                } else {
                    "saved"
                };
                format!("{k} {source}")
            } else {
                "API key".into()
            }
        }
        Ok(Credential::Plan) => "ChatGPT plan".into(),
        Ok(Credential::Google) => "Google".into(),
        Ok(Credential::None) => "No API key".into(),
        _ => "Not signed in".into(),
    };
    format!("{label}{via}")
}

pub(crate) fn check_credentials(store: &Store, route: &Route) -> Result<()> {
    if route.provider == "copilot" {
        return preflight(store, route);
    }
    preflight(store, route)?;
    select(store, route).map(|_| ())
}

fn select(store: &Store, route: &Route) -> Result<Credential> {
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
        return Ok(Credential::Plan);
    }
    ensure!(
        matches!(route.mode.as_str(), "auto" | "api_key"),
        "Invalid authentication mode for provider"
    );
    if let Some(key) = key {
        return Ok(Credential::Key(key));
    }
    if !route.own() {
        return Ok(Credential::None);
    }
    if route.provider == ANTHROPIC {
        bail!("No Anthropic API key. Run coder login anthropic.");
    }
    bail!("Not signed in. Run coder login, coder login openai, or coder login anthropic.");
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

#[derive(Debug)]
struct Retry {
    stream: bool,
    delay: Option<u64>,
    reason: String,
}
impl std::fmt::Display for Retry {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.reason)
    }
}
impl std::error::Error for Retry {}
fn interrupted() -> anyhow::Error {
    Retry {
        stream: true,
        delay: None,
        reason: "Stream ended without a completed response".into(),
    }
    .into()
}

pub struct Transport<'a> {
    pub store: &'a Store,
    pub route: &'a Route,
    pub oauth: &'a OpenAi<'a>,
    pub control: Option<&'a Control>,
    pub summary_cap: Option<u64>,
    pub output_cap: Option<u64>,
    pub service_tier: Option<String>,
    pub request_extra: Value,
    pub send_reasoning: Value,
    omit_stream_options: std::cell::Cell<bool>,
    pub steering: bool,
    pub trace: Option<crate::trace::Trace>,
    pub continued: std::cell::RefCell<Vec<(Value, String)>>,
    client: Client,
    google: sdk::Google,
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
        let client = Client::builder()
            .redirect(reqwest::redirect::Policy::none())
            .user_agent(concat!("coder/", env!("CARGO_PKG_VERSION")))
            .connect_timeout(Duration::from_secs(30))
            .build()?;
        Ok(Self {
            store,
            route,
            oauth,
            control,
            summary_cap: None,
            output_cap: None,
            service_tier: None,
            request_extra: Value::Null,
            send_reasoning: Value::Null,
            omit_stream_options: std::cell::Cell::new(false),
            steering: false,
            trace: None,
            continued: Default::default(),
            client,
            runtime,
            google: sdk::Google::default(),
        })
    }

    pub fn configure_session(&mut self, s: &crate::session::Session) -> Result<()> {
        self.output_cap = s.record.config["max_output_tokens"].as_u64();
        self.request_extra = s.record.config["request_extra"].clone();
        self.send_reasoning = s.record.config["send_reasoning"].clone();
        self.service_tier = s.record.config["service_tier"].as_str().map(str::to_owned);
        let home = s
            .dir
            .0
            .parent()
            .and_then(std::path::Path::parent)
            .context("Missing session root")?;
        match crate::trace::Trace::open(&Store(home.to_owned()), &s.record.id) {
            Ok(trace) => self.trace = Some(trace),
            Err(e) => ui_eprintln!("Call trace unavailable: {e}"),
        }
        Ok(())
    }

    pub(crate) fn responses_output_cap(&self) -> Result<Option<u64>> {
        let cap = self.summary_cap.or(self.output_cap);
        // ChatGPT sign-in rejects max_output_tokens, including on background calls.
        if cap.is_some() && matches!(select(self.store, self.route)?, Credential::Plan) {
            return Ok(None);
        }
        Ok(cap)
    }

    pub fn configure_steering(&mut self, setting: &Value) {
        self.steering = live::enabled(self.route, setting);
    }

    pub(crate) fn chat_request(&self, mut body: Value) -> Result<Value> {
        let send = |body: &Value| self.request("/chat/completions", Some(body), None);
        if self.omit_stream_options.get() || body["stream"] == false {
            body.as_object_mut()
                .context("Invalid chat request")?
                .remove("stream_options");
        }
        match send(&body) {
            Err(e) if e.is::<UnsupportedStreamOptions>() && !body["stream_options"].is_null() => {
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
        let Some(control) = self.control else {
            return self.attempt(path, body, session);
        };
        let (mut requests, mut streams, mut waited) = (0u64, 0u64, 0.0);
        loop {
            control.check()?;
            let send = || self.attempt(path, body, session);
            let result = match (&self.trace, body) {
                (Some(trace), Some(body)) => trace.record(body, send),
                _ => send(),
            };
            let err = match result {
                Ok(value) => return Ok(value),
                Err(e) => e,
            };
            let Some(retry) = err.downcast_ref::<Retry>() else {
                return Err(err);
            };
            let (attempt, limit) = if retry.stream {
                (&mut streams, control.stream_retries)
            } else {
                (&mut requests, control.retries)
            };
            if *attempt >= limit {
                return Err(err);
            }
            let delay = retry
                .delay
                .map(|s| s as f64)
                .unwrap_or(0.2 * 2f64.powi((*attempt).min(6) as i32));
            waited += delay;
            if delay > 120.0 || control.budget.is_some_and(|cap| waited > cap) {
                return Err(err);
            }
            *attempt += 1;
            control.reset_stream();
            if let Some(s) = &control.acp {
                s.text(
                    "agent_message_chunk",
                    "\n\n[Retrying the request. Partial output may repeat.]\n\n",
                )
            }
            ui_eprintln!("Retry {attempt}/{limit} in {delay:.1}s ({err})");
            if control.json {
                ui_println!(
                    "{}",
                    json!({"type":"retry","reason":retry.reason,"attempt":attempt,"wait_s":delay})
                );
            }
            control.wait(Duration::from_secs_f64(delay))?;
        }
    }

    fn attempt(&self, path: &str, body: Option<&Value>, session: Option<&str>) -> Result<Value> {
        let r = self.route;
        let source = select(self.store, r)?;
        let url = format!("{}{path}", r.base);
        let mut rejected = None;
        loop {
            let mut req = match body {
                Some(body) => self.client.post(&url).json(body),
                None => self.client.get(&url).timeout(Duration::from_secs(5)),
            };
            if self.control.is_none() && body.is_some() {
                req = req.timeout(Duration::from_secs(15));
            }
            if let Some(id) = session {
                req = req.header("session_id", id);
            }
            let token = match &source {
                Credential::Plan => Some(self.store.token(self.oauth, rejected.as_deref())?),
                Credential::Google => Some(self.google.token(rejected.is_some())?),
                Credential::Key(key) => Some(key.clone()),
                Credential::None => None,
            };
            if r.provider == ANTHROPIC && !matches!(source, Credential::Google) {
                req = req.header("anthropic-version", "2023-06-01");
                if let Some(key) = &token {
                    req = req.header("x-api-key", key);
                }
            } else if let Some(key) = &token {
                req = req.bearer_auth(key);
            }

            if self.steering
                && self.summary_cap.is_none()
                && path == "/responses"
                && let (Some(control), Some(body), Some(id)) = (self.control, body, session)
                && control.can_steer()
            {
                let result = self.runtime.block_on(live::request(
                    control,
                    &url,
                    token.as_deref(),
                    id,
                    body,
                    &self.continued,
                ))?;
                if let Some(data) = result {
                    return Ok(data);
                }
                control.ws_off.set(true);
                ui_eprintln!(
                    "WebSocket unavailable. Continuing over HTTP with follow-ups between steps."
                );
            }
            // Keep blocking token refresh outside Tokio so rotation can finish atomically.
            let result = self.runtime.block_on(self.send(req))?;
            if let Some(value) = result {
                validate_reply(path, &value)?;
                return Ok(value);
            }
            ensure!(
                token.is_some(),
                "The provider requires a key and none was sent. Name it with --api-key-env."
            );
            ensure!(
                rejected.is_none() && matches!(source, Credential::Plan | Credential::Google),
                "Provider returned HTTP 401"
            );
            rejected = token;
        }
    }
    async fn send(&self, req: reqwest::RequestBuilder) -> Result<Option<Value>> {
        let Some(control) = self.control else {
            return self.exchange(req).await;
        };
        let cancel = async {
            loop {
                control.check()?;
                tokio::time::sleep(Duration::from_millis(50)).await;
            }
        };
        tokio::select! {
            value = self.exchange(req) => value,
            value = cancel => value,
        }
    }

    async fn exchange(&self, req: reqwest::RequestBuilder) -> Result<Option<Value>> {
        let idle = self.control.map_or(Duration::from_secs(300), |c| c.idle);
        let response = tokio::time::timeout(idle, req.send())
            .await
            .map_err(|_| Retry {
                stream: false,
                delay: None,
                reason: "Timed out waiting for provider headers".into(),
            })?
            .map_err(|e| {
                if e.is_builder() {
                    return anyhow::Error::from(e.without_url());
                }
                Retry {
                    stream: false,
                    delay: None,
                    reason: e.without_url().to_string(),
                }
                .into()
            })?;
        let status = response.status();
        if status == StatusCode::UNAUTHORIZED {
            return Ok(None);
        }
        if matches!(
            status.as_u16(),
            408 | 409 | 429 | 500 | 502 | 503 | 504 | 529
        ) {
            let delay = response
                .headers()
                .get("retry-after")
                .and_then(|s| s.to_str().ok()?.parse().ok());
            return Err(Retry {
                stream: false,
                delay,
                reason: format!("Provider returned HTTP {status}"),
            }
            .into());
        }
        if matches!(status.as_u16(), 400 | 413 | 422) {
            let error = tokio::time::timeout(idle, response.text())
                .await
                .ok()
                .and_then(Result::ok)
                .unwrap_or_default()
                .to_ascii_lowercase();
            if self.route.provider == crate::config::CHAT
                && status == StatusCode::BAD_REQUEST
                && error.contains("stream_options")
            {
                return Err(UnsupportedStreamOptions.into());
            }
            check_reasoning(&error)?;
            if invalid_image(&error) {
                return Err(InvalidImage.into());
            }
            if status == StatusCode::PAYLOAD_TOO_LARGE || overflow(&error) {
                return Err(Overflow.into());
            }
            if status == StatusCode::BAD_REQUEST
                || ["messages[", "messages.", "input[", "input."]
                    .iter()
                    .any(|s| error.contains(s))
            {
                return Err(InvalidInput(status).into());
            }
            bail!("Provider returned HTTP {status}");
        }
        ensure!(status.is_success(), "Provider returned HTTP {status}");
        Ok(Some(
            decode(
                response,
                self.control.filter(|_| self.summary_cap.is_none()),
            )
            .await?,
        ))
    }
}

// Some gateways return HTTP 200 for interrupted JSON bodies and upstream errors.
fn validate_reply(path: &str, value: &Value) -> Result<()> {
    if !matches!(path, "/responses" | "/chat/completions") {
        return Ok(());
    }
    if !value["error"].is_null() {
        let message = value["error"].to_string().to_ascii_lowercase();
        check_reasoning(&message)?;
        if invalid_image(&message) {
            return Err(InvalidImage.into());
        }
        if overflow(&message) {
            return Err(Overflow.into());
        }
        if matches!(
            field(&value["error"], "code").or_else(|| field(&value["error"], "type")),
            Some(
                "invalid_request_error"
                    | "validation_error"
                    | "invalid_api_key"
                    | "authentication_error"
                    | "permission_error"
            )
        ) {
            bail!("Provider rejected the model request");
        }
        return Err(interrupted());
    }
    let complete = if path == "/responses" {
        matches!(field(value, "status"), Some("completed" | "incomplete"))
            && value["output"].is_array()
    } else {
        let choice = &value["choices"][0];
        choice["message"].is_object() && field(choice, "finish_reason").is_some()
    };
    if !complete {
        return Err(interrupted());
    }
    Ok(())
}

fn overflow(message: &str) -> bool {
    [
        "context_length_exceeded",
        "context window",
        "context length",
        "maximum context",
        "prompt is too long",
        "too many input tokens",
    ]
    .iter()
    .any(|s| message.contains(s))
}

async fn decode(mut response: reqwest::Response, control: Option<&Control>) -> Result<Value> {
    let mut sse = response
        .headers()
        .get("content-type")
        .and_then(|h| h.to_str().ok())
        .is_some_and(|v| v.starts_with("text/event-stream"));
    let idle = control.map_or(Duration::from_secs(300), |c| c.idle);
    let mut bytes = Vec::new();
    let mut event = String::new();
    let mut data = String::new();
    let mut decoder = crate::stream::Decoder::default();
    loop {
        let chunk = tokio::time::timeout(idle, response.chunk())
            .await
            .map_err(|_| interrupted())?
            .map_err(|_| interrupted())?;
        if let Some(part) = &chunk {
            bytes.extend_from_slice(part);
            if !sse
                && (bytes.starts_with(b"event:")
                    || bytes.starts_with(b"data:")
                    || bytes.starts_with(b":"))
            {
                sse = true;
            }
        } else if !sse {
            return serde_json::from_slice(&bytes).map_err(|_| interrupted());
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
            } else if line.is_empty() && !data.is_empty() {
                if data.trim() == "[DONE]" {
                    return decoder.finish().ok_or_else(interrupted);
                }
                let packet: Value = serde_json::from_str(&data).map_err(|_| interrupted())?;
                let kind = field(&packet, "type").unwrap_or(&event);
                match kind {
                    "response.failed" | "response.incomplete" | "error" => {
                        let error = packet["response"]
                            .get("error")
                            .or_else(|| packet.get("error"))
                            .unwrap_or(&packet);
                        let message = error.to_string().to_ascii_lowercase();
                        check_reasoning(&message)?;
                        if invalid_image(&message) {
                            return Err(InvalidImage.into());
                        }
                        if overflow(&message) {
                            return Err(Overflow.into());
                        }
                        if matches!(
                            field(error, "code"),
                            Some("validation_error" | "invalid_request_error")
                        ) && [
                            "tool call",
                            "tool_call",
                            "tool_use",
                            "function call",
                            "input_image",
                            "invalid image",
                        ]
                        .iter()
                        .any(|s| message.contains(s))
                        {
                            return Err(InvalidInput(StatusCode::OK).into());
                        }
                        if message.contains("server_error") || message.contains("overloaded_error")
                        {
                            return Err(interrupted());
                        }
                        bail!("Model response failed or was cut off");
                    }
                    _ => {
                        if let Some(done) = decoder.push(kind, &packet, control)? {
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
            return decoder.finish().ok_or_else(interrupted);
        }
    }
}
