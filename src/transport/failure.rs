//! Classify provider failures without printing raw response bodies or credentials.

// Rust guideline compliant 2026-08-12

use super::faults::{self, Kind};
use crate::{auth::field, config::Route};
use regex::Regex;
use reqwest::{Response, StatusCode};
use serde_json::Value;
use std::sync::LazyLock;

pub(super) async fn body(
    mut response: Response,
    budget: std::time::Duration,
    verify_end: bool,
) -> (String, bool) {
    const LIMIT: usize = 64 * 1024;
    let deadline = tokio::time::Instant::now() + budget;
    let mut bytes = Vec::new();
    // Diagnostics and summary classification use the bounded prefix. Only
    // ordinary billing needs proof of EOF at exactly LIMIT. Do not lose an
    // already collected prefix if that final probe times out.
    let complete = loop {
        match tokio::time::timeout_at(deadline, response.chunk()).await {
            Ok(Ok(None)) => break true,
            Ok(Ok(Some(chunk))) => {
                let n = chunk.len().min(LIMIT - bytes.len());
                bytes.extend_from_slice(&chunk[..n]);
                if n < chunk.len() || (!verify_end && bytes.len() == LIMIT) {
                    break false;
                }
            }
            Err(_) if bytes.len() < LIMIT => return (String::new(), false),
            _ => break false,
        }
    };
    let valid = complete && std::str::from_utf8(&bytes).is_ok();
    (String::from_utf8_lossy(&bytes).into_owned(), valid)
}

/// Some gateways report a failed model call inside a successful transport.
/// Inspect both the envelope and its error. Only use the error itself for
/// text heuristics so echoed input cannot look like an invalid image or edit.
pub(super) fn reply<T>(event: &Value, header: Option<f64>) -> anyhow::Result<T> {
    use super::{Cause, InvalidImage, InvalidInput, Overflow, Retry};
    let detail = Detail::parse(event)?;
    if detail.quota {
        anyhow::bail!("Provider has no credit or quota left.");
    }
    let error = event["response"]
        .get("error")
        .filter(|e| !e.is_null())
        .or_else(|| event.get("error").filter(|e| !e.is_null()))
        .unwrap_or(event);
    let message = error.to_string().to_ascii_lowercase();
    super::check_reasoning(&message)?;
    if super::invalid_image(&message) {
        return Err(InvalidImage(StatusCode::OK).into());
    }
    if super::overflow(&message) {
        return Err(Overflow.into());
    }
    if matches!(
        field(error, "code").or_else(|| field(event, "code")),
        Some("validation_error" | "invalid_request_error")
    ) && (detail.rejects_history()
        || [
            "tool call",
            "tool_call",
            "tool_use",
            "function call",
            "input_image",
            "invalid image",
        ]
        .iter()
        .any(|s| message.contains(s)))
    {
        return Err(InvalidInput(StatusCode::OK).into());
    }
    let delay = detail.delay.or(header);
    if !faults::retryable(detail.terminal(), detail.capacity, delay.is_some()) {
        anyhow::bail!("Provider rejected the model request");
    }
    Err(Retry {
        cause: Cause::Stream,
        delay,
        status: Some(200),
        reason: "Provider stream failed".into(),
    }
    .into())
}

#[derive(Default)]
pub(super) struct Detail {
    plan_limit: bool,
    pub quota: bool,
    pub rate_limited: bool,
    pub delay: Option<f64>,
    permanent: bool,
    capacity: bool,
    model: bool,
    key: bool,
    message: String,
}

impl Detail {
    /// A 422 can also reject tool definitions or service options. Only a
    /// schema error pointing into the message list warrants rolling back edits.
    pub fn rejects_history(&self) -> bool {
        static MESSAGE: LazyLock<Regex> = LazyLock::new(|| {
            Regex::new(r"(?i)\b(?:messages|input)(?:\[\d+\]|\.\d+)(?:\.content)?(?:\s|:|$)")
                .expect("valid history path")
        });
        static SCHEMA: LazyLock<Regex> = LazyLock::new(|| {
            Regex::new(r"(?i)\b(?:missing field|invalid type|unknown variant|unknown field)\b")
                .expect("valid schema diagnostic")
        });
        MESSAGE.is_match(&self.message) && SCHEMA.is_match(&self.message)
    }

    pub fn terminal(&self) -> bool {
        self.permanent || self.quota || self.key || self.model
    }
    pub fn parse(value: &Value) -> Result<Self, super::PlanLimit> {
        let mut detail = Self::default();
        detail.visit(value, 0);
        if detail.plan_limit {
            return Err(super::PlanLimit);
        }
        Ok(detail)
    }

    fn visit(&mut self, value: &Value, depth: usize) {
        if depth > 4 {
            return;
        }
        if let Some(first) = value.as_array().and_then(|a| a.first()) {
            self.visit(first, depth + 1);
            return;
        }
        let advice = &value["retry_after_ms"];
        if let Some(ms) = advice
            .as_f64()
            .or_else(|| advice.as_str()?.trim().parse::<f64>().ok())
            .filter(|n| n.is_finite() && *n >= 0.0)
        {
            self.delay = Some(ms / 1000.0);
        }
        for code in ["code", "type", "status"]
            .iter()
            .filter_map(|k| field(value, k))
            .chain(value.as_str())
        {
            match faults::classify(&code.to_ascii_lowercase()) {
                Kind::Quota => self.quota = true,
                Kind::Model => self.model = true,
                Kind::Rate => self.rate_limited = true,
                Kind::Capacity => self.capacity = true,
                Kind::Plan => self.plan_limit = true,
                Kind::Key => self.key = true,
                Kind::Permanent => self.permanent = true,
                Kind::Other => {}
            }
        }
        if let Some(msg) = field(value, "message").or_else(|| field(value, "detail")) {
            // LiteLLM embeds a second provider error with a prefix and a fallback report.
            if let Some(i) = msg.find('{') {
                if let Some(Ok(inner)) = serde_json::Deserializer::from_str(&msg[i..])
                    .into_iter::<Value>()
                    .next()
                {
                    self.visit(&inner, depth + 1);
                }
            } else {
                self.message = msg.into();
            }
        }
        if let Some(error) = value["response"].get("error") {
            self.visit(error, depth + 1);
        }
        if let Some(error) = value.get("error") {
            self.visit(error, depth + 1);
        }
    }

    pub fn describe(
        &self,
        route: &Route,
        host: &str,
        status: StatusCode,
        token: Option<&str>,
    ) -> String {
        let code = status.as_u16();
        let mut hint = String::new();
        let issue = if self.quota || code == 402 {
            "has no credit or quota left"
        } else if route.mode == "codex" && (self.key || code == 401) {
            hint = " Run coder login codex --new-account to reconnect.".into();
            "did not accept the Codex ChatGPT sign-in"
        } else if route.mode == "google" && (self.key || code == 401) {
            hint = " Run gcloud auth application-default login.".into();
            "did not accept the Google Cloud sign-in"
        } else if self.key || code == 401 {
            let login = if crate::terminal::enabled() {
                "/login"
            } else {
                "coder login"
            };
            hint = match (token, route.key.as_deref()) {
                (None, _) => format!(" Set --api-key-env or run {login}."),
                (_, Some(key)) if route.mode != "chatgpt" && route.mode != "google" => {
                    format!(" Check ${key} or run {login}.")
                }
                _ => format!(" Run {login} to sign in again."),
            };
            if token.is_none() {
                "requires a key and none was sent"
            } else {
                "did not accept the API key"
            }
        } else if self.model || code == 404 {
            hint = " Check /model and the configured api_base.".into();
            if self.model {
                "does not know the model"
            } else {
                "could not find the model or endpoint"
            }
        } else {
            match code {
                403 => "refused the request",
                429 => "is rate limiting requests",
                500..=599 => "is failing",
                _ => "rejected the request",
            }
        };
        let mut description = format!("{host} {issue} (HTTP {code})");
        let msg = clean(&self.message, token);
        if !msg.is_empty() {
            description.push_str(": ");
            description.push_str(&msg);
        }
        if !description.ends_with(['.', '!', '?']) {
            description.push('.');
        }
        description.push_str(&hint);
        description
    }
}

pub(crate) fn clean(msg: &str, token: Option<&str>) -> String {
    static PRIVATE: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(concat!(
            r"(?i)https?://\S+|",
            r"(?:authorization|x-api-key|api[_ -]?key|password|access_token|refresh_token)",
            r"\s*[:=]\s*(?:bearer\s+|basic\s+)?\S+|",
            r"(?:bearer\s+|sk-|ghp_|github_pat_|AIza)\S+"
        ))
        .expect("credential pattern")
    });
    let msg = match token.filter(|s| !s.is_empty()) {
        Some(key) => msg.replace(key, "[redacted]"),
        None => msg.to_owned(),
    };
    let msg: String = msg
        .chars()
        .map(|c| if c.is_control() { ' ' } else { c })
        .collect();
    let safe = PRIVATE.replace_all(&msg, "[redacted]");
    safe.split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
        .chars()
        .take(320)
        .collect()
}
