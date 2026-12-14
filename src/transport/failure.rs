//! Classify provider failures without printing raw response bodies or credentials.

// Rust guideline compliant 2026-08-12

use crate::{auth::field, config::Route};
use regex::Regex;
use reqwest::{Response, StatusCode};
use serde_json::Value;
use std::sync::LazyLock;

pub(super) async fn body(mut response: Response) -> String {
    const LIMIT: usize = 64 * 1024;
    let mut bytes = Vec::new();
    while let Ok(Some(chunk)) = response.chunk().await {
        bytes.extend_from_slice(&chunk[..chunk.len().min(LIMIT - bytes.len())]);
        if bytes.len() == LIMIT {
            break;
        }
    }
    String::from_utf8_lossy(&bytes).into_owned()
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
    pub fn requires_advice(&self) -> bool {
        self.capacity && self.delay.is_none()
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
        if let Some(ms) = value["retry_after_ms"]
            .as_f64()
            .filter(|n| n.is_finite() && *n >= 0.0)
        {
            self.delay = Some(ms / 1000.0);
        }
        for code in ["code", "type", "status"]
            .iter()
            .filter_map(|k| field(value, k))
            .chain(value.as_str())
        {
            match code.to_ascii_lowercase().as_str() {
                "insufficient_quota" | "quota_exceeded" | "billing_hard_limit_reached" => {
                    self.quota = true
                }
                "model_not_found" => self.model = true,
                "rate_limit_exceeded" | "rate_limit_error" => self.rate_limited = true,
                "server_overloaded" | "policy_capacity_unavailable" => self.capacity = true,
                "subscription_sharing_usage_limit_exceeded" => self.plan_limit = true,
                "subscription_sharing_user_not_eligible"
                | "subscription_sharing_unsupported_capability"
                | "subscription_sharing_route_not_supported"
                | "subscription_sharing_invalid_user"
                | "chatpass_v2_scope_not_authorized"
                | "chatpass_v2_invalid_authorization_context"
                | "permission_error"
                | "usage_limit_reached"
                | "invalid_request_error"
                | "context_length_exceeded"
                | "content_policy_violation" => self.permanent = true,
                "invalid_api_key" | "authentication_error" => self.key = true,
                _ => {}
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
