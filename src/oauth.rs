//! ChatGPT browser registration, PKCE exchange, refresh, and revocation.

// Rust guideline compliant 2026-08-12

use std::collections::HashMap;
use std::time::{Duration, Instant};

use anyhow::{Context, Result, bail, ensure};
use base64::{Engine, engine::general_purpose::URL_SAFE_NO_PAD as B64};
use reqwest::{Url, blocking::Client};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use tiny_http::{Method, Response, Server};

use crate::auth::{RESOURCE, field, now};

const DYNAMIC: &str = "dynamic_agent_client";
const PLAN: &str = "chatgpt.tokens.use.direct";
const CALLBACK: &str = "/auth/callback";
const TIMEOUT: Duration = Duration::from_secs(60);

pub struct OpenAi<'a> {
    pub base: String,
    client: &'a Client,
}

fn random() -> Result<String> {
    let mut bytes = [0; 32];
    getrandom::fill(&mut bytes)
        .map_err(|_| anyhow::anyhow!("Cannot generate sign-in randomness"))?;
    Ok(B64.encode(bytes))
}

type Params = HashMap<String, String>;

fn callback(server: &Server, state: &str) -> Result<Params> {
    let deadline = Instant::now() + Duration::from_secs(600);
    while let Some(req) = server.recv_timeout(deadline.saturating_duration_since(Instant::now()))? {
        let url = Url::parse(&format!("http://127.0.0.1{}", req.url()))?;
        if req.method() != &Method::Get || url.path() != CALLBACK {
            let _ = req.respond(Response::empty(404));
            continue;
        }
        let mut params = Params::new();
        for (k, v) in url.query_pairs().filter(|(_, v)| !v.is_empty()) {
            params
                .entry(k.into_owned())
                .or_insert_with(|| v.into_owned());
        }
        if params.get("state").map(String::as_str) != Some(state) {
            let _ = req.respond(
                Response::from_string("This link does not match the pending Coder sign-in.")
                    .with_status_code(400),
            );
            continue;
        }
        if params.contains_key("error") || !params.contains_key("code") {
            let _ = req
                .respond(Response::from_string("ChatGPT was not connected.").with_status_code(400));
            bail!("ChatGPT sign-in was not completed.");
        }
        let _ = req.respond(Response::from_string(
            "Return to the terminal to finish Coder sign-in.",
        ));
        return Ok(params);
    }
    bail!("Timed out waiting for the browser sign-in.")
}

// Only accept an ID token obtained directly from the issuer's token endpoint.
fn claims(tokens: &Value, issuer: &str, client: &str, nonce: &str) -> Result<Value> {
    let payload = field(tokens, "id_token")
        .context("Missing ID token")?
        .split('.')
        .nth(1)
        .context("Malformed ID token")?;
    let data: Value = serde_json::from_slice(&B64.decode(payload.trim_end_matches('='))?)?;
    ensure!(data["iss"] == issuer, "ID token issuer mismatch");
    let aud = &data["aud"];
    ensure!(
        aud == client
            || aud
                .as_array()
                .is_some_and(|a| a.iter().any(|v| v == client)),
        "ID token audience mismatch"
    );
    ensure!(
        data["exp"].as_f64().is_some_and(|exp| exp >= now() - 60.0),
        "ID token expired"
    );
    ensure!(data["nonce"] == nonce, "ID token nonce mismatch");
    ensure!(field(&data, "sub").is_some(), "ID token has no subject");
    Ok(data)
}

pub enum Grant {
    Login,
    Refresh,
}

pub fn apply(account: &mut Value, mut tokens: Value, grant: Grant) -> Result<()> {
    for name in ["access_token", "refresh_token"] {
        ensure!(
            field(&tokens, name).is_some(),
            "Missing {name} in token response"
        );
    }
    let lifetime = tokens["expires_in"]
        .as_f64()
        .or_else(|| field(&tokens, "expires_in")?.parse().ok())
        .filter(|n| n.is_finite() && *n > 0.0)
        .context("Invalid expires_in in token response")?;
    // Only a refresh with an omitted scope inherits a previous grant. A new
    // login, or an explicit empty or invalid scope, must establish its own.
    if matches!(grant, Grant::Login) || tokens.get("scope").is_some() {
        let scopes: Vec<_> = field(&tokens, "scope")
            .unwrap_or_default()
            .split_whitespace()
            .collect();
        account["plan_usage"] = json!(scopes.contains(&PLAN));
        account["scopes"] = json!(scopes);
    }
    account["token_type"] = json!(field(&tokens, "token_type").unwrap_or("Bearer"));
    account["expires_at"] = json!(now() + lifetime);
    account["saved_at"] =
        json!(chrono::Utc::now().to_rfc3339_opts(chrono::SecondsFormat::Secs, true));
    for name in ["access_token", "refresh_token", "id_token"] {
        if field(&tokens, name).is_some() {
            account[name] = tokens[name].take();
        }
    }
    Ok(())
}

impl<'a> OpenAi<'a> {
    pub fn new(client: &'a Client) -> Self {
        let base = crate::app_env("AUTH_BASE")
            .and_then(|s| s.into_string().ok())
            .unwrap_or_else(|| "https://auth.openai.com".into());
        Self {
            base: base.trim_end_matches('/').into(),
            client,
        }
    }

    pub fn authorize(
        &self,
        existing: Option<&Value>,
        host: &str,
        port: u16,
        open: impl FnOnce(&str, u16),
    ) -> Result<(Value, String, Value)> {
        let server = Server::http(("127.0.0.1", port))
            .or_else(|_| Server::http(("127.0.0.1", 0)))
            .map_err(|e| anyhow::anyhow!("Cannot listen for sign-in callback: {e}"))?;
        // A busy port or --port 0 lets the OS select the listener. The
        // forwarding hint and OAuth redirect must use that same address.
        let bound = server
            .server_addr()
            .to_ip()
            .context("Missing callback address")?;
        let redirect = format!("http://{bound}{CALLBACK}");
        let (state, nonce, verifier) = (random()?, random()?, random()?);
        let challenge = B64.encode(Sha256::digest(verifier.as_bytes()));
        let client = existing.and_then(|a| field(a, "client_id"));
        let mut url = Url::parse(&format!("{}/api/accounts/authorize", self.base))?;
        url.query_pairs_mut().extend_pairs([
            ("client_id", client.unwrap_or(DYNAMIC)),
            ("response_type", "code"),
            ("redirect_uri", &redirect),
            (
                "scope",
                &format!("openid profile email offline_access resource.invoke {PLAN}"),
            ),
            ("resource", RESOURCE),
            ("state", &state),
            ("nonce", &nonce),
            ("code_challenge", &challenge),
            ("code_challenge_method", "S256"),
            ("ext_agent_host_id", host),
        ]);
        if client.is_none() {
            url.query_pairs_mut()
                .append_pair("agent_name_hint", "Coder");
        } else if let Some(email) = existing.and_then(|a| field(a, "email")) {
            url.query_pairs_mut().append_pair("login_hint", email);
        }
        open(url.as_str(), bound.port());
        let result = callback(&server, &state)?;
        drop(server);
        let issued = result.get("client_id").map(String::as_str);
        let id = match client {
            Some(old) => {
                ensure!(
                    issued.is_none_or(|id| id == old),
                    "Callback returned a different client ID"
                );
                old
            }
            None => issued
                .filter(|id| *id != DYNAMIC)
                .context("Registration incomplete. Missing issued client ID.")?,
        };
        let tokens = self
            .exchange(&[
                ("grant_type", "authorization_code"),
                ("client_id", id),
                ("code", &result["code"]),
                ("code_verifier", &verifier),
                ("redirect_uri", &redirect),
                ("resource", RESOURCE),
            ])?
            .context("Code exchange failed. Run coder login again.")?;
        Ok((
            claims(&tokens, &self.base, id, &nonce)?,
            id.to_owned(),
            tokens,
        ))
    }

    pub fn refresh(&self, id: &str, refresh: &str) -> Result<Option<Value>> {
        self.exchange(&[
            ("grant_type", "refresh_token"),
            ("client_id", id),
            ("refresh_token", refresh),
            ("resource", RESOURCE),
        ])
    }

    // Only terminal grant errors invalidate a stored refresh token.
    fn exchange(&self, params: &[(&str, &str)]) -> Result<Option<Value>> {
        let response = self
            .client
            .post(format!("{}/api/accounts/oauth/token", self.base))
            .header("Accept", "application/json")
            .timeout(TIMEOUT)
            .form(params)
            .send()?;
        let status = response.status();
        if !status.is_success() {
            let body: Value = response.json().unwrap_or_default();
            let code = field(&body, "error")
                .or_else(|| field(&body["error"], "code"))
                .or_else(|| field(&body["error"], "type"))
                .or_else(|| field(&body, "code"));
            if matches!(
                code,
                Some(
                    "invalid_grant"
                        | "invalid_refresh_token"
                        | "token_expired"
                        | "refresh_token_expired"
                        | "refresh_token_invalidated"
                        | "refresh_token_reused"
                )
            ) {
                return Ok(None);
            }
            bail!("Token exchange failed (HTTP {status})");
        }
        Ok(Some(response.json()?))
    }

    pub fn revoke(&self, id: &str, refresh: &str) -> bool {
        for attempt in 1..=3 {
            let result = (|| -> Result<_> {
                let discovery: Value = self
                    .client
                    .get(format!("{}/.well-known/openid-configuration", self.base))
                    .timeout(TIMEOUT)
                    .send()?
                    .error_for_status()?
                    .json()?;
                let endpoint =
                    field(&discovery, "revocation_endpoint").context("No revocation endpoint")?;
                Ok(self
                    .client
                    .post(endpoint)
                    .timeout(TIMEOUT)
                    .form(&[
                        ("token", refresh),
                        ("token_type_hint", "refresh_token"),
                        ("client_id", id),
                    ])
                    .send()?
                    .status())
            })();
            if let Ok(status) = result
                && !status.is_server_error()
            {
                return status.is_success();
            }
            if attempt < 3 {
                std::thread::sleep(Duration::from_secs(attempt));
            }
        }
        false
    }
}
