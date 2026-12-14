//! Responses WebSocket steering with ordered fallback to ordinary queued messages.

// Rust guideline compliant 2026-08-12

use super::{Control, InvalidImage, Overflow, Route, interrupted, invalid_image, overflow};
use crate::{auth::field, config::RESPONSES, stream::Decoder};
use anyhow::{Context, Result, bail, ensure};
use futures_util::{SinkExt, StreamExt};
use serde_json::{Value, json};
use std::{cell::RefCell, time::Duration};
use tokio_tungstenite::{
    client_async_tls,
    tungstenite::{Message, client::IntoClientRequest},
};

pub(super) fn enabled(route: &Route, setting: &Value) -> bool {
    if route.provider != RESPONSES || setting == false || setting == "off" {
        return false;
    }
    if setting == true || setting == "on" {
        return true;
    }
    reqwest::Url::parse(&route.base).is_ok_and(|url| url.host_str() == Some("api.openai.com"))
        && route
            .model
            .to_ascii_lowercase()
            .rsplit('/')
            .next()
            .and_then(|s| s.strip_prefix("gpt-"))
            .and_then(|s| s.split(['.', '-']).next()?.parse::<u32>().ok())
            .is_some_and(|n| n >= 6)
}

// The service has consumed a steer only after starting its continuation.
// Keep original queue order on a failed steer, a tool boundary or a disconnect.
struct Chain<'a> {
    control: &'a Control,
    waiting: Option<crate::terminal::Input>,
    prior: Vec<(Value, crate::terminal::Input)>,
}
impl Drop for Chain<'_> {
    fn drop(&mut self) {
        if let Some(text) = self.waiting.take() {
            self.control.unreserve(text)
        }
        for (_, text) in self.prior.drain(..).rev() {
            self.control.unreserve(text)
        }
    }
}

pub(super) async fn request(
    control: &Control,
    url: &str,
    token: Option<&str>,
    session: Option<&str>,
    body: &Value,
    continued: &RefCell<Vec<(Value, String)>>,
) -> Result<Option<Value>> {
    let cancel = async {
        loop {
            control.check()?;
            tokio::time::sleep(Duration::from_millis(30)).await;
        }
    };
    tokio::select! {
        value=exchange(control,url,token,session,body,continued)=>value,
        value=cancel=>value,
    }
}
async fn exchange(
    control: &Control,
    url: &str,
    token: Option<&str>,
    session: Option<&str>,
    body: &Value,
    continued: &RefCell<Vec<(Value, String)>>,
) -> Result<Option<Value>> {
    let url = url.replacen("http", "ws", 1);
    let mut req = url.into_client_request()?;
    if let Some(id) = session {
        req.headers_mut().insert("session_id", id.parse()?);
    }
    if let Some(key) = token {
        req.headers_mut()
            .insert("authorization", format!("Bearer {key}").parse()?);
    }
    let handshake = tokio::time::timeout(control.idle.min(Duration::from_secs(10)), async {
        let stream = super::proxy::connect(req.uri()).await?;
        Ok::<_, anyhow::Error>(client_async_tls(req, stream).await?)
    })
    .await;
    let mut socket = match handshake {
        Ok(Ok((socket, _))) => socket,
        // Authentication and throttling apply across transports. Let the
        // caller handle them before it considers an ordinary HTTP POST.
        Ok(Err(e))
            if matches!(e.downcast_ref::<tokio_tungstenite::tungstenite::Error>(),
            Some(tokio_tungstenite::tungstenite::Error::Http(reply))
            if matches!(reply.status().as_u16(),401|429|500..=599)) =>
        {
            return Err(e);
        }
        _ => return Ok(None),
    };
    let mut create = body.clone();
    let args = create.as_object_mut().context("Missing request body")?;
    args.remove("stream");
    args.remove("background");
    create["type"] = json!("response.create");
    socket
        .send(Message::text(create.to_string()))
        .await
        .map_err(|_| interrupted())?;
    let mut chain = Chain {
        control,
        waiting: None,
        prior: vec![],
    };
    let mut decoder = Decoder::default();
    let mut current = None::<String>;
    let mut completed = None::<Value>;
    let mut accepted = false;
    let mut blocked = false;
    let mut tick = tokio::time::interval(Duration::from_millis(30));
    let mut last = tokio::time::Instant::now();
    let mut progress = last;
    loop {
        let msg = tokio::select! {
            _=tick.tick()=>{
                if last.elapsed()>=control.idle || progress.elapsed()>=control.idle*4{return Err(interrupted())}
                if !blocked&&chain.waiting.is_none()&&completed.is_none()&&let Some(id)=&current&&let Some(text)=control.reserve(){
                    let steer=json!({"type":"response.steer","previous_response_id":id,"input":text.text});
                    chain.waiting=Some(text);
                    socket.send(Message::text(steer.to_string())).await.map_err(|_|interrupted())?;
                }
                continue;
            }
            m=socket.next()=>m.and_then(Result::ok).ok_or_else(interrupted)?,
        };
        if msg.is_close() {
            return Err(interrupted());
        }
        last = tokio::time::Instant::now();
        if !msg.is_text() {
            continue;
        }
        let event: Value = serde_json::from_str(msg.to_text()?)?;
        let kind = if !event["error"].is_null() {
            "error"
        } else {
            field(&event, "type").unwrap_or_default()
        };
        if matches!(kind, "ping" | "keepalive") {
            continue;
        }
        progress = last;
        match kind {
            "response.steer.accepted" => accepted = chain.waiting.is_some(),
            "response.steer.failed" => {
                blocked = true;
                accepted = false;
            }
            "response.created" => {
                if let Some(previous) = completed.take() {
                    ensure!(accepted, "Unexpected model continuation");
                    let text = chain.waiting.take().context("Missing queued message")?;
                    control.reset_stream();
                    crate::terminal::delivered(&text.text);
                    chain.prior.push((previous, text));
                    accepted = false;
                }
                current = field(&event["response"], "id").map(str::to_owned);
                decoder = Decoder::default();
            }
            "error" | "response.failed" => {
                let detail = super::failure::Detail::parse(
                    event["response"].get("error").unwrap_or(&event),
                )?;
                if detail.quota {
                    bail!("Provider has no credit or quota left.");
                }
                let error = event.to_string().to_ascii_lowercase();
                super::check_reasoning(&error)?;
                if invalid_image(&error) {
                    return Err(InvalidImage(reqwest::StatusCode::OK).into());
                }
                if overflow(&error) {
                    return Err(Overflow.into());
                }
                if detail.terminal() || detail.requires_advice() {
                    bail!("WebSocket model response failed")
                }
                return Err(super::Retry {
                    cause: super::Cause::Stream,
                    delay: detail.delay,
                    status: Some(200),
                    reason: "WebSocket model response failed".into(),
                }
                .into());
            }
            _ => {
                if let Some(data) = decoder.push(kind, &event, Some(control))? {
                    completed = Some(data)
                }
            }
        }
        if let Some(data) = &completed {
            let tool = data["output"]
                .as_array()
                .into_iter()
                .flatten()
                .any(|v| v["type"] == "function_call");
            if blocked || tool || chain.waiting.is_none() {
                *continued.borrow_mut() = chain
                    .prior
                    .drain(..)
                    .map(|(reply, input)| (reply, input.text))
                    .collect();
                return Ok(completed);
            }
        }
    }
}
