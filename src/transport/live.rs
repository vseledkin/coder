//! Responses WebSocket steering with ordered fallback to ordinary queued messages.

// Rust guideline compliant 2026-08-12

use super::{Control, InvalidImage, Overflow, Route, interrupted, invalid_image, overflow};
use crate::{auth::field, config::RESPONSES, stream::Decoder};
use anyhow::{Context, Result, bail, ensure};
use futures_util::{SinkExt, StreamExt};
use serde_json::{Value, json};
use std::time::Duration;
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

// Acknowledgements address sends in wire order, even for identical text.
// Only a new response consumes the accepted batch. Keep original inputs
// until the exchange succeeds so disconnects can restore the complete order.
struct Chain<'a> {
    control: &'a Control,
    sent: Vec<Option<crate::terminal::Input>>,
    acknowledged: usize,
    accepted: Vec<usize>,
    prior: Vec<(crate::agent::Turn, Vec<usize>)>,
}

impl Chain<'_> {
    fn acknowledge(&mut self, accepted: bool) {
        if self.acknowledged < self.sent.len() {
            if accepted {
                self.accepted.push(self.acknowledged);
            }
            self.acknowledged += 1;
        }
    }

    fn pending(&self) -> bool {
        self.acknowledged < self.sent.len() || !self.accepted.is_empty()
    }

    fn begin_continuation(&mut self, previous: Value) -> Result<()> {
        ensure!(!self.accepted.is_empty(), "Unexpected model continuation");
        let previous = crate::agent::decode_response(previous)?;
        let messages = self.accepted.iter().filter_map(|&i| self.sent[i].as_ref());
        self.control
            .continue_response(&previous.text, messages.map(|line| line.text.as_str()));
        self.prior
            .push((previous, std::mem::take(&mut self.accepted)));
        Ok(())
    }

    fn finish(&mut self, continued: &super::Continuations) {
        let mut output = continued.borrow_mut();
        for (response, batch) in self.prior.drain(..) {
            let mut messages = Vec::with_capacity(batch.len());
            for index in batch {
                let input = self.sent[index].take().expect("unique acknowledgement");
                messages.push(input);
            }
            output.push((response, messages));
        }
    }
}

impl Drop for Chain<'_> {
    fn drop(&mut self) {
        // A fragment after a continuation depends on messages that are going
        // back to the editor. It must not enter the interrupted session either.
        if !self.prior.is_empty() {
            self.control.discard_stream();
        }
        // Unconsumed entries include refused messages and steers sent at a tool call.
        self.control.unreserve(self.sent.drain(..).flatten());
    }
}

pub(super) async fn request(
    control: &Control,
    url: &str,
    token: Option<&str>,
    session: Option<&str>,
    body: &Value,
    continued: &super::Continuations,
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
    continued: &super::Continuations,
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
        Ok(Err(e)) if e.is::<super::Retry>() => return Err(e),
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
        sent: vec![],
        acknowledged: 0,
        accepted: vec![],
        prior: vec![],
    };
    let mut decoder = Decoder::default();
    let mut current = None::<String>;
    let mut completed = None::<Value>;
    let mut tick = tokio::time::interval(Duration::from_millis(30));
    let mut last = tokio::time::Instant::now();
    let mut progress = last;
    loop {
        let msg = tokio::select! {
            _=tick.tick()=>{
                if last.elapsed()>=control.idle || progress.elapsed()>=control.idle*4{return Err(interrupted())}
                if completed.is_none() && let Some(id) = &current && let Some(line) = control.reserve() {
                    let steer=json!({"type":"response.steer","previous_response_id":id,"input":line.prompt()});
                    chain.sent.push(Some(line));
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
            "response.steer.accepted" => chain.acknowledge(true),
            "response.steer.failed" => chain.acknowledge(false),
            "response.created" => {
                if let Some(previous) = completed.take() {
                    chain.begin_continuation(previous)?;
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
            if tool || !chain.pending() {
                chain.finish(continued);
                return Ok(completed);
            }
        }
    }
}
