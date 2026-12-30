//! Responses WebSocket steering with ordered fallback to ordinary queued messages.

// Rust guideline compliant 2026-08-12

use super::{Control, Route, interrupted};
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
    // Fallback evidence only. A successful release bills through the turns.
    reports: Vec<Value>,
    terminal: super::Capture,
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
        self.reports.extend(self.terminal.usage.take());
        let messages = self.accepted.iter().filter_map(|&i| self.sent[i].as_ref());
        self.control
            .continue_response(&previous.text, messages.map(|line| line.text.as_str()));
        self.prior
            .push((previous, std::mem::take(&mut self.accepted)));
        Ok(())
    }

    fn abandon(&mut self, error: anyhow::Error) -> anyhow::Error {
        // An unreported refusal is still an unknown call. When a predecessor
        // has a bill, this wrapper (not the normal refusal path) owns both.
        if self.terminal.usage.is_none()
            && !self.reports.is_empty()
            && error.is::<crate::agent::Refusal>()
        {
            self.reports.push(Value::Null);
        }
        self.reports.extend(self.terminal.usage.take());
        // A terminal held for an acknowledgement is not publishable text.
        if self.prior.is_empty() && (!self.reports.is_empty() || self.pending()) {
            self.control.discard_stream();
        }
        if self.reports.is_empty() {
            return error;
        }
        super::Reported {
            reports: std::mem::take(&mut self.reports),
            plan_limit: error.is::<super::PlanLimit>(),
            refusal: error.downcast::<crate::agent::Refusal>().ok(),
            status: None,
        }
        .into()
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
    workspace: Option<&str>,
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
    // Cancellation drops exchange. Keep both the reserved inputs and terminal
    // evidence in this attempt, outside either branch of the select.
    let mut chain = Chain {
        control,
        sent: vec![],
        acknowledged: 0,
        accepted: vec![],
        prior: vec![],
        reports: vec![],
        terminal: super::Capture {
            enabled: true,
            ..Default::default()
        },
    };
    let result = tokio::select! {
        value=exchange(&mut chain,url,token,workspace,session,body,continued)=>value,
        value=cancel=>value,
    };
    result.map_err(|error| chain.abandon(error))
}

// One decoder per response, one set of retired names per socket. A gateway
// may omit IDs, but every supplied alias must agree before any UI mutation.
#[derive(Default)]
struct Slot {
    created: bool,
    current: Option<String>,
    ended: std::collections::HashSet<String>,
    completed: Option<Value>,
    // Only a held, explicitly named reply without usage can be enriched.
    unreported: Option<Value>,
    decoder: Decoder,
}

fn response_id(event: &Value) -> Result<Option<&str>> {
    fn read(v: &Value) -> Result<&str> {
        v.as_str()
            .filter(|s| !s.trim().is_empty())
            .context("Invalid response ID")
    }
    let inner = event["response"].get("id").map(read).transpose()?;
    let outer = event.get("response_id").map(read).transpose()?;
    ensure!(
        inner.zip(outer).is_none_or(|(a, b)| a == b),
        "Conflicting response IDs"
    );
    Ok(inner.or(outer))
}

// Compare the original envelopes, not the decoder's assembled output. A
// repeated completion is never a new turn. Only the bill may be new.
fn without_usage(mut event: Value) -> Value {
    if let Some(body) = event["response"].as_object_mut() {
        body.remove("usage");
    }
    if let Some(outer) = event.as_object_mut() {
        outer.remove("usage");
    }
    event
}

impl Slot {
    fn ingest(&mut self, chain: &mut Chain<'_>, kind: &str, event: &Value) -> Result<()> {
        let id = response_id(event)?;
        if let Some(bare) = &self.unreported
            && id.is_some()
            && matches!(kind, "response.completed" | "response.incomplete")
            && *bare == without_usage(event.clone())
        {
            chain.terminal.note(event);
            bail!("Repeated model completion");
        }
        ensure!(
            id.is_none_or(|key| !self.ended.contains(key)),
            "Repeated response ID"
        );
        if kind == "response.created" {
            ensure!(event["response"].is_object(), "Missing created response");
            if let Some(previous) = self.completed.take() {
                chain.begin_continuation(previous)?;
            } else {
                ensure!(!self.created, "Unexpected response creation");
            }
            self.created = true;
            self.current = id.map(str::to_owned);
            self.unreported = None;
            self.decoder = Decoder::default();
            return Ok(());
        }
        ensure!(
            self.completed.is_none(),
            "Unexpected frame after model completion"
        );
        ensure!(
            id.zip(self.current.as_deref()).is_none_or(|(a, b)| a == b),
            "Unexpected response ID"
        );
        ensure!(
            kind == "error" || kind.starts_with("response."),
            "Unexpected model stream event"
        );
        if matches!(
            kind,
            "response.completed"
                | "response.incomplete"
                | "response.failed"
                | "response.cancelled"
                | "error"
        ) {
            if let Some(key) = id.or(self.current.as_deref()) {
                self.ended.insert(key.to_owned());
            }
            chain.terminal.note(event);
            if matches!(kind, "response.failed" | "error") {
                return super::failure::reply(event, None);
            }
            if kind == "response.cancelled" {
                bail!("Model response cancelled");
            }
            let body = &event["response"];
            if body["status"] == "failed" {
                super::failure::Detail::parse(body)?;
                bail!("Model response failed");
            }
            if !body["error"].is_null() {
                return super::failure::reply(body, None);
            }
        }
        if let Some(mut data) = self.decoder.push(kind, event, Some(chain.control))? {
            if let Some(usage) = &chain.terminal.usage
                && data["usage"] != *usage
            {
                data["usage"] = usage.clone();
            }
            if chain.pending()
                && id.is_some()
                && event["response"]["usage"].is_null()
                && event["usage"].is_null()
            {
                self.unreported = Some(without_usage(event.clone()));
            }
            self.completed = Some(data);
        }
        Ok(())
    }
}

async fn exchange(
    chain: &mut Chain<'_>,
    url: &str,
    token: Option<&str>,
    workspace: Option<&str>,
    session: Option<&str>,
    body: &Value,
    continued: &super::Continuations,
) -> Result<Option<Value>> {
    let control = chain.control;
    let url = url.replacen("http", "ws", 1);
    let mut req = url.into_client_request()?;
    if let Some(id) = session {
        req.headers_mut().insert("session_id", id.parse()?);
    }
    if let Some(account) = workspace {
        req.headers_mut()
            .insert("chatgpt-account-id", account.parse()?);
        req.headers_mut().insert("originator", "coder".parse()?);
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
    let mut slot = Slot::default();
    let mut tick = tokio::time::interval(Duration::from_millis(30));
    let mut last = tokio::time::Instant::now();
    let mut progress = last;
    loop {
        let msg = tokio::select! {
            _=tick.tick()=>{
                if last.elapsed()>=control.idle || progress.elapsed()>=control.idle*4{return Err(interrupted())}
                control.check()?;
                if slot.completed.is_none() && let Some(id) = &slot.current && let Some(line) = control.reserve() {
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
        // A rejected steer often carries an error object. It acknowledges
        // one queued message and does not invalidate the current response.
        let kind = match field(&event, "type") {
            Some(kind @ ("response.steer.failed" | "response.steer.accepted")) => kind,
            _ if !event["error"].is_null() => "error",
            kind => kind.unwrap_or_default(),
        };
        if matches!(kind, "ping" | "keepalive") {
            continue;
        }
        progress = last;
        match kind {
            "response.steer.accepted" => chain.acknowledge(true),
            "response.steer.failed" => chain.acknowledge(false),
            _ => {
                if let Err(error) = slot.ingest(chain, kind, &event) {
                    control.discard_stream();
                    return Err(error);
                }
            }
        }
        if let Some(data) = &slot.completed {
            let tool = data["output"]
                .as_array()
                .into_iter()
                .flatten()
                .any(|v| v["type"] == "function_call");
            if tool || !chain.pending() {
                // Cancellation observed before this point restores inputs and
                // accounts held reports instead of releasing continuations.
                control.check()?;
                chain.finish(continued);
                return Ok(slot.completed);
            }
        }
    }
}
