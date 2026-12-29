//! Headless model turns with provider-native history and one optional shell tool.

// Rust guideline compliant 2026-08-12

mod admission;
#[cfg(test)]
mod conformance;
pub(crate) mod context;
#[cfg(test)]
#[path = "../benchmarks/context_bench.rs"]
mod context_bench;
pub(crate) mod loopback;
mod options;
pub(crate) mod planner;
#[cfg(test)]
pub(crate) mod tool_cut;
#[cfg(test)]
pub(crate) use loopback::foreground::submitted;
#[cfg(test)]
use loopback::foreground::{Point as TracePoint, mark as trace_mark};

use crate::{
    auth::{Store, field},
    config::{ANTHROPIC, CHAT, RESPONSES, Route},
    oauth::OpenAi,
    progress::{self, Reminder},
    sdk,
    session::Session,
    shell,
    transport::{InvalidInput, Transport},
};
use crate::{control::Control, transport::Overflow};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{collections::HashSet, time::Instant};

pub fn models(store: &Store, route: &Route, oauth: &OpenAi, metadata: bool) -> Result<()> {
    if metadata {
        let rows = visible_models(store, route, oauth)?;
        let public: Vec<_> = rows
            .iter()
            .map(|(id, row)| {
                let mut fields = crate::catalog::metadata::public_fields(row);
                fields["id"] = json!(id);
                fields
            })
            .collect();
        ui_println!("{}", json!(public));
        return Ok(());
    }
    for (id, name) in discover_models(store, route, oauth)? {
        match name {
            Some(name) if name != id => ui_println!("{id}  ({name})"),
            _ => ui_println!("{id}"),
        }
    }
    Ok(())
}
pub(crate) fn discover_models(
    store: &Store,
    route: &Route,
    oauth: &OpenAi,
) -> Result<Vec<(String, Option<String>)>> {
    Ok(visible_models(store, route, oauth)?
        .into_iter()
        .map(|(id, row)| (id, crate::catalog::discovered_name(&row)))
        .collect())
}

fn visible_models(store: &Store, route: &Route, oauth: &OpenAi) -> Result<Vec<(String, Value)>> {
    let route = route.discovery();
    let scope = crate::transport::model_scope(store, &route);
    if route.mode == "google" {
        sdk::google_ready()?;
        bail!(
            "Vertex AI does not list models here. Enter a model ID such as google/gemini-4-neon or claude-opus-5-5."
        );
    }
    let http = Transport::new(store, &route, oauth, None)?;
    let items = if route.provider == ANTHROPIC {
        crate::catalog::anthropic_models(&http)?
    } else {
        let mut result = if route.provider == "copilot" {
            sdk::invoke(store, json!({"operation":"models"}), false)?
        } else {
            http.request("/models", None, None)?
        };
        crate::catalog::take_models(&mut result)?
    };
    if scope == crate::transport::model_scope(store, &route)
        && let Err(error) = crate::catalog::discovered(store, &scope, &items)
    {
        ui_eprintln!("Could not save model metadata: {error}");
    }
    let mut names = vec![];
    for item in items {
        if item.get("visibility").is_some_and(|v| v != "list") {
            continue;
        }
        if let Some(id) = field(&item, "slug").or_else(|| field(&item, "id"))
            && !id.chars().any(char::is_control)
        {
            names.push((id.to_string(), item));
        }
    }
    Ok(names)
}

#[derive(Debug)]
pub(crate) struct Refusal(Value);

impl std::fmt::Display for Refusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Model declined the task")
    }
}
impl std::error::Error for Refusal {}

#[derive(Debug)]
pub(crate) enum Limit {
    Turns(u32),
    Cost(f64),
}

impl std::fmt::Display for Limit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Turns(n) => write!(f, "Reached --max-turns {n} without a final answer"),
            Self::Cost(cap) => write!(f, "Reached cost limit of ${cap}"),
        }
    }
}
impl std::error::Error for Limit {}

fn context_full(session: &Session) -> String {
    let meta = session.meter.meta();
    let window = meta["context_window"]
        .as_u64()
        .map(|tokens| format!(" of {} tokens", crate::history::grouped(tokens)))
        .unwrap_or_default();
    let last = crate::history::grouped(meta["last_context_tokens"].as_u64().unwrap_or_default());
    format!(
        "The conversation exceeds the context window{window}. The last request used {last} input tokens."
    )
}

/// Classify a stopped turn independently of its user-facing error message.
pub(crate) fn stop_status(error: &anyhow::Error) -> &'static str {
    match error.downcast_ref::<Limit>() {
        Some(Limit::Turns(_)) => "stopped_max_turns",
        Some(Limit::Cost(_)) => "stopped_max_cost",
        None if error.is::<crate::transport::PlanLimit>() => "stopped_usage_limit",
        None if error.is::<Refusal>() => "stopped_refusal",
        None if error.is::<Overflow>() => "context_full",
        None => "error",
    }
}

pub(crate) struct Turn {
    usage: Value,
    cutoff: Option<Value>,
    items: Vec<Value>,
    calls: Vec<Call>,
    pub(crate) text: String,
}

impl Turn {
    fn record_cutoff(&mut self, route: &Route) -> Result<()> {
        if let Some(details) = &self.cutoff {
            let details = String::from_utf8(crate::trace::wire::bytes(details)?)?;
            let text = format!("[harness] the model response was cut off: {details}");
            crate::session::note(&mut self.items, route, &text);
        }
        Ok(())
    }
}

struct Call {
    id: String,
    name: String,
    args: String,
    incomplete: bool,
}

fn call(v: &Value, id_key: &str) -> Result<Call> {
    let function = v.get("function").unwrap_or(v);
    Ok(Call {
        incomplete: matches!(
            field(v, "status"),
            Some("incomplete" | "in_progress" | "failed")
        ),
        id: field(v, id_key).context("Missing tool call ID")?.into(),
        name: field(function, "name").context("Missing tool name")?.into(),
        args: if let Some(input) = function.get("input") {
            input.to_string()
        } else {
            field(function, "arguments").unwrap_or("{}").into()
        },
    })
}

// Keep a completed provider reply intact until the caller can record usage.
// A refusal or invalid payload can still carry a billable charge.
enum ProviderReply {
    Responses(Value),
    Chat(Value),
    Copilot(Value),
    Anthropic(Value, usize),
}

impl ProviderReply {
    fn usage(&self) -> &Value {
        match self {
            Self::Responses(v) | Self::Chat(v) | Self::Copilot(v) | Self::Anthropic(v, _) => {
                &v["usage"]
            }
        }
    }

    // Keep only the category and the number of discarded blocks. Refused
    // text and tool payloads must never enter the public journal.
    fn refusal_metadata(&self) -> (Option<String>, usize) {
        let (details, output) = match self {
            Self::Responses(v) | Self::Copilot(v) => (&v["refusal"], &v["output"]),
            Self::Chat(v) => (&Value::Null, &v["choices"][0]["message"]),
            Self::Anthropic(v, _) => (&v["stop_details"], &v["content"]),
        };
        let category = field(details, "category")
            .filter(|name| {
                name.len() <= 64
                    && name
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_'))
            })
            .map(str::to_owned);
        (
            category,
            output
                .as_array()
                .map_or_else(|| usize::from(output.is_object()), Vec::len),
        )
    }

    fn decode(self, history: &[Value], ends: &mut Vec<usize>) -> Result<Turn> {
        match self {
            Self::Responses(data) => decode_response(data),
            Self::Chat(data) => decode_chat(data, history),
            Self::Copilot(data) => decode_copilot(data),
            Self::Anthropic(data, length) => {
                let turn = decode_anthropic(data)?;
                ends.push(length);
                if ends.len() > 3 {
                    ends.remove(0);
                }
                Ok(turn)
            }
        }
    }
}

/// Consume before any fallible writes. No success decoder, tool reservation,
/// repair, or deferred cleanup owns this same response.
fn failed_request<T>(
    s: &mut Session,
    route: &Route,
    control: &Control,
    error: anyhow::Error,
) -> Result<T> {
    let report = error.downcast::<crate::transport::Reported>()?;
    for usage in &report.reports {
        s.account(route, usage, None)?;
    }
    s.save_meta("running")?;
    control.check()?;
    if report.plan_limit {
        return Err(crate::transport::PlanLimit.into());
    }
    if let Some(refusal) = report.refusal {
        // Restore the typed stop outside the decoder billing path.
        return Err(refusal.into());
    }
    bail!("{report}")
}

fn request(
    http: &Transport,
    history: &[Value],
    instructions: &str,
    tools: &[Value],
    cwd: &std::path::Path,
    ends: &[usize],
) -> Result<ProviderReply> {
    let r = http.route;
    match r.provider.as_str() {
        RESPONSES => {
            let plan = crate::transport::uses_plan(http.store, r);
            let body = responses_body(http, history, instructions, tools, plan);
            #[cfg(test)]
            if let Some(data) = tool_cut::returned::reply(http, &body) {
                return Ok(ProviderReply::Responses(data));
            }
            let header = http.cache_key.then(|| http.session_id.to_string());
            http.request("/responses", Some(&body), header.as_deref())
                .map(ProviderReply::Responses)
        }
        CHAT => {
            let body = chat_body(http, history, instructions, tools);
            http.chat_request(body).map(ProviderReply::Chat)
        }
        "copilot" => {
            ensure!(
                r.own() && r.mode == "auto",
                "Copilot uses the official SDK endpoint and sign-in"
            );
            let body = json!({"operation":"call","model":r.model,
                "prompt":instructions,"items":history,"tools":tools,"effort":r.effort});
            http.copilot_request(&body).map(ProviderReply::Copilot)
        }
        ANTHROPIC => anthropic(http, history, instructions, tools, cwd, ends),
        _ => bail!("Unsupported provider"),
    }
}

fn responses_body(
    http: &Transport,
    history: &[Value],
    instructions: &str,
    tools: &[Value],
    plan: bool,
) -> Value {
    let r = http.route;
    let mut body = json!({"model":http.deployment,"instructions":instructions,"input":history,"tools":tools,
        "parallel_tool_calls":http.summary_cap.is_some() || http.parallel_tools,"reasoning":{"effort":r.effort},"store":false,
        "include":["reasoning.encrypted_content"],"stream":http.stream || plan});
    if http.cache_key {
        body["prompt_cache_key"] = json!(http.session_id.simple().to_string());
    }
    // Edited and resumed histories can contain IDs scoped to an old connection.
    if let Some(items) = body["input"].as_array_mut() {
        items.retain_mut(|v| {
            crate::conversion::response_images(v);
            if v["type"] == "reasoning" && field(v, "encrypted_content").is_none() {
                return false;
            }
            if matches!(
                field(v, "type"),
                Some("message" | "reasoning" | "function_call")
            ) && let Some(obj) = v.as_object_mut()
            {
                obj.remove("id");
            }
            true
        });
    }
    if let Some(tier) = &http.service_tier {
        body["service_tier"] = json!(tier);
    }
    if let Some(summary) = &http.reasoning_summary {
        body["reasoning"]["summary"] = json!(summary);
    }
    if !plan && let Some(cap) = http.summary_cap.or(http.output_cap) {
        body["max_output_tokens"] = json!(cap);
    }
    body
}

fn reply_text(content: &Value) -> String {
    if let Some(text) = content.as_str() {
        return text.to_owned();
    }
    content
        .as_array()
        .into_iter()
        .flatten()
        .filter(|part| matches!(field(part, "type"), Some("text" | "output_text")))
        .filter_map(|part| field(part, "text"))
        .collect()
}

pub(crate) fn decode_response(mut data: Value) -> Result<Turn> {
    ensure!(
        matches!(field(&data, "status"), Some("completed" | "incomplete")),
        "Model response failed"
    );
    if !data["refusal"].is_null() {
        return Err(Refusal(data["usage"].take()).into());
    }
    let mut turn = Turn {
        cutoff: (data["status"] == "incomplete").then(|| data["incomplete_details"].take()),
        usage: data["usage"].take(),
        items: Vec::new(),
        calls: Vec::new(),
        text: String::new(),
    };
    for mut item in data["output"]
        .as_array_mut()
        .context("Missing response output")?
        .drain(..)
    {
        match field(&item, "type") {
            Some("message") if item["role"] == "user" => {}
            Some("message") => {
                let content = &item["content"];
                ensure!(
                    content.is_array() || content.is_string(),
                    "Missing message content"
                );
                if crate::stream::refused(&item) {
                    return Err(Refusal(turn.usage).into());
                }
                turn.text.push_str(&reply_text(content));
                if item["role"].is_null() {
                    item["role"] = json!("assistant");
                }
                // Keep the local ID for replay. The request builder removes
                // connection-specific IDs before sending a store=false request.
                let fields = item.as_object_mut().context("Invalid message")?;
                fields.entry("id").or_insert(Value::Null);
                fields.retain(|key, _| matches!(key.as_str(), "type" | "role" | "id" | "content"));
            }
            Some("reasoning") if field(&item, "encrypted_content").is_none() => continue,
            Some("reasoning") => {
                item.as_object_mut()
                    .context("Invalid reasoning item")?
                    .retain(|key, _| {
                        matches!(
                            key.as_str(),
                            "type" | "id" | "summary" | "encrypted_content" | "content"
                        )
                    });
            }
            Some("function_call") => {
                turn.calls.push(call(&item, "call_id")?);
                item.as_object_mut()
                    .context("Invalid function call")?
                    .retain(|key, _| {
                        matches!(
                            key.as_str(),
                            "type" | "id" | "call_id" | "name" | "arguments"
                        )
                    });
            }
            // Provider-hosted tools can have their own typed output items.
            Some(_) => {}
            None => continue,
        }
        turn.items.push(item);
    }
    Ok(turn)
}

fn chat_body(http: &Transport, history: &[Value], instructions: &str, tools: &[Value]) -> Value {
    let r = http.route;
    let messages = crate::chat::messages(r, history, instructions, &http.send_reasoning);
    let mut body = json!({"model":http.deployment,"messages":messages,"stream":http.stream});
    // Background previews never account usage. Avoid a second request
    // when a gateway rejects the optional streaming usage field.
    let preview = http.control.is_none() && http.summary_cap.is_some();
    if http.stream && !preview {
        body["stream_options"] = json!({"include_usage":true});
    }
    body["tools"] = Value::Array(tools.iter().map(|tool|json!({
        "type":"function","function":{"name":tool["name"],"description":tool["description"],"parameters":tool["parameters"]}
    })).collect());
    if let Some(cap) = http.summary_cap.or(http.output_cap) {
        body[crate::chat::cap_key(r)] = json!(cap);
    }
    crate::catalog::chat_reasoning(r, &mut body);
    if let Some(extra) = http.request_extra.as_object() {
        for (key, value) in extra {
            if options::allowed(key, http.summary_cap.is_some()) {
                body[key] = value.clone();
            }
        }
    }
    body
}

fn decode_copilot(mut result: Value) -> Result<Turn> {
    let usage = result["usage"].take();
    if !result["refusal"].is_null() {
        return Err(Refusal(usage).into());
    }
    let cutoff = match field(&result, "status") {
        Some("completed") => None,
        Some("incomplete") => Some(result["incomplete_details"].take()),
        _ => bail!("Incomplete Copilot reply"),
    };
    ensure!(
        result["output"]["role"] == "assistant",
        "Invalid Copilot reply"
    );
    chat_turn(result["output"].take(), usage, cutoff)
}

fn decode_chat(mut data: Value, history: &[Value]) -> Result<Turn> {
    let choice = data["choices"]
        .get_mut(0)
        .context("Missing chat completion")?;
    if choice["finish_reason"] == "content_filter" || field(&choice["message"], "refusal").is_some()
    {
        return Err(Refusal(data["usage"].take()).into());
    }
    let cutoff = match field(choice, "finish_reason") {
        Some("length") => Some(json!({"reason":"length"})),
        Some("stop" | "tool_calls") => None,
        _ => bail!("Incomplete chat completion"),
    };
    let raw = &mut choice["message"];
    ensure!(raw.is_object(), "Missing chat message");
    let mut message = json!({"role":"assistant","content":""});
    if raw["content"].is_string() || raw["content"].as_array().is_some_and(|v| !v.is_empty()) {
        message["content"] = raw["content"].take();
    }
    if let Some(reason) = field(raw, "reasoning_content").or_else(|| field(raw, "reasoning")) {
        message["reasoning_content"] = json!(reason);
    }
    for key in ["reasoning_details", "tool_calls"] {
        if raw[key].as_array().is_some_and(|v| !v.is_empty()) {
            message[key] = raw[key].take();
        }
    }
    crate::chat::fill_call_ids(history, &mut message);
    chat_turn(message, data["usage"].take(), cutoff)
}

fn chat_turn(message: Value, usage: Value, cutoff: Option<Value>) -> Result<Turn> {
    let calls = message["tool_calls"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|v| call(v, "id"))
        .collect::<Result<_>>()?;
    let text = reply_text(&message["content"]);
    Ok(Turn {
        usage,
        cutoff,
        items: vec![message],
        calls,
        text,
    })
}

fn anthropic_body(
    http: &Transport,
    history: &[Value],
    instructions: &str,
    tools: &[Value],
    cwd: &std::path::Path,
    ends: &[usize],
) -> (Value, usize) {
    let r = http.route;
    let model = crate::anthropic::model_name(&r.model);
    let legacy = crate::anthropic::legacy(&model);
    let cap = http
        .summary_cap
        .or(http.output_cap)
        .unwrap_or(if legacy { 64000 } else { 128000 });
    let messages = crate::anthropic::messages(history, &model, cwd);
    let length = messages.len();
    let mut body = json!({"model":http.deployment,"system":instructions,"max_tokens":cap,"stream":http.stream});
    body["messages"] = Value::Array(messages);
    crate::anthropic::cache(&mut body, ends);
    body["tools"] = Value::Array(
        tools
            .iter()
            .map(|tool| {
                json!({
                    "name":tool["name"],"description":tool["description"],
                    "input_schema":tool["parameters"],"eager_input_streaming":true
                })
            })
            .collect(),
    );
    if !legacy {
        if matches!(r.effort.as_str(), "none" | "off") {
            body["thinking"] = json!({"type":"disabled"});
        } else {
            body["thinking"] = json!({"type":"adaptive"});
            if http.reasoning_summary.is_some() {
                body["thinking"]["display"] = json!("summarized");
            }
            body["output_config"] = json!({"effort":r.effort});
        }
    }
    if !http.parallel_tools && http.summary_cap.is_none() {
        body["tool_choice"] = json!({"type":"auto","disable_parallel_tool_use":true});
    }
    (body, length)
}

fn anthropic(
    http: &Transport,
    history: &[Value],
    instructions: &str,
    tools: &[Value],
    cwd: &std::path::Path,
    ends: &[usize],
) -> Result<ProviderReply> {
    let r = http.route;
    let (mut body, length) = anthropic_body(http, history, instructions, tools, cwd, ends);
    let path = if r.mode == "google" {
        body.as_object_mut()
            .context("Invalid request")?
            .remove("model");
        body["anthropic_version"] = json!("vertex-2023-10-16");
        let method = if http.stream {
            "streamRawPredict"
        } else {
            "rawPredict"
        };
        format!("/publishers/anthropic/models/{}:{method}", r.model)
    } else {
        "/v1/messages".to_owned()
    };
    let data = http.request(&path, Some(&body), None)?;
    Ok(ProviderReply::Anthropic(data, length))
}

fn decode_anthropic(mut result: Value) -> Result<Turn> {
    if result["stop_reason"] == "refusal" {
        return Err(Refusal(result["usage"].clone()).into());
    }
    let cutoff = match field(&result, "stop_reason") {
        Some(reason @ ("max_tokens" | "model_context_window_exceeded")) => {
            let mut details = json!({"reason":reason});
            if !result["stop_details"].is_null() {
                details["stop_details"] = result["stop_details"].clone();
            }
            Some(details)
        }
        Some("end_turn" | "stop_sequence" | "tool_use") => None,
        _ => bail!("Incomplete Messages response"),
    };
    let mut turn = Turn {
        usage: result["usage"].take(),
        cutoff,
        items: Vec::new(),
        calls: vec![],
        text: String::new(),
    };
    let cut_tools = result["stop_reason"] == "max_tokens";
    let blocks = result["content"]
        .as_array_mut()
        .context("Missing Messages content")?;
    for part in blocks.iter_mut() {
        part.as_object_mut()
            .context("Invalid Messages block")?
            .retain(|_, v| !v.is_null());
        if part["type"] == "tool_use" {
            let mut tool = call(part, "id")?;
            tool.incomplete |= cut_tools;
            turn.calls.push(tool);
        }
        if part["type"] == "text"
            && let Some(text) = field(part, "text")
        {
            turn.text.push_str(text);
        }
    }
    if !blocks.is_empty() {
        let mut message = json!({"role":"assistant"});
        message["content"] = result["content"].take();
        turn.items.push(message);
    }
    Ok(turn)
}

pub fn check_cost(session: &Session, control: &Control) -> Result<()> {
    use admission::Decision;
    let cap = control.cost_limit;
    let spent = session.meter.limit_cost();
    let decision = admission::decide(cap, spent);
    #[cfg(test)]
    loopback::foreground::cost(session, control, cap, spent, &decision);
    match decision {
        Decision::Allow => Ok(()),
        Decision::Unknown => bail!("Cannot enforce a cost limit without pricing and usage"),
        Decision::Reached(cap) => Err(Limit::Cost(cap).into()),
    }
}

/// Run an isolated, tool-free request without mutating the conversation.
pub(crate) fn preview(
    store: &Store,
    client: &reqwest::blocking::Client,
    route: &Route,
    options: &Value,
    control: &Control,
    instructions: &str,
    text: &str,
) -> Result<String> {
    control.check()?;
    let oauth = OpenAi::new(client);
    let mut http = Transport::new(store, route, &oauth, None)?;
    http.preview = Some(control);
    http.configure_request(options);
    http.summary_cap = Some(512);
    let input = [crate::session::message(&route.provider, "user", text)];
    let result = request(
        &http,
        &input,
        instructions,
        &[],
        std::path::Path::new("."),
        &[],
    )?
    .decode(&input, &mut Vec::new())?;
    control.check()?;
    ensure!(result.cutoff.is_none(), "Incomplete preview response");
    ensure!(result.calls.is_empty(), "Unexpected tool call");
    Ok(result.text)
}

/// The durable intent precedes transport. Settlement consumes this attempt
/// exactly once, including when the transport returned a billable error.
pub(crate) struct SummaryAttempt {
    id: crate::usage::SummaryId,
    result: Result<ProviderReply>,
    submission: crate::transport::Submission,
}

pub(crate) struct SummaryReply(ProviderReply);

impl SummaryAttempt {
    pub(crate) fn send(
        http: &mut Transport<'_>,
        session: &mut Session,
        input: &[Value],
        system: &str,
        cap: u64,
        prompt_hash: &str,
    ) -> Result<Self> {
        let id = session.submit_summary(prompt_hash)?;
        http.submission
            .replace(crate::transport::Submission::Unsent);
        http.summary_cap = Some(cap);
        let result = request(http, input, system, &[], &session.record.cwd, &[]);
        http.summary_cap = None;
        session.meter.observe(http.timing.take());
        Ok(Self {
            id,
            result,
            submission: http.submission.take(),
        })
    }

    pub(crate) fn sent(&self) -> bool {
        self.result.is_ok() || !matches!(self.submission, crate::transport::Submission::Unsent)
    }

    pub(crate) fn reported(&self) -> bool {
        self.result.is_ok() || matches!(self.submission, crate::transport::Submission::Reported(_))
    }

    pub(crate) fn settle(self, session: &mut Session, route: &Route) -> Result<SummaryReply> {
        use crate::transport::Submission;
        match self.result {
            Ok(reply) => {
                session.account(route, reply.usage(), Some(self.id))?;
                Ok(SummaryReply(reply))
            }
            Err(error) => {
                match self.submission {
                    Submission::Unsent | Submission::Rejected => session.reject_summary()?,
                    Submission::Uncertain => session.uncertain_summary(self.id)?,
                    Submission::Reported(usage) => session.account(route, &usage, Some(self.id))?,
                }
                Err(error)
            }
        }
    }
}

impl SummaryReply {
    pub(crate) fn decode(self, input: &[Value]) -> Result<String> {
        let turn = self.0.decode(input, &mut Vec::new())?;
        ensure!(
            turn.cutoff.is_none() && turn.calls.is_empty() && progress::visible(&turn.text),
            "Invalid summary response"
        );
        Ok(turn.text.trim().to_string())
    }
}

// Remove provider-specific reasoning before saving a pending tool call,
// so recovery and replay see exactly the same assistant history.
fn omit_reasoning(items: &mut Vec<Value>, provider: &str) {
    match provider {
        RESPONSES => items.retain(|item| item["type"] != "reasoning"),
        ANTHROPIC => {
            items.retain_mut(|item| {
                if let Some(parts) = item["content"].as_array_mut() {
                    parts.retain(|part| {
                        !matches!(
                            part["type"].as_str(),
                            Some("thinking" | "redacted_thinking")
                        )
                    });
                    return !parts.is_empty();
                }
                true
            });
        }
        _ => {
            for item in items {
                if let Some(fields) = item.as_object_mut() {
                    for key in ["reasoning", "reasoning_content", "reasoning_details"] {
                        fields.remove(key);
                    }
                }
            }
        }
    }
}

fn deliver_queue(
    control: &Control,
    session: &mut Session,
    store: &Store,
    settings: &Value,
    route: &Route,
) -> Result<bool> {
    let mut lines = control.steering().into_iter();
    let mut sent = false;
    while let Some(line) = lines.next() {
        if let Err(error) = control
            .check()
            .and_then(|()| session.submit_queued(store, settings, route, &line, false))
        {
            control.unreserve(std::iter::once(line).chain(lines));
            return Err(error);
        }
        crate::terminal::delivered(&line.text);
        sent = true;
    }
    Ok(sent)
}

#[cfg(test)]
pub(crate) fn prebusy_continue(
    session: &mut Session,
    route: &Route,
    control: &Control,
) -> Result<bool> {
    continue_goal(session, route, control)
}

// Both interpreters call this only after finalizing the previous view and
// checking their remaining turn allowance. Never consume a queued prompt.
fn continue_goal(session: &mut Session, route: &Route, control: &Control) -> Result<bool> {
    #[cfg(test)]
    trace_mark(session, TracePoint::Consider, 0);
    #[cfg(test)]
    let _decision = loopback::foreground::watch(control);
    let waiting = control.goal_waiting();
    let active = !waiting && session.goal.as_ref().is_some_and(crate::goal::Goal::active);
    #[cfg(test)]
    control.observe_goal(|p| {
        assert_eq!(p.queue.unwrap()[4], 1 + u64::from(waiting));
        assert_eq!(p.check, 0);
        p.active = (!waiting).then_some(active);
    });
    if !active {
        #[cfg(test)]
        trace_mark(session, TracePoint::Declined, 0);
        return Ok(false);
    }
    // Sample this allocation before checking generic cancellation. A busy
    // stop must still report Interrupted; an earlier stop can only veto
    // the next reminder because begin() reset the generic flag.
    let permitted = session
        .goal
        .as_ref()
        .is_some_and(crate::goal::Goal::can_continue);
    control.check()?;
    if !permitted {
        #[cfg(test)]
        trace_mark(session, TracePoint::Declined, 0);
        return Ok(false);
    }
    check_cost(session, control)?;
    let note = session
        .goal
        .as_mut()
        .context("Missing active goal")?
        .continuation();
    let saved = session.reminder(route, &note, json!({"type":"goal_continuation"}));
    #[cfg(test)]
    control.observe_goal(|p| {
        assert!(matches!(p.price, Some((1, _, _))));
        p.saved = Some(saved.is_ok());
    });
    saved?;
    #[cfg(test)]
    trace_mark(session, TracePoint::Saved, 0);
    Ok(true)
}

fn prepare_context(session: &mut Session, policy: context::Policy) {
    context::start_task(session, policy);
    if !policy.host()
        && let Some(meta) = session.extra.as_object_mut()
    {
        meta.remove("core_anchor");
    }
    if !policy.notes()
        && let Some(meta) = session.extra.as_object_mut()
    {
        meta.remove("context_memory");
    }
}

pub fn run(
    store: &Store,
    settings: &Value,
    route: &Route,
    oauth: &OpenAi,
    session: &mut Session,
    limit: u32,
    control: &Control,
) -> Result<String> {
    ensure!(!route.model.is_empty(), "Set --model");
    let mut http = Transport::new(store, route, oauth, Some(control))?;
    http.configure_session(session)?;
    let policy = control.context_policy;
    prepare_context(session, policy);
    let projected = policy != context::Policy::Full;
    let pursuing = session.goal.as_ref().is_some_and(crate::goal::Goal::active);
    // Goal charges must settle before admitting the next provider request.
    if !projected && !pursuing {
        http.configure_steering(&session.record.config["mid_turn_steering"]);
    } else {
        // Queued prompts must enter the journal before their projection is built.
        http.configure_steering(&Value::Bool(false));
    }
    let mut recall = false;
    let mut recalled = false;
    let mut tools = if session.record.agent {
        vec![shell::spec()]
    } else {
        vec![]
    };
    if pursuing {
        tools.extend(crate::goal::tools());
    }
    let mut seen = HashSet::new();
    let mut empty = 0;
    let mut compacted = false;
    let mut progress = (session.record.agent && session.record.config["progress_updates"] == true)
        .then(|| Reminder::new(Instant::now()));
    for step in 0..limit {
        control.check()?;
        #[cfg(test)]
        trace_mark(session, TracePoint::Begin, u64::from(step) + 1);
        session.prepare_edit(route, "before the call")?;
        check_cost(session, control)?;
        if step > 0
            && deliver_queue(control, session, store, settings, route)?
            && let Some(reminder) = &mut progress
        {
            *reminder = Reminder::new(Instant::now());
        }
        let pinned = policy.pinned(recall);
        if !compacted && !pinned {
            crate::compaction::compact(&mut http, session, control, &tools, None)?;
            check_cost(session, control)?;
        }
        if pursuing && !session.goal.as_ref().is_some_and(crate::goal::Goal::active) {
            return Ok(String::new());
        }
        if let Some(count) = progress.as_mut().and_then(|p| p.due(Instant::now())) {
            session.progress_reminder(route, count)?;
        }
        control.summaries.borrow_mut().clear();
        // A prior edit may also have been rejected or compacted since the last call.
        crate::terminal::status(session, route, store);
        let checkpoint = |s: &Session| {
            if projected {
                Value::Null
            } else {
                crate::compaction::checkpoint(s, route, &tools)
            }
        };
        let mut baseline = checkpoint(session);
        session.log(json!({"type":"model_call","turn":session.meter.meta()["turn"].as_u64().unwrap_or(0)+1,"model":route.model}))?;
        let prepare = |s: &Session| projected.then(|| context::View::new(s, route, policy, recall));
        let mut view = prepare(session);
        #[cfg(test)]
        trace_mark(session, TracePoint::Prepared, u64::from(view.is_some()));
        let send = |s: &Session, view: Option<&context::View>| {
            let (items, instructions, ends) = match view {
                Some(v) => (&v.items, &v.instructions, &[][..]),
                None => (&s.items, &s.instructions, s.anthropic_ends.as_slice()),
            };
            // Never silently replace pinned evidence with a generated summary.
            if pinned
                && let Some(limit) = crate::compaction::Policy::checked_projection_limit(s, route)?
                && !view.context("Missing pinned view")?.fits(&tools, limit)
            {
                if recall {
                    return Err(anyhow::Error::new(Overflow).context(format!(
                        "Recall exceeds the configured input limit of {limit} tokens."
                    )));
                }
                return Err(anyhow::Error::new(Overflow)
                    .context("No safe projection fits the configured input limit"));
            }
            #[cfg(test)]
            trace_mark(s, TracePoint::Send, u64::from(view.is_some()));
            #[cfg(test)]
            loopback::foreground::before_request(s, &http, items, instructions, &tools);
            #[cfg(test)]
            if let Some(data) = tool_cut::retarget::answer(&http, items, &tools) {
                return Ok(ProviderReply::Responses(data));
            }
            request(&http, items, instructions, &tools, &s.record.cwd, ends).map_err(|e| {
                if recall && e.is::<Overflow>() && !e.is::<crate::transport::Reported>() {
                    e.context("The provider rejected the recalled history for exceeding its context limit")
                } else {
                    e
                }
            })
        };
        let result = match send(session, view.as_ref()) {
            Err(e)
                if e.is::<crate::transport::InvalidReasoning>()
                    && session.discard_rejected_reasoning(&route.provider)? =>
            {
                control.discard_stream();
                baseline = checkpoint(session);
                view = prepare(session);
                send(session, view.as_ref())
            }
            result => result,
        };
        #[cfg(test)]
        if result.is_ok() {
            trace_mark(session, TracePoint::Received, 0);
        }
        for (mut first, messages) in http.continued.take() {
            if session.record.config["keep_reasoning_items"] == false {
                omit_reasoning(&mut first.items, &route.provider);
            }
            session.record_summaries(control)?;
            session.log(json!({"type":"assistant","text":first.text}))?;
            first.record_cutoff(route)?;
            session.finish_turn(route, first.items, &first.usage, false)?;
            for input in messages {
                session.submit_queued(store, settings, route, &input, true)?;
            }
            if let Some(reminder) = &mut progress {
                *reminder = Reminder::new(Instant::now());
            }
            session.log(json!({"type":"model_call","steered":true}))?;
        }
        session.meter.observe(http.timing.take());
        let result = result.and_then(|reply| {
            // The decoder consumes the payload. Keep just its usage in case
            // decoding fails after the provider has completed the request.
            let usage = reply.usage().clone();
            let (category, discarded) = reply.refusal_metadata();
            let decoded = reply
                .decode(&session.items, &mut session.anthropic_ends)
                .and_then(|turn| {
                    // Reject an ambiguous batch before dispatch, but keep the charge
                    // just like any other unusable completed reply.
                    for call in &turn.calls {
                        ensure!(seen.insert(call.id.clone()), "Duplicate tool call ID");
                    }
                    Ok(turn)
                });
            if let Err(error) = &decoded {
                if error.is::<Refusal>() {
                    control.reset_stream();
                    if let Some(trace) = session.trace()
                        && let Err(e) = trace.refusal(category.as_deref(), discarded)
                    {
                        ui_eprintln!("Could not record refusal: {e}");
                    }
                    session.log(
                        json!({"type":"refusal","category":category,"discarded_blocks":discarded}),
                    )?;
                } else {
                    session.account(route, &usage, None)?;
                    session.save_meta("running")?;
                }
            }
            decoded
        });
        if let Err(e) = &result
            && let Some(refusal) = e.downcast_ref::<Refusal>()
        {
            session.finish_turn(route, vec![], &refusal.0, false)?;
        }
        let mut turn = match result {
            Err(e) if e.is::<crate::transport::Reported>() => {
                return failed_request(session, route, control, e);
            }
            Err(e) if e.is::<crate::transport::InvalidImage>() => {
                let status = crate::transport::failure_status(&e).unwrap_or(200);
                // A newly inserted image may be the only bad part. Prefer the
                // last accepted request over removing earlier valid images.
                if !(status == 400 && session.restore(route, status)?)
                    && !session.remove_images(route, status)?
                {
                    return Err(e);
                }
                control.discard_stream();
                continue;
            }
            Err(e)
                if e.is::<InvalidInput>()
                    && session
                        .restore(route, crate::transport::failure_status(&e).unwrap_or(200))? =>
            {
                control.discard_stream();
                continue;
            }
            Err(e) if e.is::<Overflow>() => {
                control.discard_stream();
                if pinned {
                    return Err(e);
                }
                if compacted
                    || !crate::compaction::compact(
                        &mut http,
                        session,
                        control,
                        &tools,
                        Some("overflow"),
                    )?
                {
                    return Err(e.context(context_full(session)));
                }
                compacted = true;
                continue;
            }
            other => other?,
        };
        compacted = false;
        if session.record.config["keep_reasoning_items"] == false {
            omit_reasoning(&mut turn.items, &route.provider);
        }
        session.record_summaries(control)?;
        if !projected {
            baseline["tokens"] = json!(crate::usage::context_input(&turn.usage));
        }
        // Provider usage on the projection is not an estimate of the full journal.
        session.extra["compaction_usage"] = baseline;
        recall = false;
        let completed = turn.cutoff.is_none() && !turn.calls.iter().any(|c| c.incomplete);
        if completed
            && turn.calls.is_empty()
            && !recalled
            && view.as_ref().is_some_and(|v| v.recall(&turn.text))
        {
            session.log(json!({"type":"context_recall"}))?;
            session.finish_turn(route, turn.items, &turn.usage, false)?;
            control.reset_stream();
            recalled = true;
            recall = true;
            continue;
        }
        let note = view
            .as_ref()
            .filter(|_| completed)
            .and_then(|v| v.extract(&mut turn.text));

        let visible = progress::visible(&turn.text);
        if visible {
            session.log(json!({"type":"assistant","text":turn.text}))?;
            control.complete(&turn.text);
        } else {
            control.reset_stream();
        }
        let done = turn.calls.is_empty() && turn.cutoff.is_none();
        if done && !visible {
            empty += 1;
            turn.items.retain(|item| item["role"] == "user");
            session.finish_turn(route, turn.items, &turn.usage, false)?;
            ensure!(
                empty < 3,
                "The model returned 3 consecutive responses with no final answer or tool calls."
            );
            continue;
        }
        empty = 0;
        if let Some(reminder) = &mut progress {
            reminder.observe(visible, Instant::now());
        }
        if !turn.calls.is_empty() {
            let batch = reserve(session, route, &mut turn)?;
            perform(batch, session, route, control, &mut turn, shell::call)?;
        }
        turn.record_cutoff(route)?;
        let end = session.items.len() + if done { turn.items.len() } else { 0 };
        session.finish_turn(route, turn.items, &turn.usage, done)?;
        #[cfg(test)]
        trace_mark(session, TracePoint::Settled, if done { 1 } else { 2 });
        #[cfg(test)]
        tool_cut::retarget::settled(control);
        if let Some(v) = view
            && completed
        {
            v.finish(session, end, note, done, &turn.usage)?;
        }
        control.check()?;
        #[cfg(test)]
        trace_mark(session, TracePoint::Checked, u64::from(projected));
        if pursuing {
            if !session.goal.as_ref().is_some_and(crate::goal::Goal::active)
                || (done && (step + 1 == limit || !continue_goal(session, route, control)?))
            {
                #[cfg(test)]
                trace_mark(session, TracePoint::NativeStop, 0);
                return Ok(turn.text);
            }
            continue;
        }
        // The full-screen editor starts one new turn for everything still
        // waiting after a final answer. Tools and cutoffs stay in this run.
        if done
            && (control.queue().is_some()
                || step + 1 == limit
                || !deliver_queue(control, session, store, settings, route)?)
        {
            return Ok(turn.text);
        }
    }
    Err(Limit::Turns(limit).into())
}

/// First output slot in the durable pending tail. Consume once on dispatch.
struct Reservation(usize);

fn reserve(session: &mut Session, route: &Route, turn: &mut Turn) -> Result<Reservation> {
    let start = turn.items.len();
    let missing =
        "[harness] Interrupted before a result was recorded. Check side effects before retrying.";
    for c in &turn.calls {
        match route.provider.as_str() {
            RESPONSES => turn
                .items
                .push(json!({"type":"function_call_output","call_id":c.id,"output":missing})),
            // Keep each result editable. The Messages request joins adjacent results.
            ANTHROPIC => turn.items.push(json!({"role":"user","content":[{"type":"tool_result","tool_use_id":c.id,"content":missing,"is_error":true}]})),
            _ => turn
                .items
                .push(json!({"role":"tool","tool_call_id":c.id,"content":missing})),
        }
    }
    session.pending(&turn.items, &turn.usage)?;
    session.checkpoints.wait();
    #[cfg(test)]
    tool_cut::boundary(tool_cut::Reserved);
    Ok(Reservation(start))
}

fn perform(
    Reservation(start): Reservation,
    session: &mut Session,
    route: &Route,
    control: &Control,
    turn: &mut Turn,
    dispatch: impl Fn(
        &str,
        &str,
        Option<&std::path::Path>,
        &Control,
        Option<&std::path::Path>,
    ) -> shell::Outcome,
) -> Result<()> {
    for (i, c) in turn.calls.iter().enumerate() {
        if control.check().is_err() {
            break;
        }
        let args: Value = serde_json::from_str(&c.args).unwrap_or_default();
        session.log(json!({"type":"tool_start","name":c.name,"call_id":c.id,"args":args}))?;
        #[cfg(test)]
        tool_cut::boundary(tool_cut::Started);
        if let Some(s) = &control.acp {
            s.start(&c.name, &args);
        }
        let logs = session.dir.0.join("log/outputs");
        let number = session.meter.meta()["turn"].as_u64().unwrap_or_default() + 1;
        let mut log = logs.join(format!("t{number:03}_c{}.txt", i + 1));
        if log.try_exists()? {
            log = logs.join(format!("{}.txt", uuid::Uuid::new_v4()));
        }
        // A tool can finish before a later part of the same reply hits its limit.
        let outcome = if c.incomplete || (turn.cutoff.is_some() && !args.is_object()) {
            shell::Outcome::skipped(
                "The response was cut off before this call was complete. It was not run.".into(),
            )
        } else if let Some(goal) = session.goal.as_mut().filter(|goal| goal.active())
            && matches!(c.name.as_str(), "get_goal" | "update_goal")
        {
            let response = goal
                .tool(&c.name, &args, &turn.usage)
                .unwrap_or_else(|e| json!({"error":e.to_string()}).to_string());
            shell::Outcome::skipped(response)
        } else if session
            .goal
            .as_ref()
            .is_some_and(|goal| goal.active() && goal.stopping(&turn.usage))
        {
            shell::Outcome::skipped("Goal ended. Nothing was run.".into())
        } else {
            dispatch(&c.name, &c.args, session.path(), control, Some(&log))
        };
        #[cfg(test)]
        tool_cut::boundary(tool_cut::Returned);
        let code = outcome.exit_code;
        let output = outcome.text;
        session.extra["tool_calls"] =
            json!(session.extra["tool_calls"].as_u64().unwrap_or_default() + 1);
        if code.is_some() {
            session.extra["bash_calls"] =
                json!(session.extra["bash_calls"].as_u64().unwrap_or_default() + 1);
        }
        if let Some(s) = &control.acp {
            s.finish_tool(
                &session.dir,
                args["command"].as_str(),
                Some(&output),
                code.map(|_| log.as_path()),
                code == Some(0) && !outcome.killed,
            );
        }
        let slot = match route.provider.as_str() {
            RESPONSES => &mut turn.items[start + i]["output"],
            ANTHROPIC => {
                let block = &mut turn.items[start + i]["content"][0];
                if let Some(fields) = block.as_object_mut() {
                    fields.remove("is_error");
                }
                &mut block["content"]
            }
            _ => &mut turn.items[start + i]["content"],
        };
        *slot = json!(output);
        session.pending(&turn.items, &turn.usage)?;
        #[cfg(test)]
        tool_cut::boundary(tool_cut::Recorded);
        session.log(
            json!({"type":"tool_end","tool":c.name,"name":c.name,"call_id":c.id,"result":output,
            "exit_code":code,"duration_s":outcome.duration.as_secs_f64(),"killed":outcome.killed,
            "chars":outcome.chars,"output":code.map(|_|log)}),
        )?;
        #[cfg(test)]
        tool_cut::boundary(tool_cut::Ended);
    }
    Ok(())
}
