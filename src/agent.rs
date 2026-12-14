//! Headless model turns with provider-native history and one optional shell tool.

// Rust guideline compliant 2026-08-12

use crate::{
    auth::{Store, field},
    config::{ANTHROPIC, CHAT, RESPONSES, Route},
    oauth::OpenAi,
    sdk,
    session::Session,
    shell,
    transport::{InvalidInput, Transport},
};
use crate::{control::Control, transport::Overflow};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::collections::HashSet;

pub fn models(store: &Store, route: &Route, oauth: &OpenAi) -> Result<()> {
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
    let http = Transport::new(store, route, oauth, None)?;
    let result = match route.provider.as_str() {
        "copilot" => sdk::invoke(store, json!({"operation":"models"}), false)?,
        ANTHROPIC => http.request("/v1/models", None, None)?,
        _ => http.request("/models", None, None)?,
    };
    let items = result["models"]
        .as_array()
        .or_else(|| result["data"].as_array())
        .context("Missing model list")?;
    let mut names = vec![];
    for item in items {
        if field(item, "visibility").is_some_and(|s| s != "list") {
            continue;
        }
        if let Some(id) = field(item, "slug").or_else(|| field(item, "id"))
            && !id.chars().any(char::is_control)
        {
            names.push((
                id.to_string(),
                field(item, "display_name")
                    .or_else(|| field(item, "name"))
                    .map(str::to_owned),
            ));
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

struct Turn {
    usage: Value,
    items: Vec<Value>,
    calls: Vec<Call>,
    text: String,
}

struct Call {
    id: String,
    name: String,
    args: String,
}

fn call(v: &Value, id_key: &str) -> Result<Call> {
    let function = v.get("function").unwrap_or(v);
    Ok(Call {
        id: field(v, id_key).context("Missing tool call ID")?.into(),
        name: field(function, "name").context("Missing tool name")?.into(),
        args: if let Some(input) = function.get("input") {
            input.to_string()
        } else {
            field(function, "arguments").unwrap_or("{}").into()
        },
    })
}

fn responses(
    http: &Transport,
    history: &[Value],
    instructions: &str,
    tools: &[Value],
    session: &str,
) -> Result<Turn> {
    let r = http.route;
    let mut body = json!({"model":r.model,"instructions":instructions,"input":history,"tools":tools,
        "parallel_tool_calls":true,"reasoning":{"effort":r.effort},"store":false,
        "include":["reasoning.encrypted_content"],"stream":true,"prompt_cache_key":session});
    // Edited and resumed histories can contain IDs scoped to an old connection.
    if let Some(items) = body["input"].as_array_mut() {
        items.retain_mut(|v| {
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
    if http.summary_cap.is_none()
        && (crate::terminal::enabled() || http.control.is_some_and(|c| c.acp.is_some()))
    {
        body["reasoning"]["summary"] = json!("auto");
    }
    if let Some(cap) = http.responses_output_cap()? {
        body["max_output_tokens"] = json!(cap);
    }
    decode_response(http.request("/responses", Some(&body), Some(session))?)
}

fn decode_response(mut data: Value) -> Result<Turn> {
    ensure!(
        data["status"] == "completed",
        "Model response failed or was cut off"
    );
    let mut turn = Turn {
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
            Some("message") => {
                for part in item["content"]
                    .as_array()
                    .context("Missing message content")?
                {
                    if part["type"] == "refusal" {
                        return Err(Refusal(turn.usage).into());
                    }
                    if let Some(s) = field(part, "text") {
                        turn.text.push_str(s);
                    }
                }
            }
            Some("reasoning") if field(&item, "encrypted_content").is_none() => continue,
            Some("reasoning") => {}
            Some("function_call") => turn.calls.push(call(&item, "call_id")?),
            _ => continue,
        }
        if let Some(obj) = item.as_object_mut() {
            obj.remove("id");
            obj.remove("status");
        }
        turn.items.push(item);
    }
    Ok(turn)
}

fn chat(http: &Transport, history: &[Value], instructions: &str, tools: &[Value]) -> Result<Turn> {
    let r = http.route;
    let (message, usage) = if r.provider == "copilot" {
        ensure!(
            r.own() && r.mode == "auto",
            "Copilot uses the official SDK endpoint and sign-in"
        );
        let body = json!({"operation":"call","model":r.model,
            "prompt":instructions,"items":history,"tools":tools,"effort":r.effort});
        let send = || sdk::invoke(http.store, body.clone(), false);
        let mut result = match &http.trace {
            Some(trace) => trace.record(&body, send),
            None => send(),
        }?;
        ensure!(result["status"] == "completed", "Incomplete Copilot reply");
        (result["output"].take(), result["usage"].take())
    } else {
        let messages = crate::chat::messages(r, history, instructions, &http.send_reasoning);
        let mut body = json!({"model":r.model,"messages":messages,"stream":true,"stream_options":{"include_usage":true}});
        if let Some(tool) = tools.first() {
            body["tools"] = json!([{"type":"function","function":{"name":"bash","description":tool["description"],"parameters":tool["parameters"]}}]);
        }
        if let Some(cap) = http.summary_cap.or(http.output_cap) {
            body[crate::chat::cap_key(r)] = json!(cap);
        }
        crate::catalog::chat_reasoning(r, &mut body);
        if http.summary_cap.is_none()
            && let Some(extra) = http.request_extra.as_object()
        {
            for (key, value) in extra {
                if !matches!(key.as_str(), "tools" | "tool_choice" | "messages" | "model") {
                    body[key] = value.clone();
                }
            }
        }
        let mut data = http.chat_request(body)?;
        let choice = data["choices"]
            .get_mut(0)
            .context("Missing chat completion")?;
        if choice["finish_reason"] == "content_filter"
            || field(&choice["message"], "refusal").is_some()
        {
            return Err(Refusal(data["usage"].take()).into());
        }
        ensure!(
            matches!(field(choice, "finish_reason"), Some("stop" | "tool_calls")),
            "Incomplete chat completion"
        );
        let mut message = choice["message"].take();
        ensure!(message.is_object(), "Missing chat message");
        if let Some(reason) =
            field(&message, "reasoning").filter(|_| message["reasoning_content"].is_null())
        {
            message["reasoning_content"] = json!(reason);
            if let Some(m) = message.as_object_mut() {
                m.remove("reasoning");
            }
        }
        (message, data["usage"].take())
    };
    let calls = message["tool_calls"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|v| call(v, "id"))
        .collect::<Result<_>>()?;
    let text = field(&message, "content").unwrap_or_default().into();
    Ok(Turn {
        usage,
        items: vec![message],
        calls,
        text,
    })
}

fn anthropic(
    http: &Transport,
    history: &[Value],
    instructions: &str,
    tools: &[Value],
    cwd: &std::path::Path,
    ends: &mut Vec<usize>,
) -> Result<Turn> {
    let r = http.route;
    let model = crate::anthropic::model_name(&r.model);
    let legacy = crate::anthropic::legacy(&model);
    let cap = http
        .summary_cap
        .or(http.output_cap)
        .unwrap_or(if legacy { 64000 } else { 128000 });
    let messages = crate::anthropic::messages(history, &model, cwd);
    let length = messages.len();
    let mut body =
        json!({"model":r.model,"system":instructions,"max_tokens":cap,"stream":r.mode!="google"});
    body["messages"] = Value::Array(messages);
    crate::anthropic::cache(&mut body, ends);
    if let Some(tool) = tools.first() {
        body["tools"] = json!([{"name":"bash","description":tool["description"],"input_schema":tool["parameters"],"eager_input_streaming":true}]);
    }
    if !legacy {
        if r.effort == "none" {
            body["thinking"] = json!({"type":"disabled"});
        } else {
            body["thinking"] = json!({"type":"adaptive"});
            body["output_config"] = json!({"effort":r.effort});
        }
    }
    let path = if r.mode == "google" {
        body.as_object_mut()
            .context("Invalid request")?
            .remove("model");
        body["anthropic_version"] = json!("vertex-2023-10-16");
        format!("/publishers/anthropic/models/{}:rawPredict", r.model)
    } else {
        "/v1/messages".to_owned()
    };
    let result = http.request(&path, Some(&body), None)?;
    if result["stop_reason"] == "refusal" {
        return Err(Refusal(result["usage"].clone()).into());
    }
    ensure!(
        matches!(
            field(&result, "stop_reason"),
            Some("end_turn" | "stop_sequence" | "tool_use")
        ),
        "Incomplete Messages response"
    );
    ends.push(length);
    if ends.len() > 3 {
        ends.remove(0);
    }
    let mut turn = Turn {
        usage: result["usage"].clone(),
        items: vec![json!({"role":"assistant","content":result["content"]})],
        calls: vec![],
        text: String::new(),
    };
    for part in result["content"]
        .as_array()
        .context("Missing Messages content")?
    {
        if part["type"] == "tool_use" {
            turn.calls.push(call(part, "id")?);
        }
        if let Some(text) = field(part, "text") {
            turn.text.push_str(text);
        }
    }
    Ok(turn)
}

pub fn check_cost(session: &Session, control: &Control) -> Result<()> {
    if let Some(cap) = control.cost_limit {
        let cost = session.meter.meta()["cost_usd"]
            .as_f64()
            .context("Cannot enforce a cost limit without pricing and usage")?;
        ensure!(cost < cap, "Reached cost limit of ${cap}");
    }
    Ok(())
}

/// Run an isolated, tool-free request without mutating the conversation.
pub(crate) fn preview(
    store: &Store,
    client: &reqwest::blocking::Client,
    route: &Route,
    instructions: &str,
    text: &str,
) -> Result<String> {
    let oauth = OpenAi::new(client);
    let mut http = Transport::new(store, route, &oauth, None)?;
    http.summary_cap = Some(512);
    let input = [crate::session::message(&route.provider, "user", text)];
    let result = match route.provider.as_str() {
        RESPONSES => responses(
            &http,
            &input,
            instructions,
            &[],
            &uuid::Uuid::new_v4().to_string(),
        ),
        CHAT | "copilot" => chat(&http, &input, instructions, &[]),
        ANTHROPIC => anthropic(
            &http,
            &input,
            instructions,
            &[],
            std::path::Path::new("."),
            &mut Vec::new(),
        ),
        _ => bail!("Unsupported provider"),
    }?;
    ensure!(result.calls.is_empty(), "Unexpected tool call");
    Ok(result.text)
}

pub fn summary(
    http: &mut Transport<'_>,
    session: &mut Session,
    input: &[Value],
    system: &str,
    cap: u64,
) -> Result<String> {
    http.summary_cap = Some(cap);
    let result = match http.route.provider.as_str() {
        RESPONSES => responses(http, input, system, &[], &session.record.id),
        CHAT | "copilot" => chat(http, input, system, &[]),
        ANTHROPIC => anthropic(
            http,
            input,
            system,
            &[],
            &session.record.cwd,
            &mut Vec::new(),
        ),
        _ => anyhow::bail!("Unsupported provider"),
    };
    http.summary_cap = None;
    let turn = result?;
    session.account(http.route, &turn.usage, true)?;
    session.save_meta("running")?;
    ensure!(
        turn.calls.is_empty() && !turn.text.trim().is_empty(),
        "Invalid summary response"
    );
    Ok(turn.text.trim().to_string())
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
            .and_then(|()| session.user(store, settings, route, &line.text, Some(&line.drops)))
        {
            for pending in lines.rev() {
                control.unreserve(pending);
            }
            control.unreserve(line);
            return Err(error);
        }
        crate::terminal::delivered(&line.text);
        sent = true;
    }
    Ok(sent)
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
    http.configure_steering(&session.record.config["mid_turn_steering"]);
    let tools = if session.record.agent {
        vec![shell::spec()]
    } else {
        vec![]
    };
    let mut seen = HashSet::new();
    let mut empty = 0;
    let mut compacted = false;
    for step in 0..limit {
        control.check()?;
        session.prepare(route)?;
        check_cost(session, control)?;
        if step > 0 {
            deliver_queue(control, session, store, settings, route)?;
        }
        if !compacted {
            crate::compaction::compact(&mut http, session, control, &tools, None)?;
            check_cost(session, control)?;
        }
        let mut baseline = crate::compaction::checkpoint(session, route, &tools);
        session.log(json!({"type":"model_call","turn":session.meter.meta()["turn"].as_u64().unwrap_or(0)+1,"model":route.model}))?;
        let send = |s: &mut Session| match route.provider.as_str() {
            RESPONSES => responses(&http, &s.items, &s.instructions, &tools, &s.record.id),
            CHAT | "copilot" => chat(&http, &s.items, &s.instructions, &tools),
            ANTHROPIC => anthropic(
                &http,
                &s.items,
                &s.instructions,
                &tools,
                &s.record.cwd,
                &mut s.anthropic_ends,
            ),
            _ => bail!("Unsupported provider"),
        };
        let result = match send(session) {
            Err(e)
                if e.is::<crate::transport::InvalidReasoning>()
                    && session.discard_rejected_reasoning(&route.provider)? =>
            {
                control.reset_stream();
                baseline = crate::compaction::checkpoint(session, route, &tools);
                send(session)
            }
            result => result,
        };
        for (prior, text) in http.continued.take() {
            let first = decode_response(prior)?;
            session.log(json!({"type":"assistant","text":first.text}))?;
            session.finish_turn(route, first.items, &first.usage, false)?;
            session.submit_steered(store, settings, route, &text)?;
            session.log(json!({"type":"model_call","steered":true}))?;
        }
        if let Err(e) = &result
            && let Some(refusal) = e.downcast_ref::<Refusal>()
        {
            control.reset_stream();
            session.log(json!({"type":"refusal"}))?;
            session.finish_turn(route, vec![], &refusal.0, false)?;
        }
        let mut turn = match result {
            Err(e)
                if e.is::<crate::transport::InvalidImage>() && session.remove_images(route)? =>
            {
                control.reset_stream();
                continue;
            }
            Err(e) if e.is::<InvalidInput>() && session.restore(route)? => {
                control.reset_stream();
                continue;
            }
            Err(e) if e.is::<Overflow>() && !compacted => {
                control.reset_stream();
                if !crate::compaction::compact(
                    &mut http,
                    session,
                    control,
                    &tools,
                    Some("overflow"),
                )? {
                    return Err(e);
                }
                compacted = true;
                continue;
            }
            other => other?,
        };
        compacted = false;
        baseline["tokens"] = turn
            .usage
            .get("input_tokens")
            .or_else(|| turn.usage.get("prompt_tokens"))
            .cloned()
            .unwrap_or_default();
        session.extra["compaction_usage"] = baseline;
        if !turn.text.is_empty() {
            session.log(json!({"type":"assistant","text":turn.text}))?;
        }
        control.complete(&turn.text);
        let done = turn.calls.is_empty() && !turn.text.trim().is_empty();
        if turn.calls.is_empty() && !done {
            empty += 1;
            session.finish_turn(route, vec![], &turn.usage, false)?;
            ensure!(empty < 3, "Three consecutive empty model replies");
            continue;
        }
        empty = 0;
        for c in &turn.calls {
            ensure!(seen.insert(c.id.clone()), "Duplicate tool call ID");
        }
        if !turn.calls.is_empty() {
            execute(session, route, control, &mut turn)?;
        }
        session.finish_turn(route, turn.items, &turn.usage, done)?;
        crate::terminal::status(session, route, store);
        control.check()?;
        if done && (step + 1 == limit || !deliver_queue(control, session, store, settings, route)?)
        {
            return Ok(turn.text);
        }
    }
    bail!("Reached --max-turns {limit} without a final answer")
}

fn execute(session: &mut Session, route: &Route, control: &Control, turn: &mut Turn) -> Result<()> {
    let start = turn.items.len();
    let mut blocks = Vec::new();
    for c in &turn.calls {
        let missing = "[harness] Interrupted before a result was recorded. Check side effects before retrying.";
        match route.provider.as_str() {
            RESPONSES => turn
                .items
                .push(json!({"type":"function_call_output","call_id":c.id,"output":missing})),
            ANTHROPIC => {
                blocks.push(json!({"type":"tool_result","tool_use_id":c.id,"content":missing}))
            }
            _ => turn
                .items
                .push(json!({"role":"tool","tool_call_id":c.id,"content":missing})),
        }
    }
    if !blocks.is_empty() {
        turn.items.push(json!({"role":"user","content":blocks}));
    }
    session.pending(&turn.items, &turn.usage)?;
    for (i, c) in turn.calls.iter().enumerate() {
        if control.check().is_err() {
            break;
        }
        let args: Value = serde_json::from_str(&c.args).unwrap_or_default();
        session.log(json!({"type":"tool_start","name":c.name,"call_id":c.id,"args":args}))?;
        if let Some(s) = &control.acp {
            s.start(&c.id, &c.name, &args);
        }
        let start_time = std::time::Instant::now();
        let log = session
            .dir
            .0
            .join("log/outputs")
            .join(format!("{}.txt", uuid::Uuid::new_v4()));
        let output = shell::call(&c.name, &c.args, session.path(), control, Some(&log));
        for key in ["tool_calls", "bash_calls"] {
            session.extra[key] = json!(session.extra[key].as_u64().unwrap_or_default() + 1);
        }
        let code = output
            .lines()
            .last()
            .and_then(|s| s.strip_prefix("[exit "))
            .and_then(|s| s.split(',').next()?.parse::<i32>().ok());
        if let Some(s) = &control.acp {
            s.tool(
                &c.id,
                &output,
                if code == Some(0) {
                    "completed"
                } else {
                    "failed"
                },
            );
        }
        let slot = match route.provider.as_str() {
            RESPONSES => &mut turn.items[start + i]["output"],
            ANTHROPIC => &mut turn.items[start]["content"][i]["content"],
            _ => &mut turn.items[start + i]["content"],
        };
        *slot = json!(output);
        session.pending(&turn.items, &turn.usage)?;
        session.log(json!({"type":"tool_end","tool":c.name,"name":c.name,"call_id":c.id,"result":output,
            "exit_code":code,"duration_s":start_time.elapsed().as_secs_f64(),"killed":code.is_none(),
            "chars":output.chars().count(),"output":log}))?;
    }
    Ok(())
}
