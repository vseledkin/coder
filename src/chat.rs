//! Prepare Chat Completions history without changing the saved transcript.

// Rust guideline compliant 2026-08-12

mod choice;
pub(crate) use choice::primary;

use crate::{auth::field, config::Route, session::hex};
use regex::Regex;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    borrow::Cow,
    collections::{HashMap, HashSet},
    sync::LazyLock,
};

/// Supply stable IDs for gateways that omit them, without reusing earlier call IDs.
pub(crate) fn fill_call_ids(history: &[Value], message: &mut Value) {
    let Some(calls) = message.get_mut("tool_calls").and_then(Value::as_array_mut) else {
        return;
    };
    if calls.iter().all(|call| field(call, "id").is_some()) {
        return;
    }
    let used: HashSet<_> = history
        .iter()
        .flat_map(|item| item["tool_calls"].as_array().into_iter().flatten())
        .chain(calls.iter())
        .filter_map(|call| field(call, "id").map(str::to_owned))
        .collect();
    let mut next = 0;
    for (n, call) in calls.iter_mut().enumerate() {
        if call.is_object() && field(call, "id").is_none() {
            next = next.max(n);
            loop {
                let id = format!("call_{next}");
                next += 1;
                if !used.contains(&id) {
                    call["id"] = Value::String(id);
                    break;
                }
            }
        }
    }
}

pub(crate) fn slug(route: &Route) -> String {
    route
        .model
        .rsplit('/')
        .next()
        .unwrap_or_default()
        .split('@')
        .next()
        .unwrap_or_default()
        .to_ascii_lowercase()
}

pub(crate) fn cap_key(route: &Route) -> &'static str {
    let model = slug(route);
    if ["o1", "o3", "o4", "gpt-5", "gpt-6"]
        .iter()
        .any(|p| model.starts_with(p))
    {
        "max_completion_tokens"
    } else {
        "max_tokens"
    }
}

#[derive(Default)]
struct MistralIds {
    mapped: HashMap<String, String>,
    used: HashSet<String>,
}

impl MistralIds {
    // Both halves of a call must use the same nine alphanumeric characters.
    fn replace(&mut self, value: &mut Value) {
        let Some(raw) = value.as_str() else { return };
        let mapped = self.mapped.entry(raw.to_owned()).or_insert_with(|| {
            let mut id: String = raw
                .chars()
                .filter(char::is_ascii_alphanumeric)
                .take(9)
                .collect();
            if id.len() < 9 {
                id.push_str(&hex(&Sha256::digest(raw))[..9 - id.len()]);
            }
            while !self.used.insert(id.clone()) {
                id = hex(&Sha256::digest(format!("{id}x")))[..9].into();
            }
            id
        });
        *value = json!(mapped);
    }
}

/// Recover the URL and its nearest explicit detail from edited image wrappers.
pub(crate) fn image_url(block: &Value) -> Option<(Cow<'_, str>, Option<&str>)> {
    let supported = |s: &&str| matches!(*s, "auto" | "low" | "high");
    let mut detail = field(block, "detail").filter(supported);
    if block["type"] == "image" {
        let source = &block["source"];
        if !crate::anthropic::valid_source(source) {
            return None;
        }
        let url = if source["type"] == "url" {
            Cow::Borrowed(field(source, "url")?)
        } else {
            Cow::Owned(format!(
                "data:{};base64,{}",
                field(source, "media_type")?,
                field(source, "data")?
            ))
        };
        return Some((url, detail));
    }
    let mut raw = &block["image_url"];
    while raw.is_object() {
        if let Some(value) = raw.get("detail") {
            detail = value.as_str().filter(supported);
        }
        if field(raw, "url").is_some() {
            raw = &raw["url"];
            break;
        }
        raw = &raw["image_url"];
    }
    let url = raw.as_str().filter(|s| crate::images::image_url(s))?;
    Some((Cow::Borrowed(url), detail))
}

pub(crate) fn image_part(url: &str, detail: Option<&str>) -> Value {
    let mut image = json!({"url":url});
    if let Some(level) = detail {
        image["detail"] = json!(level);
    }
    json!({"type":"image_url","image_url":image})
}

fn normalize(block: &mut Value) {
    let mut sent = match field(block, "type") {
        Some("input_text" | "output_text") if block["text"].is_string() => {
            json!({"type":"text","text":block["text"]})
        }
        Some("image_url")
            if field(&block["image_url"], "url").is_some_and(crate::images::image_url)
                && block.get("detail").is_none()
                && block.get("path").is_none()
                && block["image_url"].get("path").is_none() =>
        {
            return;
        }
        Some("image_url" | "input_image" | "image") => {
            if let Some((url, detail)) = image_url(block) {
                image_part(&url, detail)
            } else {
                json!({"type":"text","text":"[harness] image not sent: missing or invalid image URL or source."})
            }
        }
        _ => return,
    };
    if let Some(cache) = block.get("cache_control") {
        sent["cache_control"] = cache.clone();
    }
    *block = sent;
}

fn mark_cache(message: &mut Value) {
    if let Some(text) = field(message, "content") {
        message["content"] = json!([{"type":"text","text":text}]);
    }
    if let Some(block) = message
        .get_mut("content")
        .and_then(Value::as_array_mut)
        .and_then(|a| a.last_mut())
        && block.is_object()
        && block.get("cache_control").is_none()
    {
        block["cache_control"] = json!({"type":"ephemeral"});
    }
}

pub(crate) fn messages(
    route: &Route,
    history: &[Value],
    instructions: &str,
    setting: &Value,
) -> Vec<Value> {
    static REPLAY: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(
        r"^(deepseek-(reasoner|r[0-9]|v3\.2|v[4-9]|flash)|kimi-k[2-9]|glm-(4\.[5-9]|[5-9])|minimax-m[2-9]|qwen[3-9]|qwq)"
    ).expect("valid reasoning model prefixes")
    });
    static REQUIRED: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(r"^(deepseek-(reasoner|r[0-9]|v[4-9])|kimi-k[2-9]|glm-)")
            .expect("valid tool reasoning prefixes")
    });
    let url = reqwest::Url::parse(&route.base).ok();
    let host = url
        .as_ref()
        .and_then(crate::catalog::service_host)
        .unwrap_or_default();
    let at = |domains: &[&str]| {
        domains
            .iter()
            .any(|d| host == *d || host.strip_suffix(d).is_some_and(|p| p.ends_with('.')))
    };
    let model = slug(route);
    let strict = at(&[
        "deepseek.com",
        "moonshot.ai",
        "moonshot.cn",
        "kimi.ai",
        "kimi.com",
        "bigmodel.cn",
        "z.ai",
    ]);
    let replay = match setting {
        Value::Bool(b) => *b,
        Value::String(s) if matches!(s.as_str(), "on" | "always" | "true") => true,
        Value::String(s) if matches!(s.as_str(), "off" | "never" | "false") => false,
        _ => {
            strict
                || at(&[
                    "openrouter.ai",
                    "minimax.io",
                    "minimax.cn",
                    "minimaxi.com",
                    "aliyuncs.com",
                    "qwencloud.com",
                ])
                || REPLAY.is_match(&model)
                || history.iter().any(|m| {
                    m["reasoning_details"]
                        .as_array()
                        .is_some_and(|a| !a.is_empty())
                })
        }
    };
    let fill = replay && (strict || REQUIRED.is_match(&model));
    let mistral = at(&["mistral.ai"])
        || ["mistral", "codestral", "devstral", "ministral", "pixtral"]
            .iter()
            .any(|p| model.starts_with(p));
    let mut ids = MistralIds::default();
    let mut messages = vec![json!({"role":"system","content":instructions})];
    let mut images = Vec::new();
    let mut history = history.iter().filter(|m| m.is_object()).peekable();
    while let Some(mut m) = history.next().cloned() {
        if let Some(blocks) = m["content"].as_array_mut() {
            blocks.iter_mut().for_each(normalize);
        }
        match field(&m, "role") {
            Some("assistant") => {
                if !replay && let Some(obj) = m.as_object_mut() {
                    for k in ["reasoning", "reasoning_content", "reasoning_details"] {
                        obj.remove(k);
                    }
                }
                if field(&m, "content").is_none()
                    && m["content"].as_array().is_none_or(Vec::is_empty)
                    && m["tool_calls"].as_array().is_none_or(Vec::is_empty)
                    && field(&m, "reasoning_content").is_none()
                    && field(&m, "reasoning").is_none()
                    && m["reasoning_details"].as_array().is_none_or(Vec::is_empty)
                {
                    continue;
                }
                if m["content"].is_null() {
                    m["content"] = json!("");
                }
                if m["tool_calls"].as_array().is_some_and(|a| !a.is_empty()) {
                    if fill && m["reasoning_content"].is_null() {
                        m["reasoning_content"] = json!(field(&m, "reasoning").unwrap_or_default());
                    }
                    if mistral {
                        for call in m["tool_calls"]
                            .as_array_mut()
                            .into_iter()
                            .flatten()
                            .filter(|c| c.is_object())
                        {
                            ids.replace(&mut call["id"]);
                        }
                    }
                }
            }
            Some("tool") => {
                if mistral {
                    ids.replace(&mut m["tool_call_id"]);
                } else if let Some(blocks) = m["content"].as_array_mut() {
                    // Gateways that require a string for tool output can still
                    // receive the images in a user turn after the whole batch.
                    images.extend(
                        blocks
                            .iter_mut()
                            .filter(|p| p["type"] == "image_url")
                            .map(Value::take),
                    );
                    let text: String = blocks
                        .iter()
                        .filter(|p| p["type"] == "text")
                        .filter_map(|p| p["text"].as_str())
                        .collect();
                    m["content"] = Value::String(text);
                }
            }
            Some("user") if mistral && messages.last().is_some_and(|p| p["role"] == "tool") => {
                messages.push(json!({"role":"assistant","content":"Done."}));
            }
            _ => {}
        }
        messages.push(m);
        if !images.is_empty() && history.peek().is_none_or(|next| next["role"] != "tool") {
            messages.push(json!({"role":"user","content":std::mem::take(&mut images)}));
        }
    }
    if at(&["openrouter.ai"])
        && (model.starts_with("claude-") || route.model.contains("anthropic/"))
    {
        mark_cache(&mut messages[0]);
        if let Some(last) = messages.last_mut() {
            mark_cache(last);
        }
    }
    messages
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_small_choice_packets() {
        let cases = [
            json!({"index":0}),
            json!({"index":7}),
            json!({}),
            json!({"index":-1}),
        ];
        let mut rows = Vec::new();
        for len in 0..=3 {
            let mut results = Vec::new();
            for packet in 0..cases.len().pow(len) {
                let choices = (0..len)
                    .map(|i| &cases[(packet / cases.len().pow(i)) % cases.len()])
                    .collect::<Vec<_>>();
                let selected = match primary(&json!({"choices":choices})) {
                    Err(_) => 0,
                    Ok(None) => 1,
                    Ok(Some(slot)) => {
                        assert!(
                            choices[slot]["index"] == 0
                                || (choices.len() == 1 && choices[0].get("index").is_none())
                        );
                        slot + 2
                    }
                };
                results.push(selected);
            }
            rows.push(results);
        }
        crate::receipts::observe("choicePackets.json", &rows);
    }

    fn route(model: &str) -> Route {
        Route {
            gateway: Value::Null,
            provider: crate::config::CHAT.into(),
            model: model.into(),
            base: "https://gateway.example/v1".into(),
            mode: "none".into(),
            key: None,
            effort: "high".into(),
        }
    }

    #[test]
    fn mistral_pairs_colliding_ids_and_inserts_the_required_assistant_turn() {
        let history = [
            json!({"role":"assistant","tool_calls":[{"id":"123456789-a"},{"id":"123456789-b"},{"id":"call_0_0"}]}),
            json!({"role":"tool","tool_call_id":"123456789-a","content":"a"}),
            json!({"role":"tool","tool_call_id":"123456789-b","content":"b"}),
            json!({"role":"tool","tool_call_id":"call_0_0","content":"c"}),
            json!({"role":"user","content":"next"}),
        ];
        let out = messages(&route("mistral-large-4"), &history, "system", &Value::Null);
        let mut ids = HashSet::new();
        for n in 0..3 {
            let id = out[1]["tool_calls"][n]["id"].as_str().unwrap();
            assert_eq!(id.len(), 9);
            assert!(id.bytes().all(|c| c.is_ascii_alphanumeric()) && ids.insert(id));
            assert_eq!(out[n + 2]["tool_call_id"], id);
        }
        assert_eq!(out[4]["tool_call_id"], "call00667");
        assert_eq!(out[5], json!({"role":"assistant","content":"Done."}));
        assert_eq!(out[6], history[4]);
        assert_eq!(history[3]["tool_call_id"], "call_0_0");
    }

    #[test]
    fn reasoning_replay_and_output_caps_follow_the_model_and_explicit_settings() {
        let history = [
            json!({"role":"assistant","reasoning_content":"part","content":"a"}),
            json!({"role":"assistant","tool_calls":[{"id":"x"}],"content":null}),
        ];
        let deepseek = route("proxy/deepseek-reasoner@stable");
        let gpt = route("openai/gpt-6.3-astra");
        assert_eq!(cap_key(&gpt), "max_completion_tokens");
        assert_eq!(cap_key(&deepseek), "max_tokens");
        let auto = messages(&deepseek, &history, "system", &Value::Null);
        assert_eq!(auto[1]["reasoning_content"], "part");
        assert_eq!(auto[2]["reasoning_content"], "");
        assert_eq!(auto[2]["content"], "");
        assert!(
            messages(&gpt, &history, "system", &Value::Null)[1]
                .get("reasoning_content")
                .is_none()
        );
        assert!(
            messages(&deepseek, &history, "system", &json!(false))[1]
                .get("reasoning_content")
                .is_none()
        );
        assert_eq!(
            messages(&gpt, &history, "system", &json!("always"))[1]["reasoning_content"],
            "part"
        );
    }
}
