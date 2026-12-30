//! Translate visible turns and paired tool calls across provider connections.

// Rust guideline compliant 2026-08-12

mod continuity;
pub(crate) use continuity::preserved;

use crate::{
    auth::field,
    chat::image_url,
    config::{ANTHROPIC, CHAT, RESPONSES},
    session::hex,
};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

fn call_id(id: &Value) -> String {
    normalized_id(id.as_str().unwrap_or_default())
}

fn normalized_id(raw: &str) -> String {
    let valid = |c: char| c.is_ascii_alphanumeric() || matches!(c, '-' | '_');
    if (1..=64).contains(&raw.len()) && raw.chars().all(valid) {
        return raw.into();
    }
    let stem: String = raw
        .chars()
        .take(48)
        .map(|c| if valid(c) { c } else { '_' })
        .collect();
    format!("{stem}_{}", &hex(&Sha256::digest(raw))[..12])
}

fn text(block: &Value) -> Option<&str> {
    match field(block, "type") {
        Some("text" | "input_text" | "output_text") => field(block, "text"),
        Some("refusal") => field(block, "refusal"),
        _ => None,
    }
}

fn plain(content: &Value) -> String {
    if let Some(s) = content.as_str() {
        return s.into();
    }
    content
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(text)
        .collect()
}

/// Normalize edited image wrappers only on the outgoing copy. A native
/// Responses file ID is already a complete reference even without a URL.
pub(crate) fn response_images(item: &mut Value) {
    let key = if item["type"] == "function_call_output" {
        "output"
    } else if item["role"] == "user" {
        "content"
    } else {
        return;
    };
    let Some(parts) = item.get_mut(key).and_then(Value::as_array_mut) else {
        return;
    };
    for part in parts {
        if part["type"] == "input_image"
            && (field(part, "image_url").is_some_and(crate::images::image_url)
                || (part["image_url"].is_null() && field(part, "file_id").is_some()))
        {
            part.as_object_mut().expect("typed image").remove("path");
        } else if let Some(sent) = image(part, RESPONSES) {
            *part = sent;
        }
    }
}

fn image(block: &Value, dst: &str) -> Option<Value> {
    if !matches!(
        field(block, "type"),
        Some("image" | "image_url" | "input_image")
    ) {
        return None;
    }
    if let Some((url, detail)) = image_url(block) {
        if dst == CHAT {
            return Some(crate::chat::image_part(&url, detail));
        }
        if dst == ANTHROPIC {
            if let Some(source) = crate::anthropic::inline_source(&url) {
                return Some(json!({"type":"image","source":source}));
            }
        } else if block["type"] != "image" || url.starts_with("data:") {
            let mut sent = json!({"type":"input_image","image_url":url});
            if let Some(level) = detail {
                sent["detail"] = json!(level);
            }
            return Some(sent);
        }
    }
    let kind = if dst == RESPONSES {
        "input_text"
    } else {
        "text"
    };
    Some(
        json!({"type":kind,"text":"[harness] An unavailable or non-inline image was omitted during conversion."}),
    )
}

fn parts(content: &Value, dst: &str, assistant: bool) -> Vec<Value> {
    let kind = match (dst, assistant) {
        (RESPONSES, true) => "output_text",
        (RESPONSES, false) => "input_text",
        _ => "text",
    };
    let part = |s: &str| json!({"type":kind,"text":s});
    if let Some(s) = content.as_str().filter(|s| !s.is_empty()) {
        return vec![part(s)];
    }
    content
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|b| {
            text(b)
                .map(part)
                .or_else(|| if assistant { None } else { image(b, dst) })
        })
        .collect()
}

fn is_result(item: &Value) -> bool {
    item["type"] == "function_call_output"
        || item["role"] == "tool"
        || (item["role"] == "user"
            && item["content"]
                .as_array()
                .is_some_and(|blocks| blocks.iter().any(|block| block["type"] == "tool_result")))
}

fn result_images(content: &Value, dst: &str) -> impl Iterator<Item = Value> {
    content
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(move |b| image(b, dst))
}

// Responses items are the intermediate form. Expand only one source item at a time
// so a change in turn count can be reflected in the rewind index.
fn expand(item: &Value, out: &mut Vec<Value>) {
    let content = &item["content"];
    let blocks = content.as_array().into_iter().flatten();
    let message =
        |role: &str, content: Vec<Value>| json!({"type":"message","role":role,"content":content});
    match field(item, "role") {
        Some("assistant") => {
            let mut words = Vec::new();
            if content.is_string() {
                words = parts(content, RESPONSES, true);
            }
            for b in blocks {
                if let Some(t) = text(b) {
                    words.push(json!({"type":"output_text","text":t}));
                } else if b["type"] == "tool_use" {
                    if !words.is_empty() {
                        out.push(message("assistant", std::mem::take(&mut words)));
                    }
                    out.push(json!({
                        "type":"function_call", "call_id":b["id"],
                        "name":b["name"], "arguments":b["input"].to_string()
                    }));
                }
            }
            if !words.is_empty() {
                out.push(message("assistant", words));
            }
            for call in item["tool_calls"].as_array().into_iter().flatten() {
                let f = &call["function"];
                out.push(json!({
                    "type":"function_call", "call_id":call["id"], "name":f["name"],
                    "arguments":field(f,"arguments").unwrap_or("{}")
                }));
            }
        }
        Some("system" | "developer") => {
            out.push(message("developer", parts(content, RESPONSES, false)))
        }
        Some("tool") => {
            out.push(json!({
                "type":"function_call_output",
                "call_id":item["tool_call_id"],
                "output":plain(content)
            }));
            let images: Vec<_> = result_images(content, RESPONSES).collect();
            if !images.is_empty() {
                out.push(message("user", images));
            }
        }
        Some("user") => {
            let mut images = Vec::new();
            for b in blocks.filter(|b| b["type"] == "tool_result") {
                out.push(json!({
                    "type":"function_call_output", "call_id":b["tool_use_id"],
                    "output":plain(&b["content"])
                }));
                images.extend(result_images(&b["content"], RESPONSES));
            }
            if !images.is_empty() {
                out.push(message("user", images));
            }
            let body = parts(content, RESPONSES, false);
            if !body.is_empty() {
                out.push(message("user", body));
            }
        }
        _ => {}
    }
}

fn anthropic(item: &Value, out: &mut Vec<Value>) {
    let content = &item["content"];
    let (role, mut blocks) = match field(item, "type") {
        Some("reasoning") => return,
        Some("function_call") => {
            let input = field(item, "arguments")
                .and_then(|s| serde_json::from_str::<Value>(s).ok())
                .filter(Value::is_object)
                .unwrap_or_else(|| json!({}));
            (
                "assistant",
                vec![
                    json!({"type":"tool_use","id":call_id(&item["call_id"]),"name":item["name"],"input":input}),
                ],
            )
        }
        Some("function_call_output") => {
            let result = &item["output"];
            let body = if result.is_array() {
                Value::Array(parts(result, ANTHROPIC, false))
            } else {
                json!(plain(result))
            };
            (
                "user",
                vec![
                    json!({"type":"tool_result","tool_use_id":call_id(&item["call_id"]),"content":body}),
                ],
            )
        }
        _ => match field(item, "role") {
            Some("system" | "developer") => {
                out.push(json!({"role":"system","content":plain(content)}));
                return;
            }
            Some(role @ ("user" | "assistant")) => {
                (role, parts(content, ANTHROPIC, role == "assistant"))
            }
            _ => return,
        },
    };
    if role == "assistant"
        && let Some(last) = out.last_mut().filter(|v| v["role"] == "assistant")
        && let Some(previous) = last["content"].as_array_mut()
    {
        previous.append(&mut blocks);
    } else if !blocks.is_empty() {
        out.push(json!({"role":role,"content":blocks}));
    }
}

fn chat(item: &Value, out: &mut Vec<Value>) {
    match field(item, "type") {
        Some("reasoning") => {}
        Some("function_call") => {
            let call = json!({"type":"function","id":item["call_id"],"function":{"name":item["name"],"arguments":item["arguments"]}});
            if let Some(m) = out.last_mut().filter(|m| m["role"] == "assistant") {
                if let Some(calls) = m["tool_calls"].as_array_mut() {
                    calls.push(call);
                } else {
                    m["tool_calls"] = json!([call]);
                }
            } else {
                out.push(json!({"role":"assistant","content":"","tool_calls":[call]}));
            }
        }
        Some("function_call_output") => {
            out.push(json!({"role":"tool","tool_call_id":item["call_id"],"content":plain(&item["output"])}));
            let images: Vec<_> = result_images(&item["output"], CHAT).collect();
            if !images.is_empty() {
                out.push(json!({"role":"user","content":images}));
            }
        }
        _ => {
            let content = &item["content"];
            match field(item, "role") {
                Some("assistant") => {
                    // Responses and Messages can interleave text with calls.
                    // Chat expects a single assistant turn before their results.
                    let words = plain(content);
                    if words.is_empty() {
                        return;
                    }
                    if let Some(previous) = out
                        .last_mut()
                        .filter(|m| m["role"] == "assistant" && m["tool_calls"].is_array())
                        && let Value::String(text) = &mut previous["content"]
                    {
                        if !text.is_empty() {
                            text.push('\n');
                        }
                        text.push_str(&words);
                    } else {
                        out.push(json!({"role":"assistant","content":words}));
                    }
                }
                Some("user" | "developer" | "system") => {
                    let blocks = parts(content, CHAT, false);
                    let body = if blocks.iter().any(|b| b["type"] == "image_url") {
                        Value::Array(blocks)
                    } else {
                        // Keep text generated for omitted images, even if no valid image survived.
                        json!(blocks.iter().filter_map(text).collect::<String>())
                    };
                    out.push(json!({"role":"user","content":body}));
                }
                _ => {}
            }
        }
    }
}

// Rebuild Responses records even for another Responses endpoint. Never
// forward an opaque record, annotation or file handle by cloning the item.
fn portable_response(item: &Value) -> Option<Value> {
    match field(item, "type") {
        Some("function_call") => Some(json!({
            "type":"function_call", "call_id":field(item,"call_id")?,
            "name":field(item,"name")?, "arguments":field(item,"arguments").unwrap_or("{}")
        })),
        Some("function_call_output") => {
            let output = &item["output"];
            let body = if output.is_array() {
                Value::Array(parts(output, RESPONSES, false))
            } else {
                json!(plain(output))
            };
            Some(
                json!({"type":"function_call_output", "call_id":field(item,"call_id")?, "output":body}),
            )
        }
        Some("message") | None => {
            let role = field(item, "role")?;
            if !matches!(role, "user" | "assistant" | "system" | "developer") {
                return None;
            }
            let body = parts(&item["content"], RESPONSES, role == "assistant");
            (!body.is_empty()).then(|| json!({"type":"message","role":role,"content":body}))
        }
        _ => None,
    }
}

pub(crate) fn convert(items: &[Value], src: &str, dst: &str, messages: &mut [Value]) -> Vec<Value> {
    let mut out = Vec::with_capacity(items.len());
    let mut offsets = Vec::with_capacity(items.len());
    let mut expanded = Vec::new();
    for batch in items.chunk_by(|a, b| is_result(a) && is_result(b)) {
        let start = out.len();
        for item in batch {
            offsets.push(out.len());
            if src == RESPONSES {
                expanded.extend(portable_response(item));
            } else {
                expand(item, &mut expanded);
            }
            match dst {
                RESPONSES => out.append(&mut expanded),
                ANTHROPIC => expanded.drain(..).for_each(|v| anthropic(&v, &mut out)),
                _ => expanded.drain(..).for_each(|v| chat(&v, &mut out)),
            }
        }
        // Images extracted from results become user messages. Keep every result
        // next to its call before emitting media, or resume sees a new user turn
        // and marks later parallel calls as interrupted.
        if batch.len() > 1 && out.len() - start > batch.len() {
            out[start..].sort_by_key(|item| !is_result(item));
        }
    }
    for msg in messages {
        if let Some(n) = msg["items"].as_u64().and_then(|n| offsets.get(n as usize)) {
            msg["items"] = json!(n);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn image_detail_and_missing_image_notes_survive_chat_conversion() {
        let url = "data:image/png;base64,QUJD";
        for level in ["low", "auto", "high"] {
            let input = json!({"type":"input_image","image_url":url,"detail":level});
            let responses = [json!({"type":"message","role":"user","content":[input]})];
            let chat = convert(&responses, RESPONSES, CHAT, &mut []);
            let expected = json!({"type":"image_url","image_url":{"url":url,"detail":level}});
            assert_eq!(chat[0]["content"][0], expected);
            assert_eq!(convert(&chat, CHAT, RESPONSES, &mut []), responses);
            let nested = [json!({"role":"user","content":[
                {"type":"image_url","image_url":expected,"detail":"auto"}
            ]})];
            assert_eq!(convert(&nested, CHAT, RESPONSES, &mut []), responses);
        }
        let missing = [json!({"type":"message","role":"user","content":[
            {"type":"input_text","text":"inspect "},{"type":"input_image","image_url":{}}
        ]})];
        let chat = convert(&missing, RESPONSES, CHAT, &mut []);
        let text = chat[0]["content"].as_str().unwrap();
        assert!(text.starts_with("inspect [harness]") && text.contains("image"));
    }

    #[test]
    fn parallel_calls_and_inline_images_survive_all_six_directions() {
        let img = "data:image/png;base64,QUJD";
        let history = vec![
            json!({"type":"message","role":"user","content":[{"type":"input_text","text":"look"},{"type":"input_image","image_url":img}]}),
            json!({"type":"reasoning","encrypted_content":"omit"}),
            json!({"type":"message","role":"assistant","content":[{"type":"output_text","text":"checking"}]}),
            json!({"type":"function_call","name":"bash","arguments":"{}","call_id":"a"}),
            json!({"type":"function_call","name":"bash","arguments":"{}","call_id":"b"}),
            json!({"type":"function_call_output","call_id":"a","output":"A"}),
            json!({"type":"function_call_output","call_id":"b","output":"B"}),
        ];
        let mut expected = history.clone();
        expected.remove(1);
        let mut rows = vec![];
        let protocols = [RESPONSES, CHAT, ANTHROPIC];
        for (source, via) in protocols.into_iter().enumerate() {
            let mut items = if via == RESPONSES {
                history.clone()
            } else {
                let converted = convert(&history, RESPONSES, via, &mut []);
                assert_eq!(converted.len(), 4);
                converted
            };
            items[0]["id"] = json!("bound-data");
            items[0]["content"][0]["annotations"] = json!([{"file_id":"bound-data"}]);
            items[1]["encrypted_content"] = json!("bound-data");
            if via == RESPONSES {
                items[3]["encrypted_content"] = json!("bound-data");
                items[5]["provider_metadata"] = json!("bound-data");
                items.push(json!({"type":"compaction","encrypted_content":"bound-data"}));
                items
                    .push(json!({"type":"new_internal","role":"assistant","content":"bound-data"}));
            }
            if via == CHAT {
                items[1]["reasoning_content"] = json!("omit");
            } else if via == ANTHROPIC {
                items[1]["content"].as_array_mut().unwrap().insert(
                    0,
                    json!({"type":"thinking","thinking":"omit","signature":"private"}),
                );
            }
            for (target, next) in protocols.into_iter().enumerate() {
                let other = convert(&items, via, next, &mut []);
                assert!(preserved(&items, via, &other, next), "{via} -> {next}");
                let serialized = serde_json::to_string(&other).unwrap();
                assert!(!serialized.contains("omit"));
                assert!(!serialized.contains("bound-data"), "{via} -> {next}");
                if next == RESPONSES {
                    assert_eq!(other, expected);
                } else {
                    assert_eq!(other.len(), 4);
                    assert_eq!(convert(&other, next, RESPONSES, &mut []), expected);
                }
                let mut row = vec![
                    source,
                    target,
                    other.len(),
                    serialized.matches("omit").count(),
                    serialized.matches("look").count(),
                    serialized.matches("checking").count(),
                    serialized.matches("QUJD").count(),
                    serialized.matches("bound-data").count(),
                ];
                // Read native slots with the same parser used by resume, not
                // by converting back through the encoder under test.
                for item in &other {
                    let ids = crate::compaction::ids(next, item);
                    for (base, names) in [(10, ids.calls), (20, ids.results)] {
                        for name in names {
                            row.push(
                                base + match name {
                                    Some("a") => 1,
                                    Some("b") => 2,
                                    _ => panic!("unexpected tool ID"),
                                },
                            );
                        }
                    }
                }
                rows.push(row);
            }
        }
        crate::receipts::observe("conversionPairs.json", &rows);
    }

    #[test]
    fn nested_tool_media_follows_the_result_and_preserves_next_user_offset() {
        let items = vec![
            json!({"role":"user","content":[{"type":"tool_result","tool_use_id":"abc","content":[
                {"type":"text","text":"chart"},{"type":"image","source":{"type":"base64","media_type":"image/png","data":"QUJD"}}
            ]}]}),
            json!({"role":"user","content":[{"type":"tool_result","tool_use_id":"xyz","content":"notes"}]}),
            json!({"role":"system","content":"note"}),
            json!({"role":"user","content":"next"}),
        ];
        let mut messages = [json!({"items":3,"text":"next"})];
        let out = convert(&items, ANTHROPIC, RESPONSES, &mut messages);
        assert_eq!(out[0]["output"], "chart");
        assert_eq!(out[1]["output"], "notes");
        assert_eq!(
            out[2]["content"][0]["image_url"],
            "data:image/png;base64,QUJD"
        );
        assert_eq!(out[3]["role"], "developer");
        assert_eq!(messages[0]["items"], 4);
        let chat = convert(&items, ANTHROPIC, CHAT, &mut []);
        assert_eq!(chat[0]["tool_call_id"], "abc");
        assert_eq!(chat[1]["tool_call_id"], "xyz");
        assert_eq!(
            chat[2]["content"][0]["image_url"]["url"],
            "data:image/png;base64,QUJD"
        );
        let mut edited = chat;
        let image = edited.remove(2)["content"][0].take();
        edited[0]["content"] = json!([{"type":"text","text":"chart"},image]);
        assert_eq!(convert(&edited, CHAT, RESPONSES, &mut [])[..3], out[..3]);
    }
}
