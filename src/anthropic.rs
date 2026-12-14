//! Prepare Anthropic requests while preserving editable transcript blocks.

// Rust guideline compliant 2026-08-12

use crate::{auth::field, images};
use base64::{Engine, engine::general_purpose::STANDARD};
use serde_json::{Value, json};
use std::path::Path;

pub(crate) fn model_name(model: &str) -> String {
    let name = model.to_ascii_lowercase().replace('.', "-");
    name[name.find("claude-").unwrap_or(0)..].to_owned()
}

pub(crate) fn legacy(model: &str) -> bool {
    [
        "claude-haiku-4-5",
        "claude-sonnet-4-5",
        "claude-opus-4-5",
        "claude-opus-4-1",
        "claude-opus-4-0",
        "claude-sonnet-4-0",
        "claude-3",
    ]
    .iter()
    .any(|m| model.starts_with(m))
}

pub(crate) fn takes_system(model: &str) -> bool {
    [
        "claude-opus-5",
        "claude-opus-4-8",
        "claude-sonnet-5-5",
        "claude-haiku-5-5",
        "claude-fable-5",
        "claude-mythos",
    ]
    .iter()
    .any(|m| model.starts_with(m))
        || model
            .strip_prefix("claude-")
            .and_then(|s| s.split_once('-'))
            .is_some_and(|(family, version)| {
                matches!(family, "opus" | "sonnet" | "haiku" | "fable")
                    && version
                        .split('-')
                        .next()
                        .and_then(|v| v.parse::<u32>().ok())
                        .is_some_and(|v| v >= 6)
            })
}

pub(crate) fn valid_source(source: &Value) -> bool {
    match field(source, "type") {
        Some("url") => field(source, "url").is_some(),
        Some("base64") => {
            matches!(
                field(source, "media_type"),
                Some("image/png" | "image/jpeg" | "image/webp" | "image/gif")
            ) && field(source, "data").is_some()
        }
        _ => false,
    }
}

fn local_image(block: &Value, cwd: &Path) -> Result<Value, String> {
    let raw = field(block, "path").ok_or("missing or invalid source and no local image path.")?;
    if raw.contains('\0') {
        return Err("local image path contains a NUL byte.".into());
    }
    let path = if let Some(tail) = raw.strip_prefix("~/") {
        std::env::home_dir()
            .ok_or("missing home directory.")?
            .join(tail)
    } else {
        cwd.join(raw)
    };
    if !path.is_file() {
        return Err(format!("{raw:?} does not exist or is not a regular file."));
    }
    let bytes =
        images::read(&path, images::LIMIT).map_err(|e| format!("could not read {raw:?}: {e}"))?;
    let (mime, _) = images::format(&bytes)
        .ok_or_else(|| format!("{raw:?} is not a supported PNG, JPEG, GIF or WEBP image."))?;
    Ok(
        json!({"type":"image","source":{"type":"base64","media_type":mime,"data":STANDARD.encode(bytes)}}),
    )
}

fn prepare_blocks(content: &mut Vec<Value>, cwd: Option<&Path>) {
    content.retain_mut(|block| {
        match field(block, "type") {
            Some("thinking") => field(block, "signature").is_some(),
            Some("redacted_thinking") => field(block, "data").is_some(),
            Some("text") => field(block, "text").is_some(),
            Some("image") if !valid_source(&block["source"]) => {
                // A provider's own reply cannot request a local file on replay.
                let image = cwd
                    .ok_or_else(|| "local files require a user image block.".to_owned())
                    .and_then(|dir| local_image(block, dir));
                let mut sent = image.unwrap_or_else(|reason| {
                    let note = format!("[harness] image not sent: {reason}");
                    json!({"type":"text","text":note})
                });
                if let Some(cache) = block.get("cache_control") {
                    sent["cache_control"] = cache.clone();
                }
                *block = sent;
                true
            }
            Some("tool_result") => {
                if let Some(nested) = block["content"].as_array_mut() {
                    prepare_blocks(nested, cwd);
                }
                true
            }
            _ => true,
        }
    });
}

fn results_only(message: &Value) -> bool {
    message["role"] == "user"
        && message["content"].as_array().is_some_and(|blocks| {
            !blocks.is_empty() && blocks.iter().all(|b| b["type"] == "tool_result")
        })
}

pub(crate) fn messages(history: &[Value], model: &str, cwd: &Path) -> Vec<Value> {
    let mut sent: Vec<Value> = Vec::with_capacity(history.len());
    for mut m in history.iter().filter(|m| m.is_object()).cloned() {
        let local = (m["role"] == "user").then_some(cwd);
        if let Some(blocks) = m["content"].as_array_mut() {
            prepare_blocks(blocks, local);
            if blocks.is_empty() {
                continue;
            }
        } else if field(&m, "content").is_none() {
            continue;
        }
        if results_only(&m)
            && let Some(previous) = sent.last_mut().filter(|v| results_only(v))
            && let (Some(a), Some(b)) = (
                previous["content"].as_array_mut(),
                m["content"].as_array_mut(),
            )
        {
            a.append(b);
            continue;
        }
        sent.push(m);
    }
    let system = takes_system(model);
    for i in 0..sent.len() {
        if sent[i]["role"] == "system"
            && (!system || sent.get(i + 1).is_some_and(|m| m["role"] != "assistant"))
        {
            sent[i]["role"] = json!("user");
        }
    }
    sent
}

/// Add up to three previous request boundaries and reserve the fourth for automatic caching.
pub(crate) fn cache(body: &mut Value, ends: &[usize]) {
    let Some(messages) = body["messages"].as_array_mut() else {
        return;
    };
    let used = messages
        .iter()
        .flat_map(|m| m["content"].as_array().into_iter().flatten())
        .filter(|b| b.get("cache_control").is_some())
        .count();
    if used >= 4 {
        return;
    }
    let mut points = Vec::new();
    for &end in ends.iter().rev() {
        if points.len() >= 3 - used {
            break;
        }
        let upto = end.min(messages.len().saturating_sub(1));
        if let Some(index) = messages[..upto].iter().rposition(|m| {
            matches!(field(m, "role"), Some("user" | "assistant"))
                && m["content"]
                    .as_array()
                    .and_then(|a| a.last())
                    .is_some_and(|b| {
                        b.is_object()
                            && b.get("cache_control").is_none()
                            && !matches!(field(b, "type"), Some("thinking" | "redacted_thinking"))
                    })
        }) && !points.contains(&index)
        {
            points.push(index);
        }
    }
    for index in points {
        if let Some(last) = messages[index]["content"]
            .as_array_mut()
            .and_then(|a| a.last_mut())
        {
            last["cache_control"] = json!({"type":"ephemeral"});
        }
    }
    body["cache_control"] = json!({"type":"ephemeral"});
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repairs_edited_blocks_joins_tool_results_and_preserves_the_original() {
        let tmp = tempfile::tempdir().unwrap();
        std::fs::write(tmp.path().join("one.dat"), b"GIF89a").unwrap();
        let history = [
            json!({"role":"assistant","content":[{"type":"thinking","thinking":"incomplete"},{"type":"redacted_thinking"},{"type":"text","text":""}]}),
            json!({"role":"assistant","content":[{"type":"tool_use","id":"a"},{"type":"tool_use","id":"b"}]}),
            json!({"role":"user","content":[{"type":"tool_result","tool_use_id":"a","content":[{"type":"image","path":"one.dat"}]}]}),
            json!({"role":"user","content":[{"type":"tool_result","tool_use_id":"b","content":[{"type":"image","path":"missing.png"}]}]}),
            json!({"role":"system","content":"note"}),
            json!({"role":"user","content":"next"}),
        ];
        let sent = messages(&history, "claude-opus-5-5", tmp.path());
        assert_eq!(sent.len(), 4);
        assert_eq!(
            sent[1]["content"][0]["content"][0]["source"]["media_type"],
            "image/gif"
        );
        assert!(
            sent[1]["content"][1]["content"][0]["text"]
                .as_str()
                .unwrap()
                .contains("does not exist")
        );
        assert_eq!(sent[2]["role"], "user");
        assert_eq!(history[2]["content"][0]["content"][0]["path"], "one.dat");
        assert!(legacy(&model_name("gateway-claude-sonnet-4.5")));
    }

    #[test]
    fn respects_existing_cache_breakpoints_and_skips_final_and_thinking_blocks() {
        let mut body = json!({"messages":[
            {"role":"user","content":[{"type":"text","text":"a","cache_control":{"type":"ephemeral"}}]},
            {"role":"assistant","content":[{"type":"text","text":"b"}]},
            {"role":"user","content":[{"type":"text","text":"c"}]},
            {"role":"assistant","content":[{"type":"thinking","signature":"signed"}]},
            {"role":"user","content":[{"type":"text","text":"end"}]}
        ]});
        cache(&mut body, &[2, 3, 4]);
        assert_eq!(body.to_string().matches("cache_control").count(), 4);
        for index in [3, 4] {
            assert!(
                body["messages"][index]["content"][0]
                    .get("cache_control")
                    .is_none()
            );
        }
    }
}
