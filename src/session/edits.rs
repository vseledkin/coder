//! Describe transcript edits without copying image data into logs or token estimates.

// Rust guideline compliant 2026-08-12

use crate::auth::field;
use base64::{Engine, engine::general_purpose::STANDARD};
use serde_json::{Value, json};
use std::collections::{BTreeMap, HashSet};

// Freehand allows a short caption beside newly viewed images. The image
// allowance estimates context for display only and never changes billing.
const CAPTION_LIMIT: usize = 400;
const IMAGE_TOKENS: u64 = 1500;

#[derive(PartialEq)]
enum Part<'a> {
    Text(&'a str),
    Fields(bool, BTreeMap<&'a str, &'a Value>),
    Other(&'a Value),
}

#[derive(Default)]
struct Contents<'a> {
    parts: Vec<Part<'a>>,
    images: Vec<&'a str>,
}

impl<'a> Contents<'a> {
    fn read(items: &'a [Value]) -> Self {
        let mut contents = Self::default();
        for item in items {
            contents.visit(item);
        }
        contents
    }

    fn visit(&mut self, v: &'a Value) {
        let kind = field(v, "type");
        match v {
            Value::Array(items) => {
                for item in items {
                    self.visit(item);
                }
            }
            Value::String(text) => self.parts.push(Part::Text(text)),
            Value::Object(_) if image(v) => {
                self.images.push(
                    field(&v["source"], "data")
                        .or_else(|| field(&v["source"], "url"))
                        .or_else(|| field(v, "image_url"))
                        .or_else(|| field(&v["image_url"], "url"))
                        .unwrap_or_default(),
                );
            }
            Value::Object(fields) => {
                if matches!(kind, None | Some("text" | "input_text" | "output_text"))
                    && !fields.contains_key("content")
                    && let Some(text) = field(v, "text")
                {
                    self.parts.push(Part::Text(text));
                    return;
                }
                let user = v["role"] == "user" && matches!(kind, None | Some("message"));
                let own = fields
                    .iter()
                    .filter(|(k, _)| *k != "content")
                    .map(|(k, v)| (k.as_str(), v))
                    .collect();
                self.parts.push(Part::Fields(user, own));
                self.visit(&v["content"]);
            }
            Value::Null => {}
            _ => self.parts.push(Part::Other(v)),
        }
    }

    fn viewed(&self, before: &Self) -> Option<Vec<Value>> {
        let previous: HashSet<_> = before.images.iter().copied().collect();
        let mut expected = before.parts.iter().peekable();
        let mut caption = 0;
        for part in &self.parts {
            if expected.next_if_eq(&part).is_some() {
                continue;
            }
            match part {
                Part::Fields(true, _) => {}
                Part::Text(text) => caption += text.chars().count(),
                _ => return None,
            }
        }
        if expected.next().is_some() || caption > CAPTION_LIMIT {
            return None;
        }
        let added: Vec<_> = self
            .images
            .iter()
            .copied()
            .filter(|s| !previous.contains(s))
            .map(dimensions)
            .collect();
        (!added.is_empty()).then_some(added)
    }
}

fn image(v: &Value) -> bool {
    matches!(
        field(v, "type"),
        Some("input_image" | "image" | "image_url")
    )
}

fn dimensions(data: &str) -> Value {
    let payload = data
        .split_once("base64,")
        .map_or(data, |(_, payload)| payload);
    let mut result = json!({"kb":payload.len().saturating_mul(3)/4/1024});
    // Decode only the first 64 KiB of the image to inspect its header.
    let bytes = payload.as_bytes();
    if let Ok(head) = STANDARD.decode(&bytes[..bytes.len().min(87_384)])
        && let Ok(size) = imagesize::blob_size(&head)
    {
        result["w"] = json!(size.width);
        result["h"] = json!(size.height);
    }
    result
}

// Match json.dumps with unescaped Unicode and a space after commas and colons.
fn array_size(items: &[Value]) -> u64 {
    2 + 2 * items.len().saturating_sub(1) as u64 + items.iter().map(size).sum::<u64>()
}

fn size(v: &Value) -> u64 {
    match v {
        Value::Array(items) => array_size(items),
        Value::Object(_) if image(v) => 10 + v["type"].to_string().len() as u64,
        Value::Object(m) => {
            2 + 2 * m.len().saturating_sub(1) as u64
                + m.iter()
                    .map(|(k, v)| json!(k).to_string().chars().count() as u64 + 2 + size(v))
                    .sum::<u64>()
        }
        _ => v.to_string().chars().count() as u64,
    }
}

pub(super) fn event(old: &[Value], new: &[Value], when: &str, tokens: u64) -> Value {
    let before = Contents::read(old);
    let after = Contents::read(new);
    let text = tokens.saturating_sub(before.images.len() as u64 * IMAGE_TOKENS);
    let estimate = (tokens > 0).then(|| {
        (text as f64 * array_size(new) as f64 / array_size(old) as f64
            + (after.images.len() as u64 * IMAGE_TOKENS) as f64)
            .round_ties_even() as u64
    });
    let viewed = if when != "between turns" {
        after.viewed(&before)
    } else {
        None
    };
    json!({"type":"context_edit","when":when,
        "before":old.len(),"after":new.len(),"items_before":old.len(),"items_after":new.len(),
        "tokens_before":(tokens>0).then_some(tokens),"tokens_after_est":estimate,
        "images_before":before.images.len(),"images_after":after.images.len(),"viewed":viewed})
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn screenshot_insertion_is_distinct_from_rewriting_history() {
        let old = [json!({"role":"user", "content":"original"})];
        let mut header = b"\x89PNG\r\n\x1a\n\0\0\0\rIHDR".to_vec();
        header.extend(1400u32.to_be_bytes());
        header.extend(954u32.to_be_bytes());
        header.resize(8192, 0);
        let data = STANDARD.encode(header);
        for image in [
            json!({"type":"image","source":{"data":data}}),
            json!({"type":"input_image","image_url":format!("data:image/png;base64,{data}")}),
            json!({"type":"image_url","image_url":{"url":format!("data:image/png;base64,{data}")}}),
        ] {
            let mut new =
                [json!({"role":"user","content":[{"type":"text","text":"original"},image]})];
            let edit = event(&old, &new, "mid-turn", 100);
            assert_eq!(edit["viewed"], json!([{"w":1400,"h":954,"kb":8}]));
            assert!(!edit.to_string().contains(&data));
            assert!(edit["tokens_after_est"].as_u64().unwrap() < 2000);
            assert!(event(&old, &new, "between turns", 100)["viewed"].is_null());
            new[0]["content"][0]["text"] = json!("replacement");
            assert!(event(&old, &new, "mid-turn", 100)["viewed"].is_null());
        }
    }
}
