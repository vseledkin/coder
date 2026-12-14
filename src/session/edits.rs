//! Describe transcript edits without copying image data into logs or token estimates.

// Rust guideline compliant 2026-08-12

use crate::auth::field;
use base64::{
    Engine,
    engine::general_purpose::{STANDARD, STANDARD_NO_PAD},
};
use serde::{Deserialize, Serialize};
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
                    && let Some(text) = v["text"].as_str()
                {
                    self.parts.push(Part::Text(text));
                    return;
                }
                let user = v["role"] == "user" && matches!(kind, None | Some("message"));
                let body = if kind == Some("function_call_output") {
                    "output"
                } else {
                    "content"
                };
                let own = fields
                    .iter()
                    .filter(|(k, _)| *k != body)
                    .map(|(k, v)| (k.as_str(), v))
                    .collect();
                self.parts.push(Part::Fields(user, own));
                self.visit(&v[body]);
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
    let bytes = &payload.as_bytes()[..payload.len().min(87_384)];
    if let Ok(head) = STANDARD
        .decode(bytes)
        .or_else(|_| STANDARD_NO_PAD.decode(bytes))
        && let Ok(size) = imagesize::blob_size(&head)
    {
        result["w"] = json!(size.width);
        result["h"] = json!(size.height);
    }
    result
}

// Match json.dumps with unescaped Unicode and a space after commas and colons.
fn array_size(items: &[Value], images: &mut u64) -> u64 {
    2 + 2 * items.len().saturating_sub(1) as u64
        + items.iter().map(|v| size(v, images)).sum::<u64>()
}

fn size(v: &Value, images: &mut u64) -> u64 {
    match v {
        Value::Array(items) => array_size(items, images),
        Value::Object(_) if image(v) => {
            *images += 1;
            10 + v["type"].to_string().len() as u64
        }
        Value::Object(m) => {
            2 + 2 * m.len().saturating_sub(1) as u64
                + m.iter()
                    .map(|(k, v)| json!(k).to_string().chars().count() as u64 + 2 + size(v, images))
                    .sum::<u64>()
        }
        _ => v.to_string().chars().count() as u64,
    }
}

/// Keep only counts for a pending edit. The last good transcript must
/// remain available for rollback even if a second edit replaces the first.
#[derive(Serialize, Deserialize)]
pub(super) struct Footprint {
    items: usize,
    chars: u64,
    images: u64,
}

impl Footprint {
    pub(super) fn read(items: &[Value]) -> Self {
        let mut images = 0;
        let chars = array_size(items, &mut images);
        Self {
            items: items.len(),
            chars,
            images,
        }
    }

    pub(super) fn change(&self, new: &[Value], when: &str, tokens: u64) -> Value {
        let after = Self::read(new);
        let text = tokens.saturating_sub(self.images.saturating_mul(IMAGE_TOKENS));
        let estimate = (tokens > 0 && self.chars > 0).then(|| {
            (text as f64 * after.chars as f64 / self.chars as f64
                + (after.images * IMAGE_TOKENS) as f64)
                .round_ties_even() as u64
        });
        json!({"type":"context_edit","when":when,
            "before":self.items,"after":after.items,"items_before":self.items,"items_after":after.items,
            "tokens_before":(tokens>0).then_some(tokens),"tokens_after_est":estimate,
            "images_before":self.images,"images_after":after.images,"viewed":null})
    }
}

pub(super) fn event(old: &[Value], new: &[Value], when: &str, tokens: u64) -> Value {
    let mut change = Footprint::read(old).change(new, when, tokens);
    if when != "between turns" {
        change["viewed"] = json!(Contents::read(new).viewed(&Contents::read(old)));
    }
    change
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
        let data = STANDARD.encode(&header);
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
        let image = json!({"type":"image","source":{"data":STANDARD_NO_PAD.encode(header)}});
        let before = [
            json!({"role":"user","content":""}),
            json!({"role":"assistant","content":"ok"}),
            json!({"role":"user","content":[{"type":"image","source":{"data":"AAAA"}}]}),
        ];
        let mut labelled = before.clone();
        labelled[0]["content"] = json!([
            {"type":"text","text":""},{"type":"text","text":"[screenshots]"},image,image
        ]);
        let size = json!({"w":1400,"h":954,"kb":8});
        let viewed =
            |old: &[Value], new: &[Value]| event(old, new, "mid-turn", 100)["viewed"].clone();
        assert_eq!(viewed(&before, &labelled), json!([size, size]));
        let mut swapped = before.clone();
        swapped[2]["content"] = json!([image]);
        assert_eq!(viewed(&before, &swapped), json!([size]));
        assert!(viewed(&labelled, &before).is_null());
        assert!(viewed(&before, &swapped[1..]).is_null());
        labelled[0]["content"][1]["text"] = json!("x".repeat(CAPTION_LIMIT + 1));
        assert!(viewed(&before, &labelled).is_null());
    }
}
