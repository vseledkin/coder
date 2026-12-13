//! Self-contained session exports with local raster images and escaped conversation text.

// Rust guideline compliant 2026-08-12

use crate::auth::field;
use anyhow::{Context, Result};
use base64::{Engine, engine::general_purpose::STANDARD};
use serde_json::Value;
use std::io::Write;

fn escaped(text: &str) -> String {
    text.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}

fn image(part: &Value) -> Option<String> {
    let data = if let Some(bytes) = field(&part["source"], "data") {
        bytes
    } else {
        let url = field(part, "image_url").or_else(|| field(&part["image_url"], "url"))?;
        url.strip_prefix("data:")?.split_once(";base64,")?.1
    };
    let bytes = STANDARD.decode(data).ok()?;
    let (mime, _) = crate::images::format(&bytes)?;
    Some(format!("data:{mime};base64,{}", STANDARD.encode(bytes)))
}

pub(crate) fn export(out: &mut impl Write, transcript: &Value) -> Result<()> {
    out.write_all(br#"<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; img-src data:">
<title>Coder conversation</title><style>
body{max-width:52rem;margin:auto;padding:2rem 5%;font:16px/1.55 system-ui;color:#202739;background:#fafbfe}
article{margin:1rem 0;padding:1.2rem;border-radius:12px;background:white;border:1px solid #dae1ed}
.user{background:#edf2ff}h2{font-size:.8rem;letter-spacing:.08em;text-transform:uppercase;color:#455481;margin:0 0 .6rem}
p,pre{white-space:pre-wrap;overflow-wrap:anywhere;margin:.4rem 0}pre{color:#eff4ff;background:#222b3b;padding:1rem;border-radius:8px}
img{display:block;max-width:100%;height:auto;margin:1rem 0}
</style><main><h1>Coder conversation</h1>"#)?;
    let items = transcript
        .get("items")
        .unwrap_or(transcript)
        .as_array()
        .context("Missing messages")?;
    for item in items {
        let role = field(item, "role").unwrap_or("tool");
        if item["type"] == "reasoning" {
            continue;
        }
        let label = match role {
            "user" => "You",
            "assistant" => "Coder",
            "developer" | "system" => "Context",
            _ => "Tool",
        };
        write!(out, "<article class=\"{}\"><h2>{label}</h2>", escaped(role))?;
        if let Some(text) = item["content"].as_str() {
            write!(out, "<p>{}</p>", escaped(text))?
        }
        for part in item["content"].as_array().into_iter().flatten() {
            match field(part, "type") {
                Some("input_image" | "image_url" | "image") => {
                    if let Some(data) = image(part) {
                        write!(
                            out,
                            "<img loading=\"lazy\" alt=\"Attached image\" src=\"{data}\">"
                        )?;
                    } else {
                        write!(out, "<p>[Image unavailable offline]</p>")?
                    }
                }
                Some("tool_use" | "tool_result") => {
                    write!(out, "<pre>{}</pre>", escaped(&part.to_string()))?
                }
                _ => {
                    if let Some(text) = field(part, "text") {
                        write!(out, "<p>{}</p>", escaped(text))?
                    }
                }
            }
        }
        for key in ["arguments", "output", "tool_calls"] {
            if let Some(value) = item.get(key) {
                write!(
                    out,
                    "<pre>{}</pre>",
                    escaped(
                        &value
                            .as_str()
                            .map(str::to_owned)
                            .unwrap_or_else(|| value.to_string())
                    )
                )?
            }
        }
        write!(out, "</article>")?;
    }
    write!(out, "</main></html>")?;
    Ok(())
}
