//! Self-contained session exports with local raster images and escaped conversation text.

// Rust guideline compliant 2026-08-12

use crate::{
    auth::{Store, field},
    history, images,
};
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

/// Render assistant Markdown without allowing markup, remote images or active URLs.
fn markdown(text: &str) -> String {
    use pulldown_cmark::{Event, Options, Parser, Tag, TagEnd, html};
    let parser = Parser::new_ext(text, Options::ENABLE_TABLES | Options::ENABLE_STRIKETHROUGH);
    let mut link = false;
    let safe = parser.filter_map(|event| match event {
        Event::Html(raw) | Event::InlineHtml(raw) => Some(Event::Text(raw)),
        Event::Start(Tag::Image { .. }) | Event::End(TagEnd::Image) => None,
        Event::Start(Tag::Link { ref dest_url, .. }) => {
            link = dest_url.starts_with("https://") || dest_url.starts_with("http://");
            link.then_some(event)
        }
        Event::End(TagEnd::Link) => link.then_some(event),
        _ => Some(event),
    });
    let mut rendered = String::new();
    html::push_html(&mut rendered, safe);
    rendered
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

pub(crate) fn export(out: &mut impl Write, dir: &Store) -> Result<()> {
    out.write_all(br#"<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; img-src data:">
<title>Coder conversation</title><style>
body{max-width:52rem;margin:auto;padding:2rem 5%;font:16px/1.55 system-ui;color:#202739;background:#fafbfe}
article{margin:1rem 0;padding:1.2rem;border-radius:12px;background:white;border:1px solid #dae1ed}
.user{background:#edf2ff}article>h2:first-child{font-size:.8rem;letter-spacing:.08em;text-transform:uppercase;color:#455481;margin:0 0 .6rem}
article{overflow-wrap:anywhere;overflow-x:auto}table{border-collapse:collapse}th,td{border:1px solid #dae1ed;padding:.35rem .6rem}
p,pre{white-space:pre-wrap;overflow-wrap:anywhere;margin:.4rem 0}pre{color:#eff4ff;background:#222b3b;padding:1rem;border-radius:8px}
img{display:block;max-width:100%;height:auto;margin:1rem 0}
summary{cursor:pointer;font-weight:600}header p,footer,.note{color:#52637c;font-size:.9rem}
h1{line-height:1.2;overflow-wrap:anywhere;margin-bottom:.4rem}
</style><main>"#)?;
    let record = history::Record::archive(dir)?;
    write!(
        out,
        "<header><h1>{}</h1><p>{} · {} · {}</p>",
        escaped(record.display_title()),
        escaped(&record.route.model),
        escaped(&record.route.effort),
        escaped(&record.cwd.to_string_lossy())
    )?;
    if let Some(summary) = history::usage_summary(dir)? {
        write!(out, "<p>{}</p>", escaped(&summary))?;
    }
    write!(out, "</header>")?;
    if dir.0.join("log/journal.jsonl").try_exists()? {
        render_events(out, dir, images::limit(&record.config))?;
    } else {
        let transcript = history::session_json(dir, "transcript.json", Value::Null)?;
        render_transcript(out, &transcript)?;
    }
    write!(
        out,
        "<footer>Coder session {}</footer></main></html>",
        escaped(&record.id)
    )?;
    Ok(())
}

fn render_events(out: &mut impl Write, dir: &Store, limit: u64) -> Result<()> {
    let mut command = None;
    for e in history::timeline(dir)? {
        let text = field(&e, "text").unwrap_or_default();
        match history::kind(&e) {
            Some("user") => {
                let label = if e["context_only"] == true {
                    "Shared output"
                } else if e["queued"] == true {
                    "You · queued"
                } else {
                    "You"
                };
                write!(
                    out,
                    "<article class=\"user\"><h2>{label}</h2><p>{}</p>",
                    escaped(history::user_text(&e))
                )?;
                let mut shown = 0;
                for (mime, bytes) in history::pictures(dir, &e, limit) {
                    write!(
                        out,
                        "<img loading=\"lazy\" alt=\"Attached image\" src=\"data:{mime};base64,{}\">",
                        STANDARD.encode(bytes)
                    )?;
                    shown += 1;
                }
                if e["images"].as_u64().unwrap_or_default() > shown {
                    write!(out, "<p>[Image unavailable offline]</p>")?;
                }
                write!(out, "</article>")?;
            }
            Some("assistant") => {
                write!(out, "<article><h2>Coder</h2>{}</article>", markdown(text))?
            }
            Some("tool_call" | "tool_start") => {
                let name = field(&e, "tool")
                    .or_else(|| field(&e, "name"))
                    .unwrap_or("Tool");
                let args = field(&e, "args")
                    .and_then(|s| serde_json::from_str::<Value>(s).ok())
                    .unwrap_or_else(|| e["args"].clone());
                command = field(&args, "command").map(str::to_owned);
                if name == "finish" {
                    write!(
                        out,
                        "<article><h2>Coder</h2>{}</article>",
                        markdown(field(&args, "summary").unwrap_or_default())
                    )?;
                    continue;
                }
                let content = if let Some(cmd) = &command {
                    format!("$ {cmd}")
                } else if let Some(value) = field(&args, "summary")
                    .or_else(|| field(&args, "patch"))
                    .or_else(|| field(&args, "path"))
                {
                    value.to_owned()
                } else {
                    args.to_string()
                };
                write!(
                    out,
                    "<article><h2>{}</h2><pre>{}</pre></article>",
                    escaped(name),
                    escaped(&content)
                )?;
            }
            Some("tool_result" | "tool_end") => {
                let result = history::tool_result(dir, &e, command.take().as_deref());
                let count = result.lines().count();
                write!(
                    out,
                    "<details><summary>Tool output · {count} lines</summary><pre>"
                )?;
                // Match Freehand's 400-line HTML preview, keeping the final exit status.
                if count > 400 {
                    for line in result.lines().take(200) {
                        writeln!(out, "{}", escaped(line))?;
                    }
                    writeln!(out, "… {} lines omitted …", count - 400)?;
                    for line in result.lines().skip(count - 200) {
                        writeln!(out, "{}", escaped(line))?;
                    }
                } else {
                    write!(out, "{}", escaped(&result))?;
                }
                write!(out, "</pre></details>")?;
            }
            Some("interrupt") => write!(out, "<p class=\"note\">Interrupted</p>")?,
            Some("transcript_edit") => {
                write!(out, "<p class=\"note\">{}</p>", history::edit_note(&e))?
            }
            Some("compaction" | "compaction_failed") => write!(
                out,
                "<p class=\"note\">{}</p>",
                escaped(&history::compaction_note(&e))
            )?,
            Some("refusal") => {
                write!(out, "<p class=\"note\">The model declined to continue.</p>")?
            }
            _ => {}
        }
    }
    Ok(())
}

fn render_transcript(out: &mut impl Write, transcript: &Value) -> Result<()> {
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
    Ok(())
}
