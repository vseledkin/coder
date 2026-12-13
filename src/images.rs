//! Attach explicitly selected images in the provider's native message format.

// Rust guideline compliant 2026-08-12

use crate::{
    auth::Store,
    config::{ANTHROPIC, RESPONSES},
};
use anyhow::{Context, Result, ensure};
use base64::{Engine, engine::general_purpose::STANDARD};
use serde_json::{Value, json};
use std::{
    fs,
    io::{Read, Write},
    path::Path,
    process::{Command, Stdio},
    time::Duration,
};
use wait_timeout::ChildExt;

const LIMIT: u64 = 4_000_000;
fn format(bytes: &[u8]) -> Option<(&'static str, &'static str)> {
    if bytes.starts_with(b"\x89PNG\r\n\x1a\n") {
        Some(("image/png", "png"))
    } else if bytes.starts_with(&[0xff, 0xd8, 0xff]) {
        Some(("image/jpeg", "jpg"))
    } else if bytes.starts_with(b"GIF87a") || bytes.starts_with(b"GIF89a") {
        Some(("image/gif", "gif"))
    } else if bytes.starts_with(b"RIFF") && bytes.get(8..12) == Some(b"WEBP") {
        Some(("image/webp", "webp"))
    } else {
        None
    }
}
pub fn attach(dir: &Store, path: &Path, provider: &str, item: &mut Value) -> Result<()> {
    ensure!(path.is_file(), "Image path must name a file");
    let mut bytes = Vec::new();
    fs::File::open(path)?
        .take(LIMIT + 1)
        .read_to_end(&mut bytes)?;
    ensure!(bytes.len() as u64 <= LIMIT, "Image exceeds {LIMIT} bytes");
    let (mime, ext) = format(&bytes).context("Expected a PNG, JPEG, GIF or WebP image")?;
    let folder = dir.0.join("images");
    fs::create_dir_all(&folder)?;
    let number = fs::read_dir(&folder)?
        .flatten()
        .filter_map(|e| e.path().file_stem()?.to_str()?.parse::<u64>().ok())
        .max()
        .unwrap_or_default()
        .checked_add(1)
        .context("Image index exhausted")?;
    fs::File::create_new(folder.join(format!("{number:04}.{ext}")))?.write_all(&bytes)?;
    let data = STANDARD.encode(&bytes);
    let image = match provider {
        RESPONSES => json!({"type":"input_image","image_url":format!("data:{mime};base64,{data}")}),
        ANTHROPIC => {
            json!({"type":"image","source":{"type":"base64","media_type":mime,"data":data}})
        }
        _ => json!({"type":"image_url","image_url":{"url":format!("data:{mime};base64,{data}")}}),
    };
    if let Some(t) = item["content"].as_str() {
        item["content"] = json!([{"type":"text","text":t}]);
    }
    item["content"]
        .as_array_mut()
        .context("Expected message content")?
        .push(image);
    Ok(())
}

pub fn clipboard() -> Result<tempfile::NamedTempFile> {
    let file = tempfile::Builder::new()
        .prefix("coder-")
        .suffix(".png")
        .tempfile()?;
    let mut cmd = if cfg!(target_os = "macos") {
        let mut cmd = Command::new("/usr/bin/osascript");
        cmd.args([
            "-e",
            r#"on run argv
set f to open for access POSIX file (item 1 of argv) with write permission
try
write (the clipboard as «class PNGf») to f
end try
close access f
end run"#,
        ])
        .arg(file.path())
        .stdout(Stdio::null());
        cmd
    } else {
        let mut cmd = if std::env::var_os("WAYLAND_DISPLAY").is_some() {
            let mut c = Command::new("wl-paste");
            c.args(["--type", "image/png"]);
            c
        } else {
            let mut c = Command::new("xclip");
            c.args(["-selection", "clipboard", "-t", "image/png", "-o"]);
            c
        };
        cmd.stdout(file.reopen()?);
        cmd
    };
    let mut child = cmd.stdin(Stdio::null()).stderr(Stdio::null()).spawn()?;
    if child.wait_timeout(Duration::from_secs(5))?.is_none() {
        let _ = child.kill();
        child.wait()?;
    }
    let len = file.as_file().metadata()?.len();
    ensure!(
        len > 0 && len <= LIMIT,
        "No PNG image under 4 MB on clipboard"
    );
    Ok(file)
}
