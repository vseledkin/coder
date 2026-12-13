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

pub(crate) const LIMIT: u64 = 4_000_000;

/// Resolve a single image path pasted by the terminal without invoking a shell.
pub(crate) fn pasted_path(text: &str) -> Option<String> {
    let raw = text.trim_matches(' ');
    let quoted = ['"', '\'']
        .into_iter()
        .find_map(|quote| raw.strip_prefix(quote)?.strip_suffix(quote));
    let path = quoted.unwrap_or(raw);
    if path.starts_with('@') || path.contains('"') || path.chars().any(char::is_control) {
        return None;
    }
    let ext = Path::new(path).extension()?.to_str()?;
    if !matches!(
        ext.to_ascii_lowercase().as_str(),
        "png" | "jpg" | "jpeg" | "gif" | "webp"
    ) {
        return None;
    }
    // A backslash can be part of a real POSIX filename. Prefer the literal spelling.
    if Path::new(path).is_file() {
        return Some(path.to_owned());
    }
    if quoted.is_some() || !path.contains('\\') {
        return None;
    }
    let mut chars = path.chars();
    let mut decoded = String::new();
    while let Some(c) = chars.next() {
        decoded.push(if c == '\\' { chars.next()? } else { c });
    }
    Path::new(&decoded).is_file().then_some(decoded)
}

pub(crate) fn references(text: &str) -> impl Iterator<Item = (std::ops::Range<usize>, &Path)> {
    static IMAGE: std::sync::LazyLock<regex::Regex> = std::sync::LazyLock::new(|| {
        // A closing quote already ends the path, even when more prose follows.
        regex::Regex::new(r#"(?i)(?:^|\s)(@(?:"([^"\n]+\.(?:png|jpe?g|gif|webp))"|([^\s"]+\.(?:png|jpe?g|gif|webp))\b))"#).expect("valid image pattern")
    });
    IMAGE.captures_iter(text).filter_map(|m| {
        Some((
            m.get(1)?.range(),
            Path::new(m.get(2).or_else(|| m.get(3))?.as_str()),
        ))
    })
}

pub(crate) fn format(bytes: &[u8]) -> Option<(&'static str, &'static str)> {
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
pub fn read(path: &Path) -> Result<Vec<u8>> {
    ensure!(path.is_file(), "Image path must name a file");
    let mut bytes = Vec::new();
    fs::File::open(path)?
        .take(LIMIT + 1)
        .read_to_end(&mut bytes)?;
    ensure!(bytes.len() as u64 <= LIMIT, "Image exceeds {LIMIT} bytes");
    Ok(bytes)
}

pub fn attach(dir: &Store, bytes: &[u8], provider: &str, item: &mut Value) -> Result<String> {
    ensure!(bytes.len() as u64 <= LIMIT, "Image exceeds {LIMIT} bytes");
    let (mime, ext) = format(bytes).context("Expected a PNG, JPEG, GIF or WebP image")?;
    let folder = dir.0.join("images");
    fs::create_dir_all(&folder)?;
    let number = fs::read_dir(&folder)?
        .flatten()
        .filter_map(|e| e.path().file_stem()?.to_str()?.parse::<u64>().ok())
        .max()
        .unwrap_or_default()
        .checked_add(1)
        .context("Image index exhausted")?;
    let name = format!("{number:04}.{ext}");
    fs::File::create_new(folder.join(&name))?.write_all(bytes)?;
    let data = STANDARD.encode(bytes);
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
    Ok(name)
}

fn run(mut command: Command, seconds: u64) -> Result<()> {
    let mut child = command.stdin(Stdio::null()).stderr(Stdio::null()).spawn()?;
    if child.wait_timeout(Duration::from_secs(seconds))?.is_none() {
        let _ = child.kill();
        child.wait()?;
    }
    Ok(())
}

#[cfg(target_os = "macos")]
fn mac_clipboard(kind: &str, path: &Path) -> Result<()> {
    let mut command = Command::new("/usr/bin/osascript");
    command
        .args([
            "-e",
            &format!(
                r#"on run argv
set f to open for access POSIX file (item 1 of argv) with write permission
try
write (the clipboard as «class {kind}») to f
end try
close access f
end run"#
            ),
        ])
        .arg(path)
        .stdout(Stdio::null());
    run(command, 5)
}

#[cfg(target_os = "macos")]
fn convert_tiff(source: &Path, path: &Path) -> Result<()> {
    let mut command = Command::new("/usr/bin/sips");
    command
        .args(["-s", "format", "png"])
        .arg(source)
        .arg("--out")
        .arg(path)
        .stdout(Stdio::null());
    run(command, 10)
}

pub fn clipboard() -> Result<tempfile::NamedTempFile> {
    let file = tempfile::Builder::new()
        .prefix("coder-")
        .suffix(".png")
        .tempfile()?;
    #[cfg(target_os = "macos")]
    {
        mac_clipboard("PNGf", file.path())?;
        if fs::metadata(file.path())?.len() == 0 {
            let tiff = tempfile::Builder::new().suffix(".tiff").tempfile()?;
            mac_clipboard("TIFF", tiff.path())?;
            if fs::metadata(tiff.path())?.len() > 0 {
                convert_tiff(tiff.path(), file.path())?;
            }
        }
    }
    #[cfg(not(target_os = "macos"))]
    {
        let mut command = if std::env::var_os("WAYLAND_DISPLAY").is_some() {
            let mut c = Command::new("wl-paste");
            c.args(["--type", "image/png"]);
            c
        } else {
            let mut c = Command::new("xclip");
            c.args(["-selection", "clipboard", "-t", "image/png", "-o"]);
            c
        };
        command.stdout(file.reopen()?);
        run(command, 5)?;
    }
    ensure!(
        format(&read(file.path())?).is_some_and(|(_, ext)| ext == "png"),
        "No PNG image under 4 MB on clipboard"
    );
    Ok(file)
}

#[cfg(all(test, target_os = "macos"))]
#[test]
fn clipboard_tiff_conversion_produces_a_png() {
    let dir = tempfile::tempdir().unwrap();
    let original = dir.path().join("input.png");
    fs::write(&original,STANDARD.decode("iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAQAAAC1HAwCAAAAC0lEQVR42mNk+A8AAQUBAScY42YAAAAASUVORK5CYII=").unwrap()).unwrap();
    let tiff = dir.path().join("copy.tiff");
    let out = dir.path().join("output.png");
    let result = Command::new("/usr/bin/sips")
        .args(["-s", "format", "tiff"])
        .arg(original)
        .arg("--out")
        .arg(&tiff)
        .output()
        .unwrap();
    assert!(result.status.success());
    fs::write(&out, []).unwrap();
    convert_tiff(&tiff, &out).unwrap();
    assert!(fs::read(out).unwrap().starts_with(b"\x89PNG\r\n\x1a\n"));
}

/// Resolve paths mentioned by the user, without interpreting shell expressions.
pub(crate) fn mentioned(text: &str) -> impl Iterator<Item = std::path::PathBuf> + '_ {
    static PATHS: std::sync::LazyLock<regex::Regex> = std::sync::LazyLock::new(|| {
        regex::Regex::new(r#"(?i)@?(?:'([^'\r\n]+?\.(?:png|jpe?g|gif|webp))'|"([^"\r\n]+?\.(?:png|jpe?g|gif|webp))"|((?:[^\s'"\\]|[\u00a0\u202f]|\\.)+\.(?:png|jpe?g|gif|webp)))"#).expect("valid path pattern")
    });
    PATHS.captures_iter(text).filter_map(|m| {
        let whole = m.get(0)?;
        if whole.as_str().starts_with('@')
            || (m.get(3).is_some()
                && text[whole.end()..]
                    .starts_with(|c: char| !c.is_whitespace() && !",.;:)!?".contains(c)))
        {
            return None;
        }
        let raw = m.get(1).or_else(|| m.get(2)).or_else(|| m.get(3))?.as_str();
        let home = raw
            .strip_prefix("~/")
            .and_then(|p| std::env::home_dir().map(|h| h.join(p)));
        let path = home.as_deref().map_or(Some(raw), Path::to_str)?;
        let path = if m.get(3).is_some() {
            pasted_path(path)?
        } else {
            path.into()
        };
        Path::new(&path).is_file().then(|| path.into())
    })
}
