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
    io::Read,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::Duration,
};
use wait_timeout::ChildExt;

mod boundary;
pub(crate) use boundary::starts_drop;
mod captures;
pub(crate) use captures::Drops;
pub(crate) mod storage;
pub(crate) const LIMIT: u64 = 4_000_000;

/// Only transportable image addresses may leave the machine. Local file
/// references need explicit capture before constructing a provider request.
fn remote_url(value: &str) -> bool {
    reqwest::Url::parse(value)
        .is_ok_and(|url| matches!(url.scheme(), "http" | "https") && url.has_host())
}

pub(crate) fn image_url(value: &str) -> bool {
    value.starts_with("data:image/") || remote_url(value)
}

/// Quote a literal path for a terminal mention. Backslashes in a filename
/// remain literal. Only a quote inside the double-quoted form needs escaping.
pub(crate) fn quoted_path(path: &str) -> String {
    if path.contains('"') && !path.contains('\'') {
        format!("'{path}'")
    } else {
        format!("\"{}\"", path.replace('"', "\\\""))
    }
}

/// Resolve a single image path pasted by the terminal without invoking a shell.
pub(crate) fn pasted_path(text: &str) -> Option<String> {
    // Prefer a literal filename. Clipboard providers can append a line
    // ending or pad a dropped path with spaces.
    let trimmed = text.trim();
    if trimmed.len() != text.len()
        && let Some(literal) = drop_path(text)
    {
        return Some(literal);
    }
    drop_path(trimmed)
}

fn drop_path(raw: &str) -> Option<String> {
    let quoted = ['"', '\'']
        .into_iter()
        .find_map(|quote| raw.strip_prefix(quote)?.strip_suffix(quote));
    let path = quoted.unwrap_or(raw);
    if path.starts_with('@')
        || path
            .chars()
            .any(|c| c.is_control() && !matches!(c, '\t' | '\n'))
    {
        return None;
    }
    let ext = Path::new(path).extension()?.to_str()?;
    if !matches!(
        ext.to_ascii_lowercase().as_str(),
        "png" | "jpg" | "jpeg" | "gif" | "webp"
    ) {
        return None;
    }
    resolve(path, quoted.is_none())
}

fn existing(path: &str) -> Option<String> {
    let home = path
        .strip_prefix("~/")
        .and_then(|tail| std::env::home_dir().map(|h| h.join(tail)));
    let path = home.as_deref().map_or(Some(path), Path::to_str)?;
    if Path::new(path).is_file() {
        return Some(path.into());
    }
    // macOS uses a narrow no-break space before AM/PM in screenshot names.
    let (stem, ext) = path.rsplit_once('.')?;
    let prefix = stem
        .strip_suffix("AM")
        .or_else(|| stem.strip_suffix("PM"))?;
    let other = if let Some(s) = prefix.strip_suffix(' ') {
        format!("{s}\u{202f}")
    } else {
        format!("{} ", prefix.strip_suffix('\u{202f}')?)
    };
    let candidate = format!("{other}{}.{ext}", &stem[prefix.len()..]);
    Path::new(&candidate).is_file().then_some(candidate)
}

fn windows(path: &str) -> bool {
    let bytes = path.as_bytes();
    (bytes.len() >= 3
        && bytes[0].is_ascii_alphabetic()
        && bytes[1] == b':'
        && matches!(bytes[2], b'/' | b'\\'))
        || path
            .strip_prefix(r"\\")
            .or_else(|| path.strip_prefix("//"))
            .is_some_and(|p| {
                p.split(['\\', '/'])
                    .take(3)
                    .filter(|s| !s.is_empty())
                    .count()
                    == 3
            })
}

fn translate(path: &str) -> Option<String> {
    if !cfg!(target_os = "linux") {
        return None;
    }
    translate_with(Command::new("wslpath"), path)
}

fn translate_with(mut command: Command, path: &str) -> Option<String> {
    let mut child = command
        .args(["-a", "-u", path])
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .ok()?;
    if !child
        .wait_timeout(Duration::from_secs(2))
        .ok()
        .flatten()
        .is_some_and(|s| s.success())
    {
        let _ = child.kill();
        let _ = child.wait();
        return None;
    }
    let mut out = String::new();
    child
        .stdout
        .take()?
        .take(8192)
        .read_to_string(&mut out)
        .ok()?;
    let out = out.trim_end_matches(['\n', '\r']);
    if !Path::new(out).is_absolute() || out.contains('"') || out.chars().any(char::is_control) {
        return None;
    }
    existing(out)
}

pub(crate) fn resolve(path: &str, escaped: bool) -> Option<String> {
    if let Some(file) = existing(path) {
        return Some(file);
    }
    if windows(path) {
        return translate(path);
    }
    if !escaped || !path.contains('\\') {
        return None;
    }
    let mut chars = path.chars();
    let mut decoded = String::new();
    while let Some(c) = chars.next() {
        decoded.push(if c == '\\' { chars.next()? } else { c });
    }
    existing(&decoded)
}

pub(crate) fn references(text: &str) -> impl Iterator<Item = (std::ops::Range<usize>, PathBuf)> {
    static IMAGE: std::sync::LazyLock<regex::Regex> = std::sync::LazyLock::new(|| {
        // A closing quote already ends the path, even when more prose follows.
        regex::Regex::new(r#"(?i)(?:^|\s)(@(?:"((?:\\"|[^"\r])+\.(?:png|jpe?g|gif|webp))"|'([^'\r]+\.(?:png|jpe?g|gif|webp))'|((?:[^\s"\\]|[\u00a0\u202f]|\\.)+\.(?:png|jpe?g|gif|webp))\b))"#).expect("valid image pattern")
    });
    IMAGE.captures_iter(text).filter_map(|m| {
        if let Some(raw) = m.get(4)
            && !boundary::ends_name(&text[raw.end()..])
        {
            return None;
        }
        let path = if let Some(quoted) = m.get(2) {
            PathBuf::from(quoted.as_str().replace("\\\"", "\""))
        } else {
            PathBuf::from(m.get(3).or_else(|| m.get(4))?.as_str())
        };
        Some((m.get(1)?.range(), path))
    })
}

/// Reserve visible marker numbers, including literal examples. Drafts,
/// submitted text and attachment labels must agree on each file number.
pub(crate) fn numbered_references(
    text: &str,
) -> impl Iterator<Item = (usize, std::ops::Range<usize>, PathBuf)> {
    let mut reserved = std::collections::HashSet::new();
    if text.contains("[Image #") {
        reserved.extend(markers(text).map(|m| m.as_str()));
    }
    let mut number = 0;
    references(text).map(move |(span, path)| {
        number += 1;
        while !reserved.is_empty() && reserved.contains(format!("[Image #{number}]").as_str()) {
            number += 1;
        }
        (number, span, path)
    })
}

/// Only markers bound to captured clipboard bytes are attachments. A marker
/// inside a quoted file name belongs to the file reference.
pub(crate) fn markers(text: &str) -> impl Iterator<Item = regex::Match<'_>> {
    static MARKER: std::sync::LazyLock<regex::Regex> = std::sync::LazyLock::new(|| {
        regex::Regex::new(r"\[Image #[0-9]+\]").expect("valid clipboard marker")
    });
    outside_paths(text, &MARKER)
}

fn outside_paths<'a>(
    text: &'a str,
    marker: &'static regex::Regex,
) -> impl Iterator<Item = regex::Match<'a>> {
    let mut paths = references(text).peekable();
    marker.find_iter(text).filter(move |m| {
        while paths.peek().is_some_and(|(span, _)| span.end <= m.start()) {
            paths.next();
        }
        paths.peek().is_none_or(|(span, _)| span.start >= m.end())
    })
}

/// Keep paths for later reattachment, but omit clipboard-only tokens from recall.
pub(crate) fn recall(text: &str, captured: impl Fn(&str) -> bool) -> String {
    if !text.contains("[Image #") {
        return text.to_owned();
    }
    let mut result = String::new();
    let mut start = 0;
    for m in markers(text).filter(|m| captured(m.as_str())) {
        result.push_str(&text[start..m.start()]);
        start = m.end() + usize::from(text[m.end()..].starts_with(' '));
    }
    result.push_str(&text[start..]);
    result
}

pub(crate) fn retain_referenced(drops: &mut Drops, text: &str) {
    if drops.is_empty() {
        return;
    }
    let paths = references(text)
        .map(|(_, path)| path)
        .collect::<std::collections::HashSet<_>>();
    let tags = markers(text)
        .map(|m| m.as_str())
        .collect::<std::collections::HashSet<_>>();
    drops
        .images
        .retain(|key, _| paths.contains(Path::new(key)) || tags.contains(key.as_str()));
    drops.retain_outputs(text);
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
pub(crate) fn limit(config: &Value) -> u64 {
    let value = &config["image_max_bytes"];
    value
        .as_u64()
        .or_else(|| value.as_str()?.trim().parse().ok())
        .filter(|&n| n > 0)
        .unwrap_or(LIMIT)
}

pub fn read(path: &Path, limit: u64) -> Result<Vec<u8>> {
    ensure!(path.is_file(), "Image path must name a file");
    let mut bytes = Vec::new();
    fs::File::open(path)?
        .take(limit.saturating_add(1))
        .read_to_end(&mut bytes)?;
    ensure!(bytes.len() as u64 <= limit, "Image exceeds {limit} bytes");
    Ok(bytes)
}

pub fn attach(
    dir: &Store,
    images: &[Vec<u8>],
    provider: &str,
    item: &mut Value,
    limit: u64,
) -> Result<Vec<String>> {
    if images.is_empty() {
        return Ok(Vec::new());
    }
    if let Some(t) = item["content"].as_str() {
        item["content"] = json!([{"type":"text","text":t}]);
    }
    let parts = item["content"]
        .as_array_mut()
        .context("Expected message content")?;
    let mut files = Vec::with_capacity(images.len());
    for bytes in images {
        ensure!(bytes.len() as u64 <= limit, "Image exceeds {limit} bytes");
        let (mime, ext) = format(bytes).context("Expected a PNG, JPEG, GIF or WebP image")?;
        let data = STANDARD.encode(bytes);
        parts.push(match provider {
            RESPONSES => {
                json!({"type":"input_image","image_url":format!("data:{mime};base64,{data}")})
            }
            ANTHROPIC => {
                json!({"type":"image","source":{"type":"base64","media_type":mime,"data":data}})
            }
            _ => {
                json!({"type":"image_url","image_url":{"url":format!("data:{mime};base64,{data}")}})
            }
        });
        files.push((ext, bytes.as_slice()));
    }
    storage::save(dir, &files)
}

fn run(mut command: Command, seconds: u64) -> Result<()> {
    let mut child = command.stdin(Stdio::null()).stderr(Stdio::null()).spawn()?;
    let Some(status) = child.wait_timeout(Duration::from_secs(seconds))? else {
        let _ = child.kill();
        child.wait()?;
        anyhow::bail!("Clipboard command timed out");
    };
    ensure!(status.success(), "Clipboard command failed with {status}");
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

#[cfg(target_os = "macos")]
fn capture(file: &tempfile::NamedTempFile) -> Result<()> {
    mac_clipboard("PNGf", file.path())?;
    if fs::metadata(file.path())?.len() == 0 {
        let tiff = tempfile::Builder::new().suffix(".tiff").tempfile()?;
        mac_clipboard("TIFF", tiff.path())?;
        if fs::metadata(tiff.path())?.len() > 0 {
            convert_tiff(tiff.path(), file.path())?;
        }
    }
    Ok(())
}

#[cfg(not(target_os = "macos"))]
fn capture(file: &tempfile::NamedTempFile) -> Result<()> {
    let wayland = std::env::var_os("WAYLAND_DISPLAY").is_some_and(|s| !s.is_empty());
    linux_clipboard(file, wayland, |name| Command::new(name))
}

#[cfg(any(not(target_os = "macos"), test))]
fn linux_clipboard(
    file: &tempfile::NamedTempFile,
    wayland: bool,
    command: impl Fn(&str) -> Command,
) -> Result<()> {
    for name in ["wl-paste", "xclip"] {
        if name == "wl-paste" && !wayland {
            continue;
        }
        let mut list = command(name);
        let mut paste = command(name);
        if name == "wl-paste" {
            list.arg("--list-types");
            paste.args(["--type", "image/png"]);
        } else {
            list.args(["-selection", "clipboard", "-t", "TARGETS", "-o"]);
            paste.args(["-selection", "clipboard", "-t", "image/png", "-o"]);
        }
        let types = tempfile::NamedTempFile::new()?;
        list.stdout(types.reopen()?);
        if run(list, 5).is_err() {
            continue;
        }
        let offered = read(types.path(), 65536)?;
        if String::from_utf8_lossy(&offered)
            .split_whitespace()
            .any(|t| t == "image/png")
        {
            paste.stdout(file.reopen()?);
            return run(paste, 5);
        }
    }
    anyhow::bail!("No PNG image available through wl-paste or xclip")
}

pub fn clipboard(limit: u64) -> Result<Vec<u8>> {
    capture_png(limit, capture)
}

fn capture_png(
    limit: u64,
    write: impl FnOnce(&tempfile::NamedTempFile) -> Result<()>,
) -> Result<Vec<u8>> {
    let file = tempfile::Builder::new()
        .prefix("coder-")
        .suffix(".png")
        .tempfile()?;
    write(&file)?;
    let bytes = read(file.path(), limit)?;
    ensure!(
        format(&bytes).is_some_and(|(_, ext)| ext == "png"),
        "No PNG image on the clipboard"
    );
    Ok(bytes)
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

static PATHS: std::sync::LazyLock<regex::Regex> = std::sync::LazyLock::new(|| {
    regex::Regex::new(r#"(?i)@?(?:'([^'\r\n]+?\.(?:png|jpe?g|gif|webp))'|"([^"\r\n]+?\.(?:png|jpe?g|gif|webp))"|((?:[^\s'"\\]|[\u00a0\u202f]|\\.)+\.(?:png|jpe?g|gif|webp)))"#).expect("valid path pattern")
});

/// Recognize one literal path or a terminal drop consisting entirely of image paths.
pub(crate) fn pasted_paths(text: &str) -> Option<Vec<String>> {
    if let Some(path) = pasted_path(text) {
        return Some(vec![path]);
    }
    let text = text.trim();
    if text.contains(['\n', '\r']) || text.len() > 65536 || !text.contains(' ') {
        return None;
    }
    let mut paths = Vec::new();
    let mut end = 0;
    for m in PATHS.find_iter(text) {
        if !text[end..m.start()].trim().is_empty() || (end != 0 && end == m.start()) {
            return None;
        }
        paths.push(pasted_path(m.as_str())?);
        end = m.end();
    }
    (paths.len() > 1 && text[end..].trim().is_empty()).then_some(paths)
}

/// Resolve paths mentioned by the user, without interpreting shell expressions.
pub(crate) fn mentioned(text: &str) -> impl Iterator<Item = std::path::PathBuf> + '_ {
    let mut explicit = references(text).map(|(span, _)| span).peekable();
    PATHS.captures_iter(text).filter_map(move |m| {
        let whole = m.get(0)?;
        while explicit
            .peek()
            .is_some_and(|span| span.end <= whole.start())
        {
            explicit.next();
        }
        if explicit.peek().is_some_and(|span| span.start < whole.end())
            || whole.as_str().starts_with('@')
            || (m.get(3).is_some() && !boundary::ends_name(&text[whole.end()..]))
        {
            return None;
        }
        let raw = m.get(1).or_else(|| m.get(2)).or_else(|| m.get(3))?.as_str();
        resolve(raw, m.get(3).is_some()).map(Into::into)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn clipboard_capture_removes_staging_files_on_success_and_failure() {
        let png = b"\x89PNG\r\n\x1a\nexample";
        for (data, limit, valid) in [
            (png.as_slice(), 128, true),
            (png.as_slice(), 4, false),
            (b"plain text".as_slice(), 128, false),
        ] {
            let mut path = PathBuf::new();
            let capture = capture_png(limit, |file| {
                path = file.path().to_owned();
                fs::write(&path, data)?;
                Ok(())
            });
            assert!(!path.exists());
            assert_eq!(capture.is_ok(), valid);
            if valid {
                assert_eq!(capture.unwrap(), png);
            }
        }
    }

    #[test]
    fn png_offers_select_wayland_or_fall_back_to_x11() {
        for (wayland, offer, expected) in [
            (true, "image/png", "wl-paste"),
            (true, "text/plain", "xclip"),
            (true, "missing", "xclip"),
            (false, "image/png", "xclip"),
        ] {
            let bytes = capture_png(256, |file| {
                linux_clipboard(file, wayland, |name| {
                    if name == "wl-paste" && offer == "missing" {
                        return Command::new("/nonexistent/coder/fixture/wl-paste");
                    }
                    let mut cmd = Command::new("/bin/sh");
                    cmd.arg("-c")
                        .arg(
                            r#"case "$*" in
                    '--list-types') echo "$OFFER" ;;
                    '-selection clipboard -t TARGETS -o') echo 'text/plain image/png' ;;
                    '--type image/png'|'-selection clipboard -t image/png -o')
                        printf '\211PNG\r\n\032\n%s' "$0" ;;
                    *) exit 9 ;;
                esac"#,
                        )
                        .arg(name)
                        .env("OFFER", offer);
                    cmd
                })
            })
            .unwrap();
            assert_eq!(&bytes[8..], expected.as_bytes());
        }
    }

    #[test]
    fn wsl_preserves_drive_and_unc_spelling_and_checks_converter_output() {
        let tmp = tempfile::tempdir().unwrap();
        let translated = tmp.path().join("a b.png");
        fs::write(&translated, b"image").unwrap();
        for path in [
            r"C:\My Files\screen.png",
            r"Z:/Data/image.png",
            r"\\server\share\a.png",
            "//server/share/a.png",
        ] {
            assert!(windows(path));
            let mut cmd = Command::new("/bin/sh");
            cmd.args([
                "-c",
                r#"test "$1" = -a && test "$2" = -u && test "$3" = "$EXPECTED" && echo "$OUT""#,
                "wslpath",
            ])
            .env("EXPECTED", path)
            .env("OUT", &translated);
            assert_eq!(translate_with(cmd, path).as_deref(), translated.to_str());
        }
        for path in [
            "/tmp/a.png",
            "./image.png",
            r"relative\name.png",
            "D:relative.png",
            "//dir/file.png",
        ] {
            assert!(!windows(path));
        }
        let mut bad = Command::new("/bin/sh");
        bad.args(["-c", "echo relative.png", "wslpath"]);
        assert!(translate_with(bad, r"C:\a.png").is_none());
    }
}
