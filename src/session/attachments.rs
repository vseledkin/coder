//! Resolve explicit image references and clipboard captures before ordinary path mentions.

// Rust guideline compliant 2026-08-12

use crate::images::{self, Drops};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{borrow::Cow, collections::HashSet, path::Path};

#[derive(Default)]
pub(super) struct Images<'a> {
    pub(super) bytes: Cow<'a, [Vec<u8>]>,
    pub(super) labels: Vec<String>,
    clipboard: Vec<&'a str>,
    pub(super) recall: Option<String>,
}

fn size_text(n: usize) -> String {
    match n {
        0..1024 => format!("{n} bytes"),
        1024..1_048_576 => format!("{} KB", n / 1024),
        _ => format!("{:.1} MB", n as f64 / 1_048_576.0),
    }
}

fn short_path(path: &Path) -> String {
    if let Some(home) = std::env::home_dir()
        && let Ok(rest) = path.strip_prefix(home)
    {
        return format!("~/{}", rest.display());
    }
    path.display().to_string()
}

impl<'a> From<&'a [Vec<u8>]> for Images<'a> {
    fn from(bytes: &'a [Vec<u8>]) -> Self {
        Self {
            bytes: Cow::Borrowed(bytes),
            ..Default::default()
        }
    }
}

impl Images<'_> {
    pub(super) fn annotate(&self, event: &mut Value) {
        if let Some(text) = &self.recall {
            event["recall_text"] = json!(text);
        }
        if !self.clipboard.is_empty() {
            event["clipboard_images"] = json!(self.clipboard);
        }
    }
}

pub(super) fn collect<'a>(text: &'a str, drops: Option<&Drops>, limit: u64) -> Result<Images<'a>> {
    let Some(drops) = drops else {
        return Ok(Images::default());
    };
    let mut seen = HashSet::new();
    let mut selected = Vec::new();
    for (number, span, path) in images::numbered_references(text) {
        let raw = path.to_str().context("Expected a UTF-8 image path")?;
        if let Some(bytes) = drops.images.get(raw) {
            if seen.insert(path.canonicalize().unwrap_or_else(|_| path.clone())) {
                let name = path.file_name().unwrap_or_default().to_string_lossy();
                selected.push((
                    span.start,
                    bytes.clone(),
                    format!("[Image #{number}] {name}"),
                ));
            }
            continue;
        }
        let escaped = !text[span.clone()][1..].starts_with(['"', '\'']);
        let resolved = images::resolve(raw, escaped);
        let path = resolved.as_deref().map(Path::new).unwrap_or(&path);
        if seen.insert(path.canonicalize().unwrap_or_else(|_| path.to_owned())) {
            let bytes = images::read(path, limit)
                .with_context(|| format!("Cannot attach {}", path.display()))?;
            ensure!(
                images::format(&bytes).is_some(),
                "Expected a PNG, JPEG, GIF or WebP image"
            );
            selected.push((span.start, bytes, short_path(path)));
        }
    }

    let mut clipboard = Vec::new();
    for marker in images::markers(text) {
        let tag = marker.as_str();
        if let Some(bytes) = drops.images.get(tag)
            && !clipboard.contains(&tag)
        {
            clipboard.push(tag);
            selected.push((marker.start(), bytes.clone(), format!("{tag} clipboard")));
        }
    }
    selected.sort_unstable_by_key(|(start, ..)| *start);
    for path in images::mentioned(text) {
        if !seen.insert(path.canonicalize().unwrap_or_else(|_| path.clone())) {
            continue;
        }
        match images::read(&path, limit) {
            Ok(data) if images::format(&data).is_some() => {
                selected.push((text.len(), data, short_path(&path)))
            }
            _ => ui_eprintln!("Could not attach {} (invalid or too large)", path.display()),
        }
    }
    // Keep each label with the exact bytes chosen for that request. A
    // screenshot may have been replaced or deleted since the drop.
    let (bytes, labels) = selected
        .into_iter()
        .map(|(_, data, name)| {
            let label = format!("{name} · {}", size_text(data.len()));
            (data, label)
        })
        .unzip();
    Ok(Images {
        bytes: Cow::Owned(bytes),
        labels,
        clipboard,
        recall: None,
    })
}
