//! Resolve explicit image references and clipboard captures before ordinary path mentions.

// Rust guideline compliant 2026-08-12

use crate::images::{self, Drops};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{borrow::Cow, collections::HashSet, path::Path};

#[derive(Default)]
pub(super) struct Images<'a> {
    pub(super) bytes: Cow<'a, [Vec<u8>]>,
    clipboard: Vec<&'a str>,
    pub(super) recall: Option<String>,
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
    for (span, path) in images::references(text) {
        let raw = path.to_str().context("Expected a UTF-8 image path")?;
        if let Some(bytes) = drops.images.get(raw) {
            if seen.insert(path.canonicalize().unwrap_or(path)) {
                selected.push((span.start, bytes.clone()));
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
            selected.push((span.start, bytes));
        }
    }

    let mut clipboard = Vec::new();
    for marker in images::markers(text) {
        let tag = marker.as_str();
        if let Some(bytes) = drops.images.get(tag)
            && !clipboard.contains(&tag)
        {
            clipboard.push(tag);
            selected.push((marker.start(), bytes.clone()));
        }
    }
    selected.sort_unstable_by_key(|(start, _)| *start);
    let mut bytes: Vec<_> = selected.into_iter().map(|(_, bytes)| bytes).collect();
    for path in images::mentioned(text) {
        if !seen.insert(path.canonicalize().unwrap_or_else(|_| path.clone())) {
            continue;
        }
        match images::read(&path, limit) {
            Ok(data) if images::format(&data).is_some() => bytes.push(data),
            _ => ui_eprintln!("Could not attach {} (invalid or too large)", path.display()),
        }
    }
    Ok(Images {
        bytes: Cow::Owned(bytes),
        clipboard,
        recall: None,
    })
}
