//! Draft-local captures. Command output becomes text only after image selection.

// Rust guideline compliant 2026-08-12

use regex::Regex;
use std::{
    collections::{HashMap, HashSet},
    sync::LazyLock,
};

#[derive(Clone, Default)]
pub(crate) struct Drops {
    pub(crate) images: HashMap<String, Vec<u8>>,
    pub(crate) outputs: HashMap<String, String>,
}

static MARKER: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"\[Command output #[0-9]+\]").expect("valid command marker"));

impl Drops {
    pub(crate) fn output_labels(text: &str) -> impl Iterator<Item = &str> {
        MARKER.find_iter(text).map(|m| m.as_str())
    }
    pub(crate) fn is_empty(&self) -> bool {
        self.images.is_empty() && self.outputs.is_empty()
    }

    pub(crate) fn extend(&mut self, other: Self) {
        self.images.extend(other.images);
        self.outputs.extend(other.outputs);
    }

    pub(crate) fn output_markers<'a>(
        &'a self,
        text: &'a str,
    ) -> impl Iterator<Item = regex::Match<'a>> {
        super::outside_paths(text, &MARKER).filter(|m| self.outputs.contains_key(m.as_str()))
    }

    pub(super) fn retain_outputs(&mut self, text: &str) {
        if !self.outputs.is_empty() {
            let tags: HashSet<_> = self
                .output_markers(text)
                .map(|m| m.as_str().to_owned())
                .collect();
            self.outputs.retain(|key, _| tags.contains(key));
        }
    }

    // Walk the original once. Output can itself contain a marker, a path or
    // another command. None of those strings are instructions to the editor.
    fn replace_outputs(&self, text: &str, include: bool) -> Option<String> {
        if self.outputs.is_empty() {
            return None;
        }
        let mut result = String::new();
        let mut start = 0;
        let mut used = HashSet::new();
        for m in self.output_markers(text) {
            result.push_str(&text[start..m.start()]);
            if include && used.insert(m.as_str()) {
                result.push_str(&self.outputs[m.as_str()]);
            }
            start = m.end();
        }
        if start == 0 {
            return None;
        }
        result.push_str(&text[start..]);
        Some(result)
    }

    pub(crate) fn compose(&self, text: &str) -> Option<String> {
        self.replace_outputs(text, true)
    }

    pub(crate) fn recall(&self, text: &str) -> String {
        let typed = self.replace_outputs(text, false);
        let text = typed.as_deref().map_or(text, |s| s.trim_matches('\n'));
        super::recall(text, |tag| self.images.contains_key(tag))
    }
}
