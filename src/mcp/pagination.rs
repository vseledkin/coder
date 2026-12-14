//! Publish a tool list only after a complete final page.

// Rust guideline compliant 2026-08-12

use super::{Rpc, field};
use anyhow::{Result, bail};
use serde_json::{Value, json};
use std::collections::HashSet;

const MAX_PAGES: usize = 50;

impl Rpc<'_> {
    pub(super) fn tools(&mut self) -> Result<Vec<Value>> {
        let mut found = Vec::new();
        let mut cursors = HashSet::new();
        let mut params = Value::Null;
        for _ in 0..MAX_PAGES {
            let mut page = self.request("tools/list", params)?;
            let Some(Value::Array(items)) = page.get_mut("tools").map(Value::take) else {
                bail!("Invalid tools/list page: expected a tools array");
            };
            found.extend(items.into_iter().filter(|t| field(t, "name").is_some()));
            match &page["nextCursor"] {
                Value::Null => return Ok(found),
                Value::String(s) if s.is_empty() => return Ok(found),
                Value::String(s) if cursors.insert(s.clone()) => params = json!({"cursor":s}),
                Value::String(_) => bail!("Repeated tools/list cursor"),
                _ => bail!("Invalid tools/list cursor"),
            }
        }
        bail!("Incomplete tools list after {MAX_PAGES} pages")
    }
}
