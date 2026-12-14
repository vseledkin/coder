//! Collect provider model pages before publishing or caching any results.

// Rust guideline compliant 2026-08-12

use crate::{auth::field, transport::Transport};
use anyhow::{Context, Result, bail, ensure};
use percent_encoding::{NON_ALPHANUMERIC, utf8_percent_encode};
use serde_json::Value;
use std::{
    collections::HashSet,
    time::{Duration, Instant},
};

pub(crate) fn take_models(page: &mut Value) -> Result<Vec<Value>> {
    let key = if page["models"]
        .as_array()
        .is_some_and(|items| !items.is_empty() || page.get("data").is_none())
    {
        "models"
    } else {
        "data"
    };
    page.get_mut(key)
        .and_then(Value::as_array_mut)
        .map(std::mem::take)
        .context("Missing model list")
}

pub(crate) fn anthropic_models(http: &Transport<'_>) -> Result<Vec<Value>> {
    // Match the SDK's 1,000-row page. Bound both memory and requests even
    // if a gateway keeps advertising a new cursor without useful results.
    const PAGE_SIZE: usize = 1000;
    const MAX_PAGES: usize = 16;
    let deadline = Instant::now() + Duration::from_secs(5);
    let first = format!("/v1/models?limit={PAGE_SIZE}");
    let mut path = first.clone();
    let mut seen = HashSet::new();
    let mut items = Vec::new();
    for _ in 0..MAX_PAGES {
        let mut page = http.model_page(&path, deadline)?;
        let mut rows = take_models(&mut page)?;
        ensure!(rows.len() <= PAGE_SIZE, "Oversized model list page");
        for row in rows.iter_mut().filter(|v| v.is_object()) {
            if row.get("visibility").is_none() {
                row["visibility"] = Value::String("list".into());
            }
        }
        items.extend(rows);
        match page.get("has_more") {
            None | Some(Value::Null | Value::Bool(false)) => return Ok(items),
            Some(Value::Bool(true)) => (),
            _ => bail!("Invalid model list pagination"),
        }
        let cursor = field(&page, "last_id").context("Missing model list cursor")?;
        ensure!(seen.insert(cursor.to_owned()), "Repeated model list cursor");
        // Ignore arbitrary next URLs. Only an encoded cursor can change
        // the request, so the connection and its credentials stay scoped.
        path = format!(
            "{first}&after_id={}",
            utf8_percent_encode(cursor, NON_ALPHANUMERIC)
        );
    }
    bail!("Too many model list pages")
}
