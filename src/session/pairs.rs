//! Restore missing provider results without replaying interrupted tool calls.

// Rust guideline compliant 2026-08-12

use super::{ANTHROPIC, RESPONSES, Session, note};
use crate::compaction::{Ids, ids};
use anyhow::Result;
use serde_json::{Value, json};
use std::collections::HashMap;

const INTERRUPTED: &str = "[harness] this tool call has no result. Interrupted before a result was recorded. Check side effects before retrying.";

/// Walk backwards so a result can only satisfy an earlier call. A later
/// invocation can reuse an ID, so consume each result exactly once.
fn missing(items: &[Value], provider: &str) -> Vec<(usize, Value)> {
    let mut available = HashMap::<&str, usize>::new();
    let mut additions = Vec::new();
    let mut end = items.len();
    for (i, item) in items.iter().enumerate().rev() {
        let Ids { calls, results } = ids(provider, item);
        if !matches!(
            item["type"].as_str(),
            Some("function_call" | "function_call_output")
        ) {
            end = i;
        }
        // A user prompt separates exchanges. A Messages tool result is
        // also a user message, and still belongs to the preceding call.
        if item["role"] == "user" && results.is_empty() {
            available.clear();
        }
        for id in results.into_iter().flatten() {
            *available.entry(id).or_default() += 1;
        }
        let mut blocks = Vec::new();
        for id in calls.into_iter().rev().flatten() {
            let count = available.entry(id).or_default();
            if *count > 0 {
                *count -= 1;
                continue;
            }
            match provider {
                RESPONSES => additions.push((
                    end, json!({"type":"function_call_output","call_id":id,"output":INTERRUPTED}),
                )),
                ANTHROPIC => blocks.push(
                    json!({"type":"tool_result","tool_use_id":id,"content":INTERRUPTED,"is_error":true}),
                ),
                _ => additions.push((
                    i + 1, json!({"role":"tool","tool_call_id":id,"content":INTERRUPTED}),
                )),
            }
        }
        if !blocks.is_empty() {
            blocks.reverse();
            additions.push((i + 1, json!({"role":"user","content":blocks})));
        }
    }
    additions
}

impl Session {
    pub(super) fn repair_pairs(&mut self) -> Result<bool> {
        let mut additions = missing(&self.items, &self.record.route.provider);
        if additions.is_empty() {
            return Ok(false);
        }
        let mut repaired = Vec::with_capacity(self.items.len() + additions.len());
        let mut count = 0;
        for (i, item) in self.items.drain(..).enumerate() {
            repaired.push(item);
            while let Some((_, result)) = additions.pop_if(|(at, _)| *at == i + 1) {
                count += result["content"].as_array().map_or(1, Vec::len);
                repaired.push(result);
            }
        }
        // Messages combines adjacent tool-result blocks on the wire.
        note(
            &mut repaired,
            &self.record.route,
            &format!(
                "[harness] {count} tool call(s) had no result. Each was marked interrupted. Check side effects before retrying."
            ),
        );
        self.items = repaired;
        self.context_estimate = None;
        self.anthropic_ends.clear();
        self.log(json!({"type":"tool_result_repair","added":count}))?;
        Ok(true)
    }
}
