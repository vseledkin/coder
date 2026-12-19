//! Match turn boundaries to the current transcript, including imported sessions.

// Rust guideline compliant 2026-08-12

use super::{Session, Snapshot, TRANSCRIPT};
use crate::history;
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

/// A journal turn can predate the first saved file checkpoint.
pub(crate) struct Point {
    pub text: String,
    pub draft: String,
    pub record: Option<usize>,
    pub time: Option<f64>,
    position: Option<usize>,
}

impl Session {
    pub(crate) fn rewind_points(&self) -> Result<Vec<Point>> {
        let records: Vec<Value> = history::session_json(&self.dir, "messages.json", vec![])?;
        let users: Vec<_> = history::timeline(&self.dir)?
            .into_iter()
            .filter(|e| {
                history::kind(e) == Some("user") && e["context_only"] != true && e["queued"] != true
            })
            .collect();
        let offset = users.len().saturating_sub(records.len());
        let mut points = Vec::new();
        for i in 0..(records.len() + offset) {
            let record = i.checked_sub(offset);
            let data = record.and_then(|n| records.get(n));
            let stored = data.and_then(|v| v["text"].as_str()).unwrap_or_default();
            // Freehand truncates messages.json at 4,000 characters. Use the
            // complete visible message when the recorded prefix agrees.
            let shown = users.get(i).map(history::user_text).unwrap_or_default();
            let text = if shown.starts_with(stored) {
                shown
            } else {
                stored
            };
            points.push(Point {
                text: text.to_owned(),
                draft: data
                    .or_else(|| users.get(i))
                    .map_or_else(|| text.to_owned(), |v| history::recall(v, text)),
                record,
                time: data.and_then(|v| v["time"].as_f64()),
                position: data
                    .and_then(|v| v["items"].as_u64())
                    .and_then(|n| usize::try_from(n).ok()),
            });
        }
        Ok(points)
    }

    pub(crate) fn rewind_target(&self, points: &[Point], index: usize) -> Result<usize> {
        let point = points.get(index).context("No such message")?;
        ensure!(!point.text.trim().is_empty(), "No recorded text");
        let same_text = |text: &str| {
            let text = text.trim_end();
            let prompt = point.text.trim_end();
            text == prompt
                || text.strip_suffix(prompt).is_some_and(|head| {
                    head.ends_with('\n')
                        && (head.starts_with("<context>") || head.starts_with("[harness]"))
                })
        };
        let matches = |item: &Value| {
            if item["role"] != "user" {
                return false;
            }
            let content = &item["content"];
            content.as_str().is_some_and(same_text)
                || content.as_array().is_some_and(|parts| {
                    parts.iter().any(|part| {
                        matches!(part["type"].as_str(), Some("text" | "input_text") | None)
                            && part["text"].as_str().is_some_and(same_text)
                    })
                })
        };
        if let Some(at) = point.position
            && let Some(rest) = self.items.get(at..)
        {
            // A provider transition or a harness note can precede the user item.
            for item in rest.iter().take(3) {
                if matches(item) {
                    return Ok(at);
                }
                if !matches!(item["role"].as_str(), Some("developer" | "system")) {
                    break;
                }
            }
        }
        // Context editing may have moved an item. Never cut at a stale
        // numeric position or guess between indistinguishable messages.
        let candidates: Vec<_> = self
            .items
            .iter()
            .enumerate()
            .filter_map(|(i, item)| matches(item).then_some(i))
            .collect();
        let same = |p: &&Point| p.text.trim() == point.text.trim();
        ensure!(
            !candidates.is_empty(),
            "That message is no longer in the transcript"
        );
        ensure!(
            points.iter().filter(same).count() == candidates.len(),
            "The message is ambiguous after a transcript edit"
        );
        Ok(candidates[points[..index].iter().filter(same).count()])
    }

    pub(crate) fn check_rewind(&self) -> Result<()> {
        ensure!(
            Sha256::digest(history::files::read(&self.dir, TRANSCRIPT)?)[..] == self.hash,
            "Transcript changed since the last turn. Reopen the session before rewinding."
        );
        Ok(())
    }

    pub(crate) fn rewind(
        &mut self,
        index: usize,
        point: &Point,
        at: usize,
        files_kept: bool,
    ) -> Result<()> {
        let mut records: Vec<Value> = history::session_json(&self.dir, "messages.json", vec![])?;
        self.dir.write(
            &format!("log/outputs/rewind-{}.json", uuid::Uuid::new_v4()),
            &serde_json::to_vec(&Snapshot { items: &self.items })?,
        )?;
        records.truncate(point.record.unwrap_or(0));
        self.items.truncate(at);
        self.anthropic_ends.clear();
        self.rollback = None;
        self.meter.invalidate_comparison();
        self.extra["compaction_usage"] = Value::Null;
        self.context_estimate = None;
        if let Some(extra) = self.extra.as_object_mut() {
            extra.remove("rewind_notice");
            extra.remove("restored_paths");
        }
        if files_kept {
            self.extra["rewind_notice"] = json!("chat");
        }
        self.save("idle")?;
        self.dir
            .write("messages.json", &serde_json::to_vec_pretty(&records)?)?;
        self.log(json!({"type":"rewind","users":index}))?;
        Ok(())
    }
}
