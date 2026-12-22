//! Validate archived journal, provider responses and accounting separately.

// Rust guideline compliant 2026-08-12

use super::{EFFORT, MODEL, open};
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    collections::HashSet,
    io::{BufRead, BufReader},
    path::Path,
};

#[derive(Default, Clone)]
pub(super) struct Evidence {
    pub(super) outcome: Option<Value>,
    intact: bool,
    pub(super) requests: Vec<u64>,
    responses: Vec<u64>,
    successful: Vec<u64>,
    pub(super) charged: Vec<u64>,
    pub(super) tools: Vec<String>,
    results: Vec<String>,
    terminal: bool,
    measured: bool,
    pub(super) projections: usize,
    pub(super) completed: usize,
    metrics: Option<super::observe::Usage>,
}
impl Evidence {
    pub(super) fn metrics(&self) -> Option<&super::observe::Usage> {
        self.metrics.as_ref().filter(|_| self.accounted())
    }
    pub(super) fn recorded(&self) -> bool {
        self.intact
            && !self.requests.is_empty()
            && self
                .requests
                .iter()
                .copied()
                .eq(1..=self.requests.len() as u64)
            && self.responses == self.requests
            && self.tools == self.results
            && self.terminal
    }
    pub(super) fn accounted(&self) -> bool {
        self.recorded()
            && self.successful == self.charged
            && self.measured
            && !self.charged.is_empty()
    }
}
fn each(path: &Path, mut process: impl FnMut(Value) -> Result<()>) -> Result<()> {
    for line in BufReader::new(open(path)?).lines() {
        process(serde_json::from_str(&line?)?)?;
    }
    Ok(())
}
fn string<'a>(v: &'a Value, key: &str) -> Result<&'a str> {
    v[key].as_str().context("Missing string field")
}
fn number(v: &Value, key: &str) -> Result<u64> {
    v[key].as_u64().context("Missing numeric field")
}

pub(super) fn inspect(root: &Path, policy: &str, verified: bool) -> Result<Evidence> {
    let mut e = Evidence {
        intact: verified,
        measured: true,
        metrics: Some(super::observe::Usage::default()),
        ..Evidence::default()
    };
    let transcript: Value =
        serde_json::from_reader(open(&root.join("sessions/run/transcript.json"))?)?;
    e.intact &= transcript["items"].is_array();
    let trace = root.join("trace/run");
    let mut hashes = HashSet::new();
    let mut frames = HashSet::new();
    each(&trace.join("blobs.jsonl"), |blob| {
        let value = blob.get("v").context("Missing blob")?;
        let hash = super::hex(&Sha256::digest(serde_json::to_vec(value)?));
        ensure!(
            blob["h"] == hash && hashes.insert(hash.clone()),
            "Invalid blob"
        );
        if value["model"] == MODEL && value["reasoning"]["effort"] == EFFORT {
            frames.insert(hash);
        }
        Ok(())
    })?;
    each(&trace.join("requests.jsonl"), |entry| {
        match string(&entry, "kind")? {
            "request" => {
                e.requests.push(number(&entry, "n")?);
                e.intact &= frames.contains(string(&entry, "frame")?);
            }
            "response" => {
                let n = number(&entry, "n")?;
                e.responses.push(n);
                if entry["ok"].as_bool().context("Missing response status")? {
                    e.successful.push(n);
                    e.intact &= hashes.contains(string(&entry, "response")?);
                    for id in entry["output"].as_array().into_iter().flatten() {
                        e.intact &= id.as_str().is_some_and(|h| hashes.contains(h));
                    }
                }
            }
            "edit" => {
                for key in ["removed", "added", "after"] {
                    for id in entry[key].as_array().context("Missing edit items")? {
                        e.intact &= id.as_str().is_some_and(|h| hashes.contains(h));
                    }
                }
            }
            _ => {}
        }
        Ok(())
    })?;
    let mut calls = 0;
    each(&root.join("sessions/run/log/journal.jsonl"), |row| {
        match string(&row, "type")? {
            "model_call" => {
                calls += 1;
                e.terminal = false;
            }
            "tool_start" => e.tools.push(string(&row, "call_id")?.into()),
            "tool_end" => {
                e.results.push(string(&row, "call_id")?.into());
                if let Some(path) = row["output"].as_str() {
                    let name = Path::new(path).file_name().context("Invalid tool log")?;
                    open(&root.join("sessions/run/log/outputs").join(name))?;
                }
            }
            "result" => {
                e.terminal = row["status"].is_string();
                e.completed += usize::from(row["status"] == "done");
            }
            "context_projection" => {
                e.projections += 1;
                e.intact &= row["policy"] == policy;
            }
            "usage" => {
                if e.metrics.as_mut().and_then(|m| m.record(&row)).is_none() {
                    e.metrics = None;
                }
                e.charged.push(number(&row, "request")?);
                e.intact &= row["request_model"] == MODEL;
                e.measured &= row["usage_complete"] == true
                    && row["cache_measured"] == true
                    && row["cost_known"] == true
                    && row["cost_usd"]
                        .as_f64()
                        .is_some_and(|n| n.is_finite() && n >= 0.)
                    && row["output_tokens"].is_u64()
                    && matches!((row["input_tokens"].as_u64(),row["cached_tokens"].as_u64(),row["cache_write_tokens"].as_u64()),
                    (Some(n),Some(h),Some(w)) if h.checked_add(w).is_some_and(|sum|sum<=n));
            }
            _ => {}
        }
        Ok(())
    })?;
    e.intact &= calls > 0
        && calls <= e.requests.len()
        && if policy == "full" {
            e.projections == 0
        } else {
            e.projections > 0 || e.successful.is_empty()
        };
    Ok(e)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn receipt() -> Result<()> {
        let a = Evidence {
            intact: true,
            requests: vec![1, 2],
            responses: vec![1, 2],
            successful: vec![1, 2],
            charged: vec![1, 2],
            tools: vec!["1".into()],
            results: vec!["1".into()],
            terminal: true,
            measured: true,
            projections: 2,
            completed: 1,
            metrics: None,
            outcome: None,
        };
        let variants = [
            a.clone(),
            a.clone(),
            Evidence {
                measured: false,
                ..a.clone()
            },
            Evidence {
                responses: vec![1],
                ..a.clone()
            },
            Evidence {
                results: vec![],
                ..a.clone()
            },
            Evidence {
                terminal: false,
                ..a.clone()
            },
            Evidence {
                intact: false,
                ..a.clone()
            },
            Evidence {
                charged: vec![2],
                ..a.clone()
            },
            Evidence {
                requests: vec![1, 3],
                responses: vec![1, 3],
                ..a
            },
        ];
        let rows: Vec<_> = variants
            .iter()
            .enumerate()
            .map(|(i, e)| {
                [
                    e.intact,
                    e.recorded(),
                    e.accounted(),
                    e.recorded() && i != 1,
                ]
                .map(u8::from)
            })
            .collect();
        assert_ne!(rows[0], rows[1]);
        assert!(!variants[6].recorded());
        assert!(!variants[7].accounted());
        if let Some(dir) = std::env::var_os("CODER_TEST_RECEIPTS") {
            super::super::write(
                &Path::new(&dir).join("trajectoryEvidence.json"),
                serde_json::to_vec(&rows)?.as_slice(),
            )?;
        }
        Ok(())
    }
}
