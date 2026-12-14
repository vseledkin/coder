//! Compare usage across Coder journals and local Codex and Claude Code sessions.

// Rust guideline compliant 2026-08-12

use crate::{
    auth::{Store, field},
    history,
    usage::{Meter, estimate, evidence},
};
use anyhow::{Result, ensure};
use serde_json::Value;
use std::{
    collections::{BTreeMap, HashSet},
    fs,
    io::{BufRead, BufReader},
    path::Path,
    time::UNIX_EPOCH,
};

#[derive(Default)]
struct Totals {
    sessions: u64,
    calls: u64,
    input: u64,
    cached: u64,
    output: u64,
    cost: f64,
    unknown: u64,
    partial: bool,
}

#[derive(Default)]
struct Usage {
    input: u64,
    cached: u64,
    written: u64,
    output: u64,
    calls: u64,
    cost: Option<f64>,
    unpriced: bool,
    partial: bool,
}

fn n(value: &Value, key: &str) -> u64 {
    value[key].as_u64().unwrap_or_default()
}

impl Usage {
    fn read(v: &Value) -> Self {
        let calls = v["model_calls"].as_u64().unwrap_or(1);
        // Coder sessions may span several models. Today's rates for the
        // last model cannot reconstruct a lost historical charge.
        let priced = evidence::priced(v, calls == 0);
        Self {
            input: n(v, "input_tokens"),
            cached: n(v, "cached_tokens"),
            written: n(v, "cache_write_tokens"),
            output: n(v, "output_tokens"),
            calls,
            cost: evidence::amount(&v["cost_usd"])
                .or_else(|| (priced && calls == 0).then_some(0.0)),
            unpriced: !priced,
            partial: !evidence::complete(v, calls == 0),
        }
    }
}

struct Report<'a> {
    store: &'a Store,
    by_model: bool,
    since: f64,
    prices: BTreeMap<String, Value>,
    rows: BTreeMap<String, Totals>,
}

fn lines(path: &Path) -> impl Iterator<Item = Value> {
    fs::File::open(path)
        .into_iter()
        .flat_map(|file| BufReader::new(file).split(b'\n').map_while(Result::ok))
        .filter_map(|b| serde_json::from_slice(&b).ok())
}

impl Report<'_> {
    fn add(&mut self, tool: &str, model: &str, usage: Usage, seen: &mut HashSet<String>) {
        let name = if self.by_model {
            format!("{tool} · {}", crate::terminal::clean(model))
        } else {
            tool.to_owned()
        };
        let first = seen.insert(name.clone());
        let row = self.rows.entry(name).or_default();
        row.sessions += u64::from(first);
        row.calls = row.calls.saturating_add(usage.calls);
        row.input = row.input.saturating_add(usage.input);
        row.cached = row.cached.saturating_add(usage.cached);
        row.output = row.output.saturating_add(usage.output);
        row.partial |= usage.partial;
        if usage.unpriced {
            row.cost += usage.cost.unwrap_or_default();
            row.unknown += 1;
        } else if let Some(cost) = usage.cost.or_else(|| {
            let price = self
                .prices
                .entry(model.into())
                .or_insert_with(|| Meter::model_pricing(self.store, model));
            estimate(
                price,
                usage.input,
                usage.cached,
                usage.written,
                0,
                usage.output,
            )
        }) {
            row.cost += cost;
        } else {
            row.unknown += 1;
        }
    }

    fn coder(&mut self) -> Result<()> {
        for record in history::entries(self.store, true)? {
            let dir = self.store.0.join("sessions").join(record.id);
            let mut seen = HashSet::new();
            let mut calls = Vec::new();
            let mut journal_usage = false;
            let meta = Store(dir.clone())
                .read::<Value>(".state/meta.json", Value::Null)
                .unwrap_or_default();
            for mut event in lines(&dir.join("log/journal.jsonl")) {
                // A fork copies the parent's journal for replay. Charge the shared prefix once.
                if event["type"] == "fork_origin" {
                    journal_usage = true;
                    calls.clear();
                    continue;
                }
                if event["type"] != "usage" && event["kind"] != "model_call" {
                    continue;
                }
                journal_usage = true;
                if event["ts"]
                    .as_f64()
                    .or_else(|| event["time"].as_f64())
                    .unwrap_or_default()
                    < self.since
                {
                    continue;
                }
                // Earlier Coder journals used short names and lacked a per-call
                // flag. A partial session cannot certify those token counts.
                for (key, short) in [("input_tokens", "input"), ("output_tokens", "output")] {
                    if event.get(key).is_none() {
                        event[key] = event[short].clone();
                    }
                }
                if event.get("usage_complete").is_none() && meta.get("usage_complete").is_some() {
                    event["usage_complete"] = meta["usage_complete"].clone();
                }
                let model = field(&event, "request_model")
                    .or_else(|| field(&event, "model"))
                    .unwrap_or(&record.route.model);
                calls.push((model.to_owned(), Usage::read(&event)));
            }
            for (model, usage) in calls {
                self.add("Coder", &model, usage, &mut seen);
            }
            if !journal_usage
                && record.updated as f64 / 1000.0 >= self.since
                && meta["model_calls"].is_number()
            {
                self.add("Coder", &record.route.model, Usage::read(&meta), &mut seen);
            }
        }
        Ok(())
    }

    fn codex(&mut self, path: &Path) {
        let mut model = String::new();
        let mut usage = Usage::default();
        for event in lines(path) {
            let p = &event["payload"];
            if event["type"] == "turn_context"
                && let Some(name) = field(p, "model")
            {
                model = name.into();
            } else if event["type"] == "event_msg"
                && p["type"] == "token_count"
                && p["info"]["total_token_usage"].is_object()
            {
                usage.calls += 1;
                // Each rollout reports cumulative counts. Only the last snapshot contributes.
                let total = &p["info"]["total_token_usage"];
                usage.input = n(total, "input_tokens");
                usage.cached = n(total, "cached_input_tokens");
                usage.written = n(total, "cache_write_input_tokens");
                usage.output = n(total, "output_tokens");
            }
        }
        if usage.calls > 0 {
            self.add("Codex", &model, usage, &mut HashSet::new());
        }
    }

    fn claude(&mut self, path: &Path) {
        let mut seen = HashSet::new();
        let mut ids = HashSet::new();
        for event in lines(path) {
            let msg = &event["message"];
            let u = &msg["usage"];
            if event["type"] != "assistant"
                || !u.is_object()
                || !ids.insert((msg["id"].clone(), event["requestId"].clone()))
            {
                continue;
            }
            let cached = n(u, "cache_read_input_tokens");
            let written = n(u, "cache_creation_input_tokens");
            let input = n(u, "input_tokens")
                .saturating_add(cached)
                .saturating_add(written);
            self.add(
                "Claude Code",
                field(msg, "model").unwrap_or_default(),
                Usage {
                    input,
                    cached,
                    written,
                    output: n(u, "output_tokens"),
                    calls: 1,
                    cost: None,
                    unpriced: false,
                    partial: false,
                },
                &mut seen,
            );
        }
    }

    fn logs(&mut self, root: &Path, codex: bool) {
        let mut dirs = vec![root.to_owned()];
        while let Some(dir) = dirs.pop() {
            let Ok(entries) = fs::read_dir(&dir) else {
                continue;
            };
            for entry in entries.flatten() {
                let Ok(kind) = entry.file_type() else {
                    continue;
                };
                let path = entry.path();
                if kind.is_dir() && (codex || dir == root) {
                    dirs.push(path);
                } else if kind.is_file()
                    && path.extension().is_some_and(|s| s == "jsonl")
                    && entry.metadata().and_then(|m| m.modified()).is_ok_and(|t| {
                        t.duration_since(UNIX_EPOCH)
                            .is_ok_and(|d| d.as_secs_f64() >= self.since)
                    })
                {
                    if codex && entry.file_name().to_string_lossy().starts_with("rollout-") {
                        self.codex(&path);
                    } else if !codex && dir != root {
                        self.claude(&path);
                    }
                }
            }
        }
    }
}

pub(crate) fn report(store: &Store, days: f64, by_model: bool) -> Result<()> {
    ensure!(
        days.is_finite() && days >= 0.0,
        "Set a nonnegative number of days"
    );
    let mut report = Report {
        store,
        by_model,
        since: crate::auth::now() - days * 86400.0,
        prices: BTreeMap::new(),
        rows: BTreeMap::new(),
    };
    report.coder()?;
    if let Some(home) = std::env::home_dir() {
        report.logs(&home.join(".codex/sessions"), true);
        report.logs(&home.join(".claude/projects"), false);
    }
    if report.rows.is_empty() {
        report.rows.insert("Coder".into(), Totals::default());
    }
    let mut rows: Vec<_> = report.rows.into_iter().collect();
    rows.sort_by_key(|(_, row)| std::cmp::Reverse(row.input));
    for (
        name,
        Totals {
            calls,
            input,
            output,
            cost,
            unknown,
            partial,
            cached,
            sessions,
        },
    ) in rows
    {
        let (tokens, cache) = if partial {
            (
                format!("partial token counts ({input} input · {output} output)"),
                String::new(),
            )
        } else {
            let percent = if input > 0 {
                format!("{:.0}%", 100.0 * cached as f64 / input as f64)
            } else {
                "-".into()
            };
            (
                format!("{input} input · {output} output"),
                format!(" · {percent} cached"),
            )
        };
        let day = if days == 1.0 { "day" } else { "days" };
        let call = if calls == 1 { "call" } else { "calls" };
        let session = if sessions == 1 { "session" } else { "sessions" };
        ui_println!(
            "{name} · {days} {day} · {calls} {call} · {tokens} · ${cost:.6} known cost · {unknown} unpriced · {sessions} {session}{cache}"
        );
    }
    Ok(())
}
