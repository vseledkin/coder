//! Compare usage across Coder journals and local Codex and Claude Code sessions.

// Rust guideline compliant 2026-08-12

mod duplicates;

use crate::{
    auth::{Store, field},
    history,
    usage::{Input, Meter, evidence},
};
use anyhow::{Result, ensure};
use serde_json::Value;
use std::{
    collections::{BTreeMap, HashSet},
    fs,
    io::{BufRead, BufReader},
    os::unix::fs::OpenOptionsExt,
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
    estimated: bool,
    unknown: u64,
    partial: bool,
    missing_reads: bool,
}

#[derive(Default)]
struct Usage {
    input: u64,
    cached: u64,
    written: u64,
    output: u64,
    calls: u64,
    cost: Option<f64>,
    plan: bool,
    unpriced: bool,
    partial: bool,
    missing_reads: bool,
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
            plan: v["auth"] == "chatgpt",
            partial: !crate::usage::complete(v, calls == 0),
            missing_reads: crate::usage::missing_reads(v),
        }
    }

    // Claude reports uncached input. Codex includes reads and writes in its
    // cumulative input count. Neither format requires unused cache fields.
    fn imported(v: &Value, codex: bool) -> Self {
        let (read, write) = if codex {
            ("cached_input_tokens", "cache_write_input_tokens")
        } else {
            ("cache_read_input_tokens", "cache_creation_input_tokens")
        };
        let cached = n(v, read);
        let written = n(v, write);
        let plain = n(v, "input_tokens");
        let input = if codex {
            Some(plain)
        } else {
            plain
                .checked_add(cached)
                .and_then(|n| n.checked_add(written))
        };
        let partial = !evidence::complete(v, false)
            || [read, write]
                .iter()
                .any(|&key| v.get(key).is_some_and(|v| !v.is_u64()))
            || input
                .and_then(|n| Input::new(n, cached, written, 0))
                .is_none();
        Self {
            input: input.unwrap_or(plain),
            cached,
            written,
            output: n(v, "output_tokens"),
            calls: 1,
            cost: None,
            plan: false,
            unpriced: partial,
            missing_reads: false,
            partial,
        }
    }

    fn counters(&self) -> Option<[u64; 4]> {
        (!self.partial).then_some([self.input, self.cached, self.written, self.output])
    }

    fn delta(&self, previous: &Self) -> Option<Self> {
        if self.partial || previous.partial {
            return None;
        }
        let input = self.input.checked_sub(previous.input)?;
        let cached = self.cached.checked_sub(previous.cached)?;
        let written = self.written.checked_sub(previous.written)?;
        Input::new(input, cached, written, 0)?;
        Some(Self {
            input,
            cached,
            written,
            output: self.output.checked_sub(previous.output)?,
            calls: 1,
            ..Self::default()
        })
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
    fs::OpenOptions::new()
        .read(true)
        .custom_flags(nix::libc::O_NOFOLLOW | nix::libc::O_NONBLOCK)
        .open(path)
        .ok()
        .filter(|file| file.metadata().is_ok_and(|m| m.is_file()))
        .into_iter()
        .flat_map(events)
}

fn events(file: fs::File) -> impl Iterator<Item = Value> {
    BufReader::new(file)
        .split(b'\n')
        .map_while(Result::ok)
        .filter_map(|b| serde_json::from_slice(&b).ok())
}

impl Report<'_> {
    fn add(&mut self, tool: &str, model: &str, usage: Usage, seen: &mut HashSet<String>) {
        let name = if self.by_model {
            let model = history::single_line(model);
            let model = if model.trim().is_empty() {
                "unknown"
            } else {
                model.trim()
            };
            format!("{tool} · {model}")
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
        row.missing_reads |= usage.missing_reads;
        row.partial |=
            usage.partial || Input::new(usage.input, usage.cached, usage.written, 0).is_none();
        row.estimated |= usage.plan && usage.cost.is_some();
        if usage.unpriced {
            row.cost += usage.cost.unwrap_or_default();
            row.unknown += 1;
        } else if let Some(cost) = usage.cost.or_else(|| {
            let price = self
                .prices
                .entry(model.into())
                .or_insert_with(|| Meter::model_pricing(self.store, model));
            Input::new(usage.input, usage.cached, usage.written, 0)?.estimate(price, usage.output)
        }) {
            row.estimated |= usage.cost.is_none();
            row.cost += cost;
        } else {
            row.unknown += 1;
        }
    }

    fn coder(&mut self) -> Result<()> {
        let root = self.store.sessions()?;
        if !root.is_dir() {
            return Ok(());
        }
        // A receipt recovered after fork_origin can appear in both branches.
        // Deduplicate only after discarding copied journal prefixes.
        let mut billed = HashSet::new();
        for entry in fs::read_dir(root)? {
            let entry = entry?;
            if !entry.file_type()?.is_dir() {
                continue;
            }
            // Usage can survive a missing provider or an incomplete transcript.
            let dir = Store(entry.path());
            let Ok(record) = history::Record::archive(&dir) else {
                continue;
            };
            if entry.file_name() != record.id.as_str() {
                continue;
            }
            let requested = match record.route.model.as_str() {
                "?" => "",
                model => model,
            };
            let mut seen = HashSet::new();
            let mut calls = Vec::new();
            let mut journal_usage = false;
            let meta =
                history::session_json(&dir, ".state/meta.json", Value::Null).unwrap_or_default();
            let journal = history::files::reader(&dir, history::files::JOURNAL).ok();
            let receipts = ["summary_receipt", "billing_receipt"]
                .into_iter()
                .filter_map(|key| meta.get(key).filter(|v| v["type"] == "usage").cloned());
            for mut event in journal.into_iter().flat_map(events).chain(receipts) {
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
                if event["auth"].is_null() {
                    event["auth"] = meta["auth"].clone();
                }
                let model = field(&event, "request_model")
                    .or_else(|| field(&event, "model"))
                    .unwrap_or(requested);
                calls.push((
                    field(&event, "billing_id").map(str::to_owned),
                    model.to_owned(),
                    Usage::read(&event),
                ));
            }
            for (id, model, usage) in calls {
                if id.is_some_and(|id| !billed.insert(id)) {
                    continue;
                }
                self.add("Coder", &model, usage, &mut seen);
            }
            if !journal_usage
                && record.updated as f64 / 1000.0 >= self.since
                && (n(&meta, "turn") > 0 || n(&meta, "model_calls") > 0)
                && meta["model_calls"].is_u64()
            {
                self.add("Coder", requested, Usage::read(&meta), &mut seen);
            }
        }
        Ok(())
    }

    fn codex(&mut self, path: &Path) {
        let mut model = String::new();
        let mut last = Usage::default();
        let mut snapshots = Vec::new();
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
                let total = Usage::imported(&p["info"]["total_token_usage"], true);
                if !snapshots.is_empty() && duplicates::repeated(last.counters(), total.counters())
                {
                    continue;
                }
                snapshots.push((model.clone(), total.delta(&last)));
                last = total;
            }
        }
        let mut seen = HashSet::new();
        // Price each increment with the model in effect when it was observed.
        // A later context alone does not establish any usage for that model.
        if snapshots.iter().any(|(_, delta)| delta.is_none()) {
            // Missing or decreasing counters prevent attribution. Retain the
            // latest cumulative counts once without guessing a price.
            let first = &snapshots[0].0;
            let model = if snapshots.iter().all(|(name, _)| name == first) {
                first.as_str()
            } else {
                ""
            };
            last.calls = snapshots.len() as u64;
            last.partial = true;
            last.unpriced = true;
            self.add("Codex", model, last, &mut seen);
        } else {
            for (model, delta) in snapshots {
                if let Some(usage) = delta {
                    self.add("Codex", &model, usage, &mut seen);
                }
            }
        }
    }

    fn claude(&mut self, path: &Path) {
        let mut seen = HashSet::new();
        let mut identified = BTreeMap::<_, (String, Usage)>::new();
        for event in lines(path) {
            let msg = &event["message"];
            let u = &msg["usage"];
            if event["type"] != "assistant" || !u.is_object() {
                continue;
            }
            let key = |value: &Value, name| {
                field(value, name)
                    .filter(|id| !id.trim().is_empty())
                    .map(str::to_owned)
            };
            let id = (key(msg, "id"), key(&event, "requestId"));
            let usage = Usage::imported(u, false);
            let model = field(msg, "model");
            if id == (None, None) {
                self.add("Claude Code", model.unwrap_or_default(), usage, &mut seen);
                continue;
            }
            // A stream can repeat an ID with revised token counts. Keep only
            // the counters and model, never the text of an imported message.
            match identified.entry(id) {
                std::collections::btree_map::Entry::Vacant(slot) => {
                    slot.insert((model.unwrap_or_default().to_owned(), usage));
                }
                std::collections::btree_map::Entry::Occupied(mut slot) => {
                    let (name, saved) = slot.get_mut();
                    if duplicates::replace(!saved.partial, !usage.partial) {
                        *saved = usage;
                        if let Some(model) = model {
                            model.clone_into(name);
                        }
                    }
                }
            }
        }
        for (model, usage) in identified.into_values() {
            self.add("Claude Code", &model, usage, &mut seen);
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
            estimated,
            unknown,
            partial,
            missing_reads,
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
            let cache = crate::usage::ratio(input, cached, missing_reads)
                .map(|percent| format!(" · {percent} cached"))
                .unwrap_or_else(|| " · — cached".into());
            (format!("{input} input · {output} output"), cache)
        };
        let day = if days == 1.0 { "day" } else { "days" };
        let call = if calls == 1 { "call" } else { "calls" };
        let session = if sessions == 1 { "session" } else { "sessions" };
        let subtotal = if estimated {
            format!("≈${cost:.6} at API prices")
        } else {
            format!("${cost:.6} known cost")
        };
        ui_println!(
            "{name} · {days} {day} · {calls} {call} · {tokens} · {subtotal} · {unknown} unpriced · {sessions} {session}{cache}"
        );
    }
    Ok(())
}
