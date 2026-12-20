//! Render the resolved session snapshot. No provider calls or raw service objects.

// Rust guideline compliant 2026-08-12

use super::{Meter, pricing};
use crate::{compaction::Policy, config::Route, history::grouped};
use serde_json::Value;

fn time(at: Option<u64>) -> String {
    let Some(at) = at
        .and_then(|t| i64::try_from(t).ok())
        .and_then(|t| chrono::DateTime::from_timestamp(t, 0))
    else {
        return "unknown date".into();
    };
    let age = (chrono::Utc::now() - at).num_days();
    let date = at.format("%Y-%m-%d %H:%M:%S UTC");
    if age < 0 {
        format!("{date} · check clock")
    } else {
        format!("{date} · {age}d ago")
    }
}

fn amounts(tier: &Value, rates: [f64; 5]) -> String {
    let [read, write] = pricing::published(tier);
    rates
        .into_iter()
        .zip([true, read, write, write, true])
        .map(|(v, known)| {
            if !known {
                return "unknown".to_owned();
            }
            let price = format!("{:.8}", v * 1e6);
            format!("${}", price.trim_end_matches('0').trim_end_matches('.'))
        })
        .collect::<Vec<_>>()
        .join(" / ")
}

impl Meter {
    pub(crate) fn model_info(&self, route: &Route, config: &Value) -> String {
        let profile = &self.profile;
        let fields = &profile.fields;
        let mut out = vec![];
        let count = |n: Option<u64>| n.map(grouped).unwrap_or_else(|| "unknown".into());
        out.push(format!(
            "Window  {} · {} · default {} · maximum {}",
            count(self.window),
            profile.source,
            count(fields["context_window"].as_u64()),
            count(profile.maximum)
        ));
        if let Some(source) = profile.limit_source {
            out.push(format!(
                "Limit source  {} · {}{}",
                source.source.label(),
                time(source.at),
                if source.stale { " · stale" } else { "" }
            ));
        }
        if let Some(percent) = fields["effective_context_window_percent"].as_u64() {
            out.push(format!(
                "Usable input  {} · {percent}% provider allowance",
                count(profile.input_limit)
            ));
        }
        out.push(format!(
            "Token limits  input {} · output {}",
            count(fields["max_input_tokens"].as_u64()),
            count(fields["max_output_tokens"].as_u64())
        ));
        if let Some(n) = config["max_output_tokens"].as_u64().filter(|&n| n > 0) {
            out.push(format!("Configured output  {}", grouped(n)));
        }
        if let Ok(policy) =
            Policy::resolve(&config["compaction"], &route.provider, &route.model, self)
        {
            out.push(format!("Compaction  {}", policy.description()));
        }
        if let Some(rates) = pricing::rates(&self.pricing) {
            let qualifier = if profile.plan {
                " · API equivalent only, plan charges unknown"
            } else if profile.reference {
                " · estimate, gateway charges unknown"
            } else {
                ""
            };
            out.push(format!("Pricing  {}{qualifier}", profile.price_source));
            out.push("USD per 1M  input / cached / write / 12h write / output".into());
            out.push(format!("Base  {}", amounts(&self.pricing, rates)));
            if let (Some(n), Some(long)) = (
                pricing::threshold(&self.pricing),
                pricing::rates(&self.pricing["long"]),
            ) {
                out.push(format!(
                    "Above {} input  {}",
                    grouped(n),
                    amounts(&self.pricing["long"], long)
                ));
            }
            let label = if profile.price_source == "OpenAI API Standard" {
                "Price checked"
            } else {
                "Price snapshot"
            };
            out.push(format!("{label}  {}", time(profile.price_time)));
        } else {
            out.push("Pricing  unknown".into());
        }
        if profile.price_stale {
            out.push("Rates are stale · treat costs as estimates".into());
        }
        if let Some(at) = fields["indexed_at"].as_u64() {
            out.push(format!(
                "Catalog  {} · upstream update {}",
                time(Some(at)),
                fields["last_updated"].as_str().unwrap_or("unknown")
            ));
        }
        if profile.reviewed {
            out.push(format!(
                "API reference  https://developers.openai.com/api/docs/models/{}",
                route.model
            ));
        }
        if route.mode == "codex" {
            out.push("Codex limits  https://learn.chatgpt.com/docs/models".into());
        }
        if let Some(at) = fields["observed_at"].as_u64() {
            out.push(format!("Discovery  {}", time(Some(at))));
        } else {
            out.push("Discovery  no matching snapshot · refresh with coder models".into());
        }
        for (key, label) in [
            ("display_name", "Name"),
            ("description", "Description"),
            ("input_modalities", "Input"),
            ("output_modalities", "Output"),
            ("supported_reasoning_levels", "Provider efforts"),
            ("default_reasoning_level", "Default effort"),
            ("default_verbosity", "Default verbosity"),
            ("additional_speed_tiers", "Speed tiers"),
            ("auto_compact_token_limit", "Provider compaction hint"),
            ("reasoning", "Reasoning"),
            ("supports_search_tool", "Search"),
            ("supports_image_detail_original", "Original image detail"),
            ("supports_reasoning_effort_updates", "Effort updates"),
            ("support_verbosity", "Verbosity control"),
            ("supported_in_api", "API support"),
            ("visibility", "Visibility"),
        ] {
            let value = match &fields[key] {
                Value::Null => continue,
                Value::Array(v) => v
                    .iter()
                    .filter_map(Value::as_str)
                    .collect::<Vec<_>>()
                    .join(" · "),
                Value::String(s) => s.clone(),
                v => v.to_string(),
            };
            out.push(format!("{label}  {}", crate::history::single_line(&value)));
        }
        out.join("\n")
    }
}
