//! Resolve model-specific reasoning levels separately from preference ranking.

// Rust guideline compliant 2026-08-12

use super::{SERVICES, metadata, service_host, trust};
use crate::{auth::Store, config::Route};
use reqwest::Url;
use serde_json::Value;
use std::{collections::HashSet, sync::LazyLock};

// Only used to compare distances during model changes and normalize catalog presets.
// Provider discovery can introduce a level without assigning it a numeric rank.
pub(super) const LEVELS: [&str; 9] = [
    "none",
    "minimal",
    "low",
    "medium",
    "high",
    "xhigh",
    "max",
    "ultra",
    "persistent",
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Source {
    Provider,
    Synced,
    Bundled,
    Unverified,
}

#[derive(Debug)]
pub(crate) struct Options {
    pub levels: Vec<String>,
    pub source: Source,
    pub stale: bool,
}

impl Options {
    pub(crate) fn label(&self) -> &'static str {
        match self.source {
            Source::Provider if self.stale => "provider discovery, stale",
            Source::Provider => "provider discovery",
            Source::Synced => "synced catalog",
            Source::Bundled => "bundled catalog",
            Source::Unverified => "unverified defaults",
        }
    }
}

// Preserve manual overrides for unknown models without claiming provider support.
impl Default for Options {
    fn default() -> Self {
        Self {
            levels: ["low", "medium", "high", "xhigh", "max"]
                .map(String::from)
                .into(),
            source: Source::Unverified,
            stale: false,
        }
    }
}

/// Accept one bounded command argument, never markup or terminal control sequences.
fn valid(value: &str) -> bool {
    value.len() <= 64
        && value
            .as_bytes()
            .first()
            .is_some_and(u8::is_ascii_alphanumeric)
        && value
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.'))
}

pub(super) fn advertised(values: &[Value]) -> Vec<String> {
    let mut seen = HashSet::new();
    values
        .iter()
        .filter_map(|v| v.as_str().or_else(|| crate::auth::field(v, "effort")))
        .filter(|s| valid(s) && seen.insert(*s))
        .map(String::from)
        .collect()
}

pub(crate) fn options(store: &Store, route: &Route) -> Options {
    static BUNDLED: LazyLock<Value> = LazyLock::new(|| {
        serde_json::from_str(include_str!("../efforts.json")).expect("valid bundled efforts")
    });
    let cache = store.read("models.json", Value::Null).unwrap_or_default();
    let observed = metadata::observed(store, route, &cache);
    // A public model catalog cannot establish what this account can use. Keep
    // even a stale account-specific listing until refresh, but mark its age.
    let reported = observed["supported_reasoning_levels"]
        .as_array()
        .map(Vec::as_slice)
        .or_else(|| (observed["reasoning"] == false).then_some([].as_slice()));
    if let Some(evidence) = trust::pick(
        crate::auth::now() as u64,
        reported.zip(observed["observed_at"].as_u64()),
        None,
        None,
        None,
    ) {
        return Options {
            levels: advertised(evidence.value),
            source: Source::Provider,
            stale: evidence.stale,
        };
    }
    let url = Url::parse(&route.base).ok();
    let host = url.as_ref().and_then(service_host).unwrap_or_default();
    let plain = route.model.split('@').next().unwrap_or_default();
    let bare = plain.rsplit('/').next().unwrap_or_default();
    for (source, table) in [
        (Source::Synced, &cache["efforts"]),
        (Source::Bundled, &*BUNDLED),
    ] {
        for service in SERVICES
            .iter()
            .filter_map(|(suffix, name)| {
                (host == *suffix || host.ends_with(&format!(".{suffix}"))).then_some(*name)
            })
            .chain([host])
        {
            for model in [
                route.model.as_str(),
                plain,
                bare,
                &format!("{plain}@default"),
            ] {
                if let Some(s) = table[service][model].as_str()
                    && s.split_whitespace().all(|m| LEVELS.contains(&m))
                {
                    let levels = LEVELS
                        .into_iter()
                        .filter(|l| s.split_whitespace().any(|v| v == *l))
                        .map(String::from)
                        .collect();
                    return Options {
                        levels,
                        source,
                        stale: false,
                    };
                }
            }
        }
    }
    Options::default()
}

pub(crate) fn efforts(store: &Store, route: &Route) -> Vec<String> {
    options(store, route).levels
}

pub(crate) fn effort_label<'a>(level: &'a str, offered: &[String]) -> &'a str {
    match level {
        "none" => "off",
        "high" if offered == ["none", "high"] || offered == ["high", "none"] => "on",
        _ => level,
    }
}

pub(crate) fn fit(store: &Store, route: &mut Route) {
    let options = efforts(store, route);
    if options.contains(&route.effort) {
        return;
    }
    let rank = |v: &str| LEVELS.iter().position(|s| *s == v);
    let want = rank(&route.effort).unwrap_or_else(|| rank("high").expect("high is ranked"));
    if let Some(level) = options.into_iter().min_by_key(|v| {
        let r = rank(v);
        (
            v == "none",
            r.map_or(usize::MAX, |n| n.abs_diff(want)),
            std::cmp::Reverse(r),
        )
    }) {
        route.effort = level;
    }
}
