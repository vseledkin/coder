//! Resolve model destinations without changing defaults or prompting for setup.

// Rust guideline compliant 2026-08-12

use crate::{
    Cli, Login,
    auth::{Store, field},
    config::{self, Route, SERVICES},
    sdk, terminal, transport,
};
use anyhow::{Result, ensure};
use serde_json::{Value, json};
use std::{fs, os::unix::fs::MetadataExt, path::Path, sync::Arc, time::SystemTime};

/// Invalidate the menu on atomic replacement as well as in-place edits.
#[derive(Clone, PartialEq)]
pub(crate) struct Revision([Option<(u64, SystemTime)>; 4]);

pub(crate) fn revision(home: &Path) -> Revision {
    Revision(
        [
            "config.json",
            "auth.json",
            "copilot-status.json",
            crate::antigravity::LINK,
        ]
        .map(|file| {
            let meta = fs::metadata(home.join(file)).ok()?;
            Some((meta.ino(), meta.modified().ok()?))
        }),
    )
}

/// A discovery source. Only alternate connections carry destination settings.
pub(crate) struct Target {
    pub route: Route,
    pub label: String,
    pub login_label: String,
    settings: Option<Value>,
    scope: String,
    revision: Revision,
}

impl Target {
    pub fn connection(&self) -> &Value {
        self.settings
            .as_ref()
            .map_or(&Value::Null, |s| &s["active_connection"])
    }

    pub fn current(&self) -> bool {
        self.settings.is_none()
    }

    /// Reject stale picks, including changes made during the confirmation dialog.
    pub fn validate(&self, store: &Store, current: &Route) -> Result<()> {
        ensure!(
            self.revision == revision(&store.0)
                && (!self.current() || current.permits_refresh(&self.route))
                && self.scope == transport::model_scope(store, &self.route),
            "Connection changed. Reopen /model and select the model again."
        );
        transport::check_credentials(store, &self.route)
    }
}

#[derive(Clone)]
pub(crate) enum Choice {
    Native { target: Arc<Target>, model: String },
    Antigravity { revision: Revision, model: String },
}

impl Choice {
    pub fn model(&self) -> &str {
        match self {
            Self::Native { model, .. } | Self::Antigravity { model, .. } => model,
        }
    }

    pub fn current(&self, agent: Option<&str>) -> bool {
        match self {
            Self::Native { target, .. } => agent.is_none() && target.current(),
            Self::Antigravity { .. } => agent.is_some(),
        }
    }

    pub fn same(&self, other: &Self) -> bool {
        self.model() == other.model()
            && match (self, other) {
                (Self::Native { target: a, .. }, Self::Native { target: b, .. }) => {
                    Arc::ptr_eq(a, b)
                }
                (Self::Antigravity { revision: a, .. }, Self::Antigravity { revision: b, .. }) => {
                    a == b
                }
                _ => false,
            }
    }
}

impl Target {
    pub fn switch(
        &self,
        model: &str,
        store: &Store,
        current: &Route,
        empty: bool,
    ) -> Result<super::SignIn> {
        let settings = self
            .settings
            .as_ref()
            .expect("alternate model needs a destination");
        let cli = Cli {
            model: Some(model.to_owned()),
            ..Cli::default()
        };
        let next = Route::new(&cli, settings)?;
        ensure!(
            self.route.permits_refresh(&next),
            "Model changed connection"
        );
        let _questions = terminal::dialog::Questions;
        let result = super::destination(
            store,
            current,
            next,
            settings.clone(),
            empty,
            String::new(),
            Some(&self.label),
        )?;
        if result.next.is_some() {
            self.validate(store, current)?;
        }
        Ok(result)
    }
}

// Compare effective authentication, not just the wire protocol. In particular
// an automatic Responses route can represent either a plan or a paid API key.
fn effective(store: &Store, route: &Route) -> Route {
    let mut r = route.clone();
    if r.mode == "auto" && r.provider != "copilot" {
        r.mode = if transport::uses_plan(store, route) {
            "chatgpt"
        } else {
            "api_key"
        }
        .into();
    }
    r
}

/// Build the session, configured profiles, then unambiguous built-in logins.
pub(crate) fn targets(
    store: &Store,
    current: &Route,
    id: Option<&str>,
    stamp: &Revision,
) -> Vec<Arc<Target>> {
    let home = config::settings(store).unwrap_or_default();
    let label = |cfg: &Value, id: Option<&str>| {
        id.and_then(|id| field(&home["connections"][id], "name"))
            .or_else(|| config::connection_label(cfg).ok())
            .unwrap_or("Connection")
            .to_owned()
    };
    let mut targets = Vec::new();
    let mut seen: Vec<(Route, Option<String>)> = Vec::new();
    let mut add = |mut route: Route, mut settings: Option<Value>, name: String| {
        let resolved = effective(store, &route);
        // Pin the displayed plan vs API key when adopting an automatic profile.
        // Otherwise a later login could change billing on the next resume.
        if let Some(cfg) = settings.as_mut()
            && route.own()
            && route.provider == config::RESPONSES
            && route.mode == "auto"
        {
            route.mode.clone_from(&resolved.mode);
            cfg["auth"] = json!(route.mode);
        }
        let profile = match &settings {
            None => id,
            Some(cfg) => field(cfg, "active_connection"),
        };
        if seen.iter().any(|(other, key)| {
            other.permits_refresh(&resolved)
                && (profile.is_none() || key.is_none() || profile == key.as_deref())
        }) {
            return;
        }
        if settings.is_some() && transport::check_credentials(store, &route).is_err() {
            return;
        }
        seen.push((resolved, profile.map(str::to_owned)));
        let (method, source) = transport::credential_description(store, &route);
        let name = terminal::clean(&name).replace(['\n', '\t'], " ");
        let detail = if method == "API key" && route.own() {
            method
        } else {
            &source
        };
        let label = match detail {
            "ChatGPT plan" | "ChatGPT (codex)" | "GitHub Copilot" => detail.to_owned(),
            _ => format!("{name} · {detail}"),
        };
        let login_label = if name == method {
            name
        } else if !route.own() && detail != method {
            format!("{method} · {name} · {detail}")
        } else {
            format!("{method} · {name}")
        };
        targets.push(Arc::new(Target {
            login_label: terminal::clean(&login_label).replace(['\n', '\t'], " "),
            label: terminal::clean(&label).replace(['\n', '\t'], " "),
            scope: transport::model_scope(store, &route),
            route,
            settings,
            revision: stamp.clone(),
        }));
    };
    let cfg = json!({"provider":current.provider,"api_base":current.base,"api_key_env":current.key,"gateway":current.gateway});
    add(current.clone(), None, label(&cfg, id));
    let mut preset = |cfg: Value, name: String| {
        if let Ok(route) = Route::new(&Cli::default(), &cfg) {
            add(route, Some(cfg), name);
        }
    };
    let active = field(&home, "active_connection");
    if home.is_object() {
        preset(home.clone(), label(&home, active));
    }
    // Without an active ID, `current` is a legacy alias for the home route,
    // not a second connection to probe if its stored endpoint is stale.
    for (key, profile) in home["connections"].as_object().into_iter().flatten() {
        if !key.is_empty() && key != active.unwrap_or("current") && profile["config"].is_object() {
            let mut cfg = profile["config"].clone();
            cfg["active_connection"] = json!(key);
            preset(cfg, field(profile, "name").unwrap_or(key).into());
        }
    }
    if let Ok(data) = store.load() {
        if data.signed_in() {
            preset(json!({"auth":"chatgpt"}), "ChatGPT".into());
        }
        if data.codex_link().is_some() {
            preset(
                json!({"auth":"codex", "api_base":crate::auth::codex::BASE}),
                "Codex".into(),
            );
        }
        if sdk::ready(store) {
            preset(json!({"provider":"copilot"}), "GitHub Copilot".into());
        }
        for (service, spec) in SERVICES.as_object().into_iter().flatten() {
            let Some(key) = field(spec, "api_key_env") else {
                continue;
            };
            // A shared key name cannot tell us which regional host was authorized.
            if data.key(key).is_none() || config::names().filter(|k| *k == key).count() != 1 {
                continue;
            }
            let args = Login {
                service: service.clone(),
                ..Login::default()
            };
            if let Ok(mut cfg) =
                config::resolve_preset(&args, |_, _| anyhow::bail!("Requires setup"))
            {
                cfg["auth"] = json!("api_key");
                preset(cfg, field(spec, "label").unwrap_or(service).into());
            }
        }
    }
    targets
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn saved_keys_without_profiles_keep_distinct_billing_and_skip_ambiguous_hosts() {
        let dir = tempfile::tempdir().unwrap();
        let store = Store(dir.path().into());
        let data = json!({"active":"test", "accounts":{"test":{"refresh_token":"synthetic", "plan_usage":true}},
            "api_keys":{"OPENAI_API_KEY":"synthetic-api", "ANTHROPIC_API_KEY":"synthetic-messages", "MOONSHOT_API_KEY":"synthetic-region"}});
        store
            .write("auth.json", data.to_string().as_bytes())
            .unwrap();
        let route = Route::new(&Cli::default(), &json!({})).unwrap();
        let choices = targets(&store, &route, None, &revision(&store.0));
        assert!(choices[0].current() && transport::uses_plan(&store, &choices[0].route));
        for key in ["OPENAI_API_KEY", "ANTHROPIC_API_KEY"] {
            assert_eq!(
                choices
                    .iter()
                    .filter(|c| transport::key_in_use(&store, &c.route) == Some(key))
                    .count(),
                1
            );
        }
        assert!(choices.iter().all(|c| !c.label.contains("synthetic")
            && c.route.key.as_deref() != Some("MOONSHOT_API_KEY")));
        assert!(!dir.path().join("config.json").exists());
    }
}
