//! Bind live workers to one explicit authentication route before dispatch.
//!
//! Only Coder reads the shared Codex grant. A fresh home gets the existing
//! account link, not a token or a copy of the user's other settings. The
//! worker PATH stays restricted: no interactive login or external refresh.

// Rust guideline compliant 2026-08-12

use super::{
    Command, Context, EFFORT, MODEL, Path, PathBuf, Result, Stdio, ensure, fingerprint, open, save,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::{env, ffi::OsString};

#[derive(Clone, Copy, Default, PartialEq, Eq, Hash, Serialize, Deserialize, clap::ValueEnum)]
#[serde(rename_all = "snake_case")]
pub(super) enum Route {
    #[default]
    ApiKey,
    Codex,
}

fn ready(route: Route, guarded: bool, key: bool, shared: bool, model: bool) -> bool {
    guarded
        && match route {
            Route::ApiKey => key,
            Route::Codex => shared && model,
        }
}

#[derive(Deserialize, Serialize)]
struct Link {
    codex_account_fingerprint: String,
    #[serde(default, skip_serializing)]
    codex_private: bool,
}

impl Link {
    fn read(home: &Path) -> Result<Self> {
        let link: Self = serde_json::from_reader(open(&home.join("auth.json"))?)?;
        ensure!(
            !link.codex_private && fingerprint(&link.codex_account_fingerprint),
            "Shared Codex link required"
        );
        Ok(link)
    }
}

pub(super) struct Login {
    key: Option<OsString>,
    shared: Option<(PathBuf, Link)>,
}

impl Login {
    pub(super) fn prepare(
        route: Route,
        threshold: Option<f64>,
        home: &Path,
        coder: &Path,
    ) -> Result<Self> {
        let guarded = threshold.is_some_and(|n| n.is_finite() && n > 0.);
        ensure!(guarded, "A positive pre-request guard is required");
        let mut login = Self {
            key: None,
            shared: None,
        };
        let mut model = false;
        match route {
            Route::ApiKey => login.key = env::var_os("OPENAI_API_KEY").filter(|s| !s.is_empty()),
            Route::Codex => {
                let path = env::var_os("CODEX_HOME")
                    .filter(|s| !s.is_empty())
                    .map(PathBuf::from)
                    .or_else(|| env::home_dir().map(|p| p.join(".codex")))
                    .context("Missing Codex home")?;
                ensure!(path.is_absolute(), "Need an absolute Codex home");
                let path = path.canonicalize()?;
                ensure!(
                    path != home && path != home.join("codex"),
                    "Codex home must be separate"
                );
                login.shared = Some((path, Link::read(home)?));
                let probe = tempfile::tempdir()?;
                let mut cmd = Command::new(coder);
                cmd.env_clear()
                    .current_dir(probe.path())
                    .env("HOME", probe.path())
                    .env("CODER_HOME", probe.path())
                    .env("PATH", probe.path());
                login.configure(&mut cmd, probe.path())?;
                let output = cmd
                    .args(["models", "--metadata"])
                    .stdin(Stdio::null())
                    .stderr(Stdio::null())
                    .output()?;
                if output.status.success() {
                    model = available(&serde_json::from_slice(&output.stdout)?);
                }
            }
        }
        ensure!(
            ready(
                route,
                guarded,
                login.key.is_some(),
                login.shared.is_some(),
                model
            ),
            "Live authentication preflight failed"
        );
        Ok(login)
    }

    pub(super) fn configure(&self, cmd: &mut Command, home: &Path) -> Result<()> {
        if let Some((path, link)) = &self.shared {
            save(&home.join("auth.json"), link)?;
            cmd.env("CODEX_HOME", path).args(["--auth", "codex"]);
        } else {
            cmd.env("OPENAI_API_KEY", self.key.as_ref().context("Missing key")?)
                .args(["--auth", "api_key"]);
        }
        Ok(())
    }
}

fn available(models: &Value) -> bool {
    models.as_array().is_some_and(|rows| {
        rows.iter().any(|m| {
            m["id"] == MODEL
                && m["supported_reasoning_levels"]
                    .as_array()
                    .is_some_and(|l| l.iter().any(|v| v == EFFORT))
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn shared_link_only() -> Result<()> {
        let source = tempfile::tempdir()?;
        let home = tempfile::tempdir()?;
        let id = "a".repeat(64);
        let file = source.path().join("auth.json");
        save(
            &file,
            &json!({"codex_account_fingerprint":id,"accounts":{"ignored":"never copy"},"api_keys":{"other":"ignored"}}),
        )?;
        let login = Login {
            key: None,
            shared: Some((source.path().to_owned(), Link::read(source.path())?)),
        };
        let mut cmd = Command::new("coder");
        login.configure(cmd.env_clear(), home.path())?;
        let stored: Value = serde_json::from_reader(open(&home.path().join("auth.json"))?)?;
        assert_eq!(stored, json!({"codex_account_fingerprint":id}));
        assert_eq!(cmd.get_args().collect::<Vec<_>>(), ["--auth", "codex"]);
        assert!(cmd.get_envs().all(|(k, _)| k == "CODEX_HOME"));
        for bad in [
            json!({}),
            json!({"codex_account_fingerprint":"short"}),
            json!({"codex_account_fingerprint":id,"codex_private":true}),
        ] {
            std::fs::write(&file, serde_json::to_vec(&bad)?)?;
            assert!(Link::read(source.path()).is_err());
        }
        assert!(available(
            &json!([{"id":MODEL,"supported_reasoning_levels":[EFFORT]}])
        ));
        assert!(!available(
            &json!([{"id":MODEL,"supported_reasoning_levels":["low"]}])
        ));
        assert!(!available(
            &json!([{"id":"other","supported_reasoning_levels":[EFFORT]}])
        ));
        Ok(())
    }

    #[test]
    fn routes() -> Result<()> {
        let mut rows = Vec::new();
        for bits in 0..32 {
            let [codex, guard, key, shared, model] = [16, 8, 4, 2, 1].map(|mask| bits & mask != 0);
            let route = if codex { Route::Codex } else { Route::ApiKey };
            rows.push(
                [
                    codex,
                    guard,
                    key,
                    shared,
                    model,
                    ready(route, guard, key, shared, model),
                ]
                .map(u8::from),
            );
        }
        assert_eq!(rows.iter().filter(|row| row[5] == 1).count(), 6);
        if let Some(dir) = env::var_os("CODER_TEST_RECEIPTS") {
            save(&Path::new(&dir).join("liveRoutes.json"), &rows)?;
        }
        Ok(())
    }
}
