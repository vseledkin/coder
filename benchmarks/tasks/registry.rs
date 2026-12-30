//! Resolve immutable benchmark definitions before creating a batch or contacting a provider.

// Rust guideline compliant 2026-08-12

use super::{Context, Result, ensure, fingerprint, hex, json, task};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashSet};

#[path = "003-config-migration/task.rs"]
mod migration;
#[path = "002-concurrent-scheduler/task.rs"]
mod scheduler;

const SOURCE: &str = include_str!("registry.toml");

#[derive(clap::Subcommand)]
pub(super) enum Action {
    /// List the catalog and named suites as JSON.
    List,
    /// Print metadata and the full prompt or draft for one ID.
    Show { id: String },
    /// Check the embedded catalog, fingerprints and executable fixtures offline.
    Validate {
        /// Allow three independent offline calibrations to run concurrently.
        #[arg(long)]
        parallel: bool,
    },
}

#[derive(clap::Args, Clone, Default)]
pub(super) struct Selection {
    /// Three-digit task ID. Defaults to the registry default.
    #[arg(long, conflicts_with = "suite")]
    pub(super) task: Option<String>,
    /// Run a named suite in registry order, using BATCH-ID per member.
    #[arg(long)]
    pub(super) suite: Option<String>,
    /// Lower the per-task turn limit.
    #[arg(long,value_parser=clap::value_parser!(u32).range(1..=70))]
    pub(super) turns: Option<u32>,
    /// Lower the per-task timeout.
    #[arg(long,value_parser=clap::value_parser!(u64).range(1..=7200))]
    pub(super) timeout_s: Option<u64>,
}

#[derive(Clone, Copy, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
enum Status {
    Planned,
    Implemented,
    Validated,
    Retired,
}

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
enum Difficulty {
    Easy,
    Medium,
    Hard,
    Expert,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Entry {
    id: String,
    slug: String,
    version: u32,
    title: String,
    description: String,
    status: Status,
    difficulty: Difficulty,
    acceptance: String,
    max_turns: u32,
    timeout_s: u64,
    fixture_sha256: Option<String>,
    draft_prompt: Option<String>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Registry {
    schema: u32,
    default: String,
    pins: BTreeMap<String, String>,
    suites: BTreeMap<String, Vec<String>>,
    tasks: Vec<Entry>,
}

/// Stored inside the sealed plan. Historical reads do not require today's registry.
#[derive(Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Identity {
    pub(super) id: String,
    pub(super) slug: String,
    pub(super) version: u32,
    pub(super) fixture_sha256: String,
    definition_sha256: String,
}

pub(super) struct Job {
    pub(super) identity: Identity,
    pub(super) driver: &'static task::Driver,
    pub(super) turns: u32,
    pub(super) timeout_s: u64,
}

fn valid_id(s: &str) -> bool {
    s.len() == 3 && s != "000" && s.bytes().all(|b| b.is_ascii_digit())
}
fn slug(s: &str) -> bool {
    s.len() <= 64
        && s.split('-').all(|p| {
            !p.is_empty()
                && p.bytes()
                    .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit())
        })
}
fn allowed(status: Status, driver: bool, pinned: bool, limits: bool) -> bool {
    status == Status::Validated && driver && pinned && limits
}

// Only reviewed, compiled Rust adapters may run. No shell or path interpolation from TOML.
fn adapter(id: &str, version: u32, name: &str) -> Option<&'static task::Driver> {
    match (id, version, name) {
        ("001", 1, "usage-repair") => Some(&task::USAGE),
        ("002", 1, "concurrent-scheduler") => Some(&scheduler::SCHEDULER),
        ("003", 1, "config-migration") => Some(&migration::MIGRATION),
        _ => None,
    }
}

impl Identity {
    pub(super) fn valid(&self, fixture: Option<&str>) -> bool {
        valid_id(&self.id)
            && slug(&self.slug)
            && self.version > 0
            && fingerprint(&self.definition_sha256)
            && fingerprint(&self.fixture_sha256)
            && fixture == Some(self.fixture_sha256.as_str())
    }
    pub(super) fn driver(&self) -> Result<&'static task::Driver> {
        adapter(&self.id, self.version, &self.slug).context("Missing historical driver")
    }
}

pub(super) fn budget(total: u32, stages: usize) -> u32 {
    total / stages as u32
}

impl Entry {
    fn driver(&self) -> Option<&'static task::Driver> {
        adapter(&self.id, self.version, &self.slug)
    }
    fn identity(&self, driver: &task::Driver) -> Result<Identity> {
        let fixture_sha256 = driver.fingerprint(&driver.fixture(driver.defects)?);
        let definition = serde_json::to_vec(&(
            self,
            driver.files,
            driver.defects,
            driver.expected,
            &fixture_sha256,
        ))?;
        Ok(Identity {
            id: self.id.clone(),
            slug: self.slug.clone(),
            version: self.version,
            fixture_sha256,
            definition_sha256: hex(&Sha256::digest(definition)),
        })
    }
    fn resolve(&self, select: &Selection) -> Result<Job> {
        let turns = select.turns.unwrap_or(self.max_turns);
        let timeout_s = select.timeout_s.unwrap_or(self.timeout_s);
        let driver = self.driver();
        let identity = driver.map(|d| self.identity(d)).transpose()?;
        let pinned = identity
            .as_ref()
            .is_some_and(|i| i.valid(self.fixture_sha256.as_deref()));
        let limits = (1..=self.max_turns.min(70)).contains(&turns)
            && driver.is_some_and(|d| budget(turns, d.earlier.len() + 1) > 0)
            && (1..=self.timeout_s).contains(&timeout_s);
        ensure!(
            allowed(self.status, driver.is_some(), pinned, limits),
            "Task {} is not validated, its fixture changed, or limits exceed its bounds",
            self.id
        );
        Ok(Job {
            identity: identity.context("No identity")?,
            driver: driver.context("No driver")?,
            turns,
            timeout_s,
        })
    }
}

impl Registry {
    fn load(text: &str) -> Result<Self> {
        let reg: Self =
            toml::from_str(text).map_err(|_| anyhow::anyhow!("Invalid registry TOML or schema"))?;
        ensure!(
            reg.schema == 1 && !reg.tasks.is_empty(),
            "Unsupported or empty registry"
        );
        let mut ids = HashSet::new();
        let mut names = HashSet::new();
        for t in &reg.tasks {
            ensure!(
                valid_id(&t.id) && ids.insert(&t.id) && slug(&t.slug) && names.insert(&t.slug),
                "Duplicate or invalid task ID or slug"
            );
            ensure!(
                t.version > 0
                    && (1..=7200).contains(&t.timeout_s)
                    && t.max_turns > 0
                    && [&t.title, &t.description, &t.acceptance]
                        .iter()
                        .all(|s| !s.trim().is_empty()),
                "Incomplete task {}",
                t.id
            );
            match t.status {
                Status::Planned => ensure!(
                    t.driver().is_none()
                        && t.fixture_sha256.is_none()
                        && t.draft_prompt
                            .as_ref()
                            .is_some_and(|s| !s.trim().is_empty()),
                    "Invalid planned task"
                ),
                Status::Implemented | Status::Validated => {
                    let d = t.driver().context("Missing compiled driver")?;
                    ensure!(
                        t.draft_prompt.is_none()
                            && !d.prompt.trim().is_empty()
                            && t.identity(d)?.valid(t.fixture_sha256.as_deref()),
                        "Fixture fingerprint mismatch for {}",
                        t.id
                    );
                    if t.status == Status::Validated {
                        t.resolve(&Selection::default())?;
                        let key = format!("{}-v{}", t.id, t.version);
                        let actual = t.identity(d)?.definition_sha256;
                        ensure!(
                            reg.pins.get(&key) == Some(&actual),
                            "Unpinned or changed definition {key}; calculated {actual}"
                        );
                    }
                }
                Status::Retired => ensure!(
                    t.fixture_sha256.as_deref().is_none_or(fingerprint),
                    "Invalid retired fixture"
                ),
            }
        }
        reg.get(&reg.default)?.resolve(&Selection::default())?;
        for (name, members) in &reg.suites {
            let mut seen = HashSet::new();
            ensure!(slug(name) && !members.is_empty(), "Invalid or empty suite");
            for id in members {
                ensure!(seen.insert(id), "Duplicate suite member");
                reg.get(id)?.resolve(&Selection::default())?;
            }
        }
        Ok(reg)
    }
    fn get(&self, id: &str) -> Result<&Entry> {
        self.tasks
            .iter()
            .find(|e| e.id == id)
            .context("Unknown task ID; use tasks list")
    }
    fn jobs(&self, select: &Selection) -> Result<Vec<Job>> {
        if let Some(name) = &select.suite {
            ensure!(select.task.is_none(), "Choose a task or suite");
            self.suites
                .get(name)
                .context("Unknown suite; use tasks list")?
                .iter()
                .map(|id| self.get(id)?.resolve(select))
                .collect()
        } else {
            Ok(vec![
                self.get(select.task.as_ref().unwrap_or(&self.default))?
                    .resolve(select)?,
            ])
        }
    }
}

pub(super) fn jobs(select: &Selection) -> Result<Vec<Job>> {
    Registry::load(SOURCE)?.jobs(select)
}

pub(super) fn command(action: Action) -> Result<()> {
    let registry = Registry::load(SOURCE)?;
    let value = match action {
        Action::List => json!(registry),
        Action::Show { id } => {
            let e = registry.get(&id)?;
            let driver = e.driver();
            let prompt = driver
                .map(|d| {
                    d.prompts()
                        .map(str::trim_end)
                        .collect::<Vec<_>>()
                        .join("\n\n")
                })
                .or_else(|| e.draft_prompt.clone());
            json!({"entry":e,"identity":driver.map(|d|e.identity(d)).transpose()?,"prompt":prompt,"runnable":e.status==Status::Validated})
        }
        Action::Validate { parallel } => {
            let entries: Vec<_> = registry
                .tasks
                .iter()
                .filter(|e| matches!(e.status, Status::Validated | Status::Implemented))
                .collect();
            let workers = if parallel { 3 } else { 1 };
            let checked = crate::fixture_pool::collect(&entries, workers, |e| {
                let driver = e.driver().context("Missing driver")?;
                let score = driver.calibrate()?;
                Ok(
                    json!({"identity":e.identity(driver)?,"checks":score.rows.len(),"defects":driver.defects.len(),"milestones":driver.earlier.len()+1}),
                )
            })?;
            json!({"valid":true,"tasks":registry.tasks.len(),"calibrated":checked,"suites":registry.suites})
        }
    };
    println!("{}", serde_json::to_string_pretty(&value)?);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;

    #[test]
    fn migration_reference() -> Result<()> {
        let d = &migration::MIGRATION;
        let r: Registry = toml::from_str(SOURCE)?;
        assert_eq!(
            d.fingerprint(&d.fixture(d.defects)?),
            r.get("003")?.fixture_sha256.as_deref().unwrap_or_default()
        );
        let score = d.grade_at(&d.fixture(&[])?, task::local, &std::env::temp_dir())?;
        assert!(score.passed(), "{:?}", score.rows);
        let mut limits = Vec::new();
        for turns in [0, 1, 4, 5, 9, 10, 30, 50, 69, 70] {
            for stages in [1, 5] {
                limits.push([turns, stages, budget(turns, stages as usize)]);
            }
        }
        if let Some(dir) = std::env::var_os("CODER_TEST_RECEIPTS") {
            super::super::save(&Path::new(&dir).join("configMigration.json"), &score.rows)?;
            super::super::save(&Path::new(&dir).join("milestoneBudget.json"), &limits)?;
        }
        Ok(())
    }
    #[test]
    fn scheduler_reference() -> Result<()> {
        let d = &scheduler::SCHEDULER;
        let actual = d.fingerprint(&d.fixture(d.defects)?);
        let r: Registry = toml::from_str(SOURCE)?;
        assert_eq!(
            actual,
            r.get("002")?.fixture_sha256.as_deref().unwrap_or_default()
        );
        let score = d.grade_at(&d.fixture(&[])?, task::local, &std::env::temp_dir())?;
        assert!(score.passed());
        if let Some(dir) = std::env::var_os("CODER_TEST_RECEIPTS") {
            super::super::save(&Path::new(&dir).join("schedulerRepair.json"), &score.rows)?;
        }
        Ok(())
    }

    #[test]
    fn admission_receipt() -> Result<()> {
        let mut rows = Vec::new();
        for (s, status) in [
            Status::Planned,
            Status::Implemented,
            Status::Validated,
            Status::Retired,
        ]
        .into_iter()
        .enumerate()
        {
            for bits in 0..8 {
                let [driver, pinned, limits] = [4, 2, 1].map(|mask| bits & mask != 0);
                rows.push([
                    s as u8,
                    driver.into(),
                    pinned.into(),
                    limits.into(),
                    allowed(status, driver, pinned, limits).into(),
                ]);
            }
        }
        assert_eq!(rows.iter().filter(|r| r[4] == 1).count(), 1);
        if let Some(dir) = std::env::var_os("CODER_TEST_RECEIPTS") {
            super::super::save(&Path::new(&dir).join("taskAdmission.json"), &rows)?;
        }
        Ok(())
    }

    #[test]
    fn selection_and_limits() -> Result<()> {
        let r = Registry::load(SOURCE)?;
        let default = r.jobs(&Selection::default())?.remove(0);
        let suite = r.jobs(&Selection {
            suite: Some("core".into()),
            ..Selection::default()
        })?;
        assert_eq!(default.identity.id, "001");
        assert_eq!((default.turns, default.timeout_s), (30, 900));
        assert_eq!(suite.len(), 1);
        assert!(suite[0].identity == default.identity);
        let pair = r.jobs(&Selection {
            suite: Some("repairs".into()),
            ..Selection::default()
        })?;
        assert_eq!(pair.len(), 2);
        for (id, turns, admit) in [
            ("002", 51, false),
            ("003", 4, false),
            ("003", 5, true),
            ("003", 70, true),
            ("003", 71, false),
        ] {
            assert_eq!(
                r.jobs(&Selection {
                    task: Some(id.into()),
                    turns: Some(turns),
                    ..Default::default()
                })
                .is_ok(),
                admit
            );
        }
        assert!(pair[0].identity == default.identity);
        assert_eq!(pair[1].identity.id, "002");
        assert_eq!((pair[1].turns, pair[1].timeout_s), (50, 1800));
        assert!(
            r.jobs(&Selection {
                turns: Some(31),
                ..Selection::default()
            })
            .is_err()
        );
        assert!(
            r.jobs(&Selection {
                suite: Some("repairs".into()),
                turns: Some(31),
                ..Selection::default()
            })
            .is_err()
        );
        assert!(
            r.jobs(&Selection {
                task: Some("002".into()),
                turns: Some(50),
                ..Selection::default()
            })
            .is_ok()
        );
        for id in ["004", "005", "1", "000", "999"] {
            assert!(
                r.jobs(&Selection {
                    task: Some(id.to_owned()),
                    ..Selection::default()
                })
                .is_err()
            );
        }
        assert!(
            r.jobs(&Selection {
                timeout_s: Some(901),
                ..Selection::default()
            })
            .is_err()
        );
        assert!(
            r.jobs(&Selection {
                suite: Some("missing".into()),
                ..Selection::default()
            })
            .is_err()
        );
        Ok(())
    }

    #[test]
    fn invalid_registry_is_never_partially_selected() {
        for (from, to) in [
            ("schema = 1", "schema = 2"),
            ("schema = 1", "scheme = 1"),
            ("id = \"002\"", "id = \"001\""),
            ("slug = \"concurrent-scheduler\"", "slug = \"usage-repair\""),
            ("status = \"planned\"", "status = \"validated\""),
            ("status = \"validated\"", "status = \"retired\""),
            ("status = \"validated\"", "status = \"implemented\""),
            ("max_turns = 30", "max_turns = 0"),
            ("2b712b24", "abc12345"),
            ("a4d2c86c", "00000000"),
            ("timeout_s = 900", "timeout_s = 899"),
            ("core = [\"001\"]", "core = []"),
            ("core = [\"001\"]", "core = [\"001\",\"004\"]"),
            ("core = [\"001\"]", "core = [\"001\",\"999\"]"),
            ("core = [\"001\"]", "core = [\"001\",\"001\"]"),
        ] {
            assert!(SOURCE.contains(from));
            assert!(
                Registry::load(&SOURCE.replacen(from, to, 1)).is_err(),
                "Accepted mutation: {to}"
            );
        }
    }
}
