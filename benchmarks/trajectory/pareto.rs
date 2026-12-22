//! Observed cost–latency front for one matched, live, four-policy experiment.
//!
//! Compare logged microdollars, not token counts or binary floating-point
//! representations of equal charges. No aggregation or inference across tasks.

// Rust guideline compliant 2026-08-12

#[path = "pareto/chart.rs"]
mod chart;

use super::{
    Context, EFFORT, Grade, MODEL, POLICIES, Path, Result, ensure, fingerprint, json, open,
    registry,
};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    fs::File,
    io::{Read, Write},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Point {
    micros: u64,
    ms: u64,
    passed: bool,
}

impl Point {
    fn dominates(self, other: Self) -> bool {
        self.passed
            && self.micros <= other.micros
            && self.ms <= other.ms
            && (self.micros < other.micros || self.ms < other.ms)
    }
    fn optimal(self, points: &[Self]) -> bool {
        self.passed && !points.iter().any(|p| p.dominates(self))
    }
}

struct Trial {
    task: String,
    version: u32,
    points: Vec<Point>,
}

impl Trial {
    fn parse(data: &Value) -> Result<Self> {
        ensure!(
            data["schema"] == 2 && data["model"] == MODEL && data["effort"] == EFFORT,
            "Expected a registered pilot report"
        );
        let id: registry::Identity = serde_json::from_value(data["identity"].clone())?;
        let job = registry::jobs(&registry::Selection {
            task: Some(id.id.clone()),
            ..Default::default()
        })?
        .remove(0);
        ensure!(
            id == job.identity && data["task"] == id.slug,
            "Unknown task definition"
        );
        let rows = data["attempts"].as_array().context("Missing attempts")?;
        ensure!(rows.len() == POLICIES.len(), "Expected one matched batch");
        let first = &rows[0];
        ensure!(
            matches!(first["auth"].as_str(), Some("codex" | "api_key"))
                && first["turn_limit"]
                    .as_u64()
                    .is_some_and(|v| v > 0 && v <= job.turns.into())
                && first["timeout_s"]
                    .as_u64()
                    .is_some_and(|v| v > 0 && v <= job.timeout_s)
                && first["threshold_usd"].as_f64().is_some_and(|v| v > 0.),
            "Missing live settings"
        );
        for key in ["coder_sha256", "image_sha256"] {
            ensure!(
                first[key].as_str().is_some_and(fingerprint),
                "Missing build fingerprint"
            );
        }
        let mut points = Vec::with_capacity(POLICIES.len());
        for policy in POLICIES {
            let row = rows
                .iter()
                .find(|r| r["policy"] == policy)
                .context("Missing policy")?;
            ensure!(
                row["live"] == true
                    && row["recorded"] == true
                    && row["accounted"] == true
                    && row["fixture_sha256"] == id.fixture_sha256
                    && [
                        "auth",
                        "turn_limit",
                        "timeout_s",
                        "threshold_usd",
                        "coder_sha256",
                        "image_sha256"
                    ]
                    .iter()
                    .all(|&key| row[key] == first[key]),
                "Require verified, matched live attempts"
            );
            let grade: Grade = serde_json::from_value(row["grade"].clone())?;
            let passed = grade == Grade::Passed;
            ensure!(grade != Grade::Unscored, "Attempt not graded");
            if grade != Grade::Interrupted {
                let checks = row["checks"].as_array().context("Missing checks")?;
                let public = row["public"].as_bool().context("Missing public grade")?;
                let milestones = super::checkpoints_passed(row, job.driver.earlier.len())?;
                ensure!(
                    checks.len() == job.driver.expected.len()
                        && checks.iter().all(Value::is_boolean)
                        && passed == (milestones && public && checks.iter().all(|v| v == true)),
                    "Inconsistent grade"
                );
            }
            let usage = &row["usage"];
            let count = |key: &str| usage[key].as_u64().context("Missing token accounting");
            let cached = count("cached_reads")?
                .checked_add(count("writes")?)
                .context("Invalid cache totals")?;
            ensure!(
                cached <= count("input")? && usage["output"].is_u64(),
                "Invalid token accounting"
            );
            let cost = usage["logged_usd"].as_f64().context("Missing charge")? * 1_000_000.;
            let ms = row["wall_ms"].as_u64().context("Missing elapsed time")?;
            ensure!(
                (0.0..=1e12).contains(&cost)
                    && (cost - cost.round()).abs() < 0.001
                    && ms <= u64::from(u32::MAX),
                "Invalid measurement"
            );
            points.push(Point {
                micros: cost.round() as u64,
                ms,
                passed,
            });
        }
        Ok(Self {
            task: id.id,
            version: id.version,
            points,
        })
    }

    fn summary(&self, digest: &str) -> Value {
        let points = &self.points;
        let mut frontier = Vec::new();
        let mut rows = Vec::new();
        for (policy, &p) in POLICIES.into_iter().zip(points) {
            let optimal = p.optimal(points);
            if optimal {
                frontier.push(policy);
            }
            let beaten_by: Vec<_> = POLICIES
                .into_iter()
                .zip(points)
                .filter_map(|(name, q)| (p.passed && q.dominates(p)).then_some(name))
                .collect();
            rows.push(json!({"policy":policy,"passed":p.passed,"wall_ms":p.ms,"logged_micro_usd":p.micros,"optimal":optimal,"dominated_by":beaten_by}));
        }
        json!({"schema":"pareto-v1","results_sha256":digest,"task_id":self.task,"version":self.version,"frontier":frontier,"points":rows})
    }
}

// Idempotent regeneration is allowed; never replace an existing artifact.
fn publish(path: &Path, bytes: &[u8]) -> Result<()> {
    if path.try_exists()? {
        let mut old = Vec::new();
        open(path)?.read_to_end(&mut old)?;
        ensure!(
            old == bytes,
            "Refusing to overwrite a changed Pareto artifact"
        );
    } else {
        let parent = path.parent().context("Missing directory")?;
        let mut f = tempfile::NamedTempFile::new_in(parent)?;
        f.write_all(bytes)?;
        f.as_file().sync_all()?;
        f.persist_noclobber(path)?;
        File::open(parent)?.sync_all()?;
    }
    Ok(())
}

pub(super) fn generate(dir: &Path) -> Result<()> {
    super::directory(dir, false)?;
    let mut source = Vec::new();
    open(&dir.join("results.json"))?.read_to_end(&mut source)?;
    let trial = Trial::parse(&serde_json::from_slice(&source)?)?;
    let hash = super::hex(&Sha256::digest(&source));
    publish(
        &dir.join("pareto.json"),
        &serde_json::to_vec_pretty(&trial.summary(&hash))?,
    )?;
    publish(&dir.join("pareto.svg"), chart::draw(&trial)?.as_bytes())
}

#[cfg(test)]
mod tests {
    use super::*;
    const PILOT: &str = include_str!(
        "../experiments/20261221T222112700Z-a83c6d87fb9f4f6f86c9a5a6978ab2a5/results.json"
    );

    #[test]
    fn frontier_receipt() -> Result<()> {
        let points = [
            (52, 2, true),
            (40, 4, true),
            (40, 4, true),
            (52, 3, true),
            (43, 4, true),
            (22, 1, false),
            (52, 6, true),
        ]
        .map(|(micros, ms, passed)| Point { micros, ms, passed });
        let rows: Vec<_> = points
            .iter()
            .map(|p| {
                [
                    p.micros,
                    p.ms,
                    u64::from(p.passed),
                    u64::from(p.optimal(&points)),
                ]
            })
            .collect();
        assert_eq!(rows.iter().filter(|r| r[3] == 1).count(), 3);
        if let Some(dir) = std::env::var_os("CODER_TEST_RECEIPTS") {
            super::super::save(&Path::new(&dir).join("paretoFront.json"), &rows)?;
        }
        Ok(())
    }

    #[test]
    fn pilot_and_edge_cases() -> Result<()> {
        let mut data: Value = serde_json::from_str(PILOT)?;
        let trial = Trial::parse(&data)?;
        assert_eq!(trial.summary("")["frontier"], json!(["full", "economic"]));
        for (key, value) in [
            ("live", json!(false)),
            ("accounted", json!(false)),
            ("recorded", json!(false)),
            ("auth", json!("api_key")),
            ("policy", json!("core")),
            ("usage", json!(null)),
            ("threshold_usd", json!(99)),
            ("public", json!(false)),
            ("grade", json!("unscored")),
        ] {
            let mut bad = data.clone();
            bad["attempts"][0][key] = value;
            assert!(Trial::parse(&bad).is_err(), "accepted {key}");
        }
        for row in data["attempts"].as_array_mut().unwrap() {
            row["usage"]["logged_usd"] = json!(0.03);
            row["wall_ms"] = json!(1000);
        }
        let tied = Trial::parse(&data)?;
        assert_eq!(tied.summary("")["frontier"], json!(POLICIES));
        assert!(chart::draw(&tied)?.contains("FCEA"));
        for row in data["attempts"].as_array_mut().unwrap() {
            row["grade"] = json!("failed");
            row["public"] = json!(false);
        }
        let empty = Trial::parse(&data)?;
        assert_eq!(empty.summary("")["frontier"], json!([]));
        assert!(chart::draw(&empty)?.contains("No successful attempts"));
        Ok(())
    }

    #[test]
    fn failed_handoff_cannot_reach_the_frontier() -> Result<()> {
        let mut report: Value = serde_json::from_str(PILOT)?;
        let job = registry::jobs(&registry::Selection {
            task: Some("003".into()),
            ..Default::default()
        })?
        .remove(0);
        report["identity"] = json!(job.identity);
        report["task"] = json!(job.identity.slug);
        for row in report["attempts"].as_array_mut().unwrap() {
            row["fixture_sha256"] = json!(job.identity.fixture_sha256);
            row["checks"] = json!(vec![true; job.driver.expected.len()]);
            row["completed_prompts"] = json!(5);
            row["checkpoints"] = json!([true, true, true, true]);
        }
        assert!(Trial::parse(&report).is_ok());
        report["attempts"][0]["checkpoints"][1] = json!(false);
        assert!(Trial::parse(&report).is_err());
        report["attempts"][0]["grade"] = json!("failed");
        assert_eq!(
            Trial::parse(&report)?.summary("")["frontier"],
            json!(["economic"])
        );
        Ok(())
    }

    #[test]
    fn artifacts_are_write_once() -> Result<()> {
        let dir = tempfile::tempdir()?;
        std::fs::write(dir.path().join("results.json"), PILOT)?;
        generate(dir.path())?;
        generate(dir.path())?;
        let path = dir.path().join("pareto.svg");
        std::fs::write(&path, "keep")?;
        assert!(generate(dir.path()).is_err());
        assert_eq!(std::fs::read_to_string(&path)?, "keep");
        Ok(())
    }
}
