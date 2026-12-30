//! Publish timestamped measurements without exporting private sessions or code.

// Rust guideline compliant 2026-08-12

use super::{
    Archive, Context, EFFORT, File, Grade, MODEL, OpenOptions, POLICIES, Path, PathBuf, Result,
    Write, digest, directory, ensure, fingerprint, fs, inventory, json, label, open, save, task,
};
use chrono::Utc;
use serde_json::Value;
use std::{
    collections::BTreeMap,
    os::unix::fs::{MetadataExt, OpenOptionsExt},
};

pub(super) struct Experiment {
    path: PathBuf,
}

fn persist(path: &Path, data: &Value) -> Result<()> {
    if !path.try_exists()? {
        save(path, data)?;
    }
    ensure!(
        digest(path)?
            == super::hex(&<sha2::Sha256 as sha2::Digest>::digest(serde_json::to_vec(
                data
            )?)),
        "Record changed"
    );
    Ok(())
}

impl Experiment {
    pub(super) fn start(a: &Archive, base: &Path, fresh: bool) -> Result<Self> {
        directory(base, false)?;
        let link = a.root.join("experiment.json");
        if fresh {
            ensure!(fs::read_dir(&a.root)?.next().is_none(), "Use a fresh batch");
        }
        let path = if link.try_exists()? {
            let id: String = serde_json::from_reader(open(&link)?)?;
            ensure!(label(&id), "Invalid experiment reference");
            let p = base.join(id);
            directory(&p, false)?;
            p
        } else {
            let id = format!(
                "{}-{}",
                Utc::now().format("%Y%m%dT%H%M%S%3fZ"),
                uuid::Uuid::new_v4().simple()
            );
            let p = base.join(&id);
            fs::create_dir(&p)?;
            save(&link, &id)?;
            p
        };
        let exp = Self { path };
        exp.log(if fresh {
            "experiment_started"
        } else {
            "teardown_requested"
        })?;
        eprintln!(
            "Experiment: {}",
            exp.path
                .file_name()
                .and_then(|s| s.to_str())
                .context("Experiment ID")?
        );
        Ok(exp)
    }

    pub(super) fn log(&self, event: &'static str) -> Result<()> {
        let mut file = OpenOptions::new()
            .append(true)
            .create(true)
            .mode(0o600)
            .custom_flags(nix::libc::O_NOFOLLOW | nix::libc::O_NONBLOCK)
            .open(self.path.join("journal.jsonl"))?;
        let m = file.metadata()?;
        ensure!(m.is_file() && m.nlink() == 1, "Unsafe journal");
        writeln!(
            file,
            "{}",
            json!({"utc":Utc::now().to_rfc3339(),"event":event})
        )?;
        file.sync_all()?;
        File::open(&self.path)?.sync_all()?;
        Ok(())
    }

    // Do not serialize unrestricted plan, manifest, journal or outcome text here.
    fn measurements(&self, a: &Archive) -> Result<Value> {
        let mut rows = Vec::new();
        let mut identities = std::collections::HashSet::new();
        for policy in POLICIES {
            let (plan, grade, e) = a.check(policy)?;
            let profile = plan.profile.context("Not a coordinated batch")?;
            identities.insert(profile.task.clone());
            let outcome = e.outcome.as_ref().context("No grading receipt")?;
            let checks: Option<Vec<bool>> = outcome["checks"]
                .as_array()
                .map(|xs| xs.iter().filter_map(Value::as_bool).collect());
            let started = chrono::DateTime::parse_from_rfc3339(&plan.started)?.to_utc();
            let image = profile
                .image
                .as_deref()
                .and_then(|s| s.strip_prefix("sha256:"))
                .filter(|s| fingerprint(s));
            rows.push(json!({"policy":policy,"started_utc":started.to_rfc3339(),"live":profile.live,"turn_limit":profile.turns,
                "timeout_s":profile.timeout_s,"threshold_usd":profile.threshold.and_then(|v|v.parse::<f64>().ok()),
                "image_sha256":image,"coder_sha256":plan.binary,"fixture_sha256":plan.fixture,
                "grade":grade,"checks":checks,"public":outcome["public"].as_bool(),"wall_ms":outcome["wall_ms"].as_u64(),
                "requests":e.requests.len(),"tools":e.tools.len(),"projections":e.projections,"usage":e.metrics(),
                "recorded":e.recorded(),"accounted":e.accounted()}));
            if let Some(n) = outcome["completed_prompts"].as_u64() {
                let row = rows.last_mut().context("Missing measurement")?;
                row["completed_prompts"] = json!(n);
                if let Some(values) = outcome["checkpoints"].as_array() {
                    let checks = values
                        .iter()
                        .map(Value::as_bool)
                        .collect::<Option<Vec<_>>>()
                        .context("Malformed checkpoints")?;
                    row["checkpoints"] = json!(checks);
                }
            }
            if let Some(auth) = profile.auth {
                rows.last_mut().context("Missing measurement")?["auth"] = json!(auth);
            }
        }
        ensure!(identities.len() == 1, "Mismatched task definitions");
        if let Some(task) = identities.into_iter().next().flatten() {
            Ok(
                json!({"schema":2,"task":task.slug,"identity":task,"model":MODEL,"effort":EFFORT,"attempts":rows}),
            )
        } else {
            // Preserve the exact schema and byte order for pre-registry batches.
            Ok(
                json!({"schema":1,"task":"usage-repair","model":MODEL,"effort":EFFORT,"attempts":rows}),
            )
        }
    }

    pub(super) fn teardown(&self, a: &Archive) -> Result<()> {
        let work = a.root.join("work");
        let profile = super::open(&a.root.join("coordinator.json"))?;
        let profile: super::coordinator::Profile = serde_json::from_reader(profile)?;
        let results = self.measurements(a)?;
        persist(&self.path.join("results.json"), &results)?;
        self.log("results_saved")?;
        let verified = super::observe::compare(std::slice::from_ref(a)).is_ok();
        ensure!(verified, "Incomplete archive; retaining scratch");
        if profile.live && profile.auth.is_some() && profile.task.is_some() {
            super::pareto::generate(&self.path)?;
            self.log("pareto_saved")?;
        }
        if !work.try_exists()? {
            return self.log("already_clean");
        }
        let driver = match profile.task.as_ref() {
            Some(id) => id.driver()?,
            None => &task::USAGE,
        };
        directory(&work, true)?;
        let owned = fs::read_dir(&work)?
            .all(|e| e.is_ok_and(|e| POLICIES.contains(&e.file_name().to_str().unwrap_or(""))));
        let mut identical = true;
        let mut submissions = BTreeMap::new();
        for policy in POLICIES {
            let (plan, grade, e) = a.check(policy)?;
            ensure!(plan.profile.as_ref() == Some(&profile), "Profile changed");
            let root = work.join(policy);
            directory(&root, false)?;
            let home = root.join("home");
            directory(&home, false)?;
            let original = inventory(&home, &plan.session)?;
            let sealed = inventory(&a.slot(policy)?.join("evidence"), "run")?;
            let hashes = |items: Vec<(PathBuf, String)>| -> Result<BTreeMap<_, _>> {
                items
                    .into_iter()
                    .map(|(p, k)| Ok((k, digest(&p)?)))
                    .collect()
            };
            identical &= hashes(original)? == hashes(sealed)?;
            let candidate = driver.candidate(&root.join("candidate"))?;
            let outcome = e.outcome.as_ref().context("Missing receipt")?;
            if grade != Grade::Interrupted {
                identical &= outcome["candidate_sha256"] == driver.fingerprint(&candidate);
            }
            let key = driver.fingerprint(&candidate);
            submissions.insert(policy, json!({"sha256":key,"files":candidate}));
        }
        ensure!(
            owned && identical,
            "Unowned or changed work; retaining originals"
        );
        persist(
            &a.root.join("submissions.json"),
            &json!({"candidates":submissions}),
        )?;
        let saved =
            a.root.join("submissions.json").is_file() && self.path.join("results.json").is_file();
        let journaled = self.log("verified_copies_ready").is_ok();
        ensure!(
            may_remove(owned, verified, identical, saved, journaled),
            "Cleanup denied"
        );
        fs::remove_dir_all(&work)?;
        File::open(&a.root)?.sync_all()?;
        self.log("scratch_removed")
    }
}

fn may_remove(owned: bool, verified: bool, identical: bool, saved: bool, journaled: bool) -> bool {
    owned && verified && identical && saved && journaled
}

#[cfg(test)]
#[test]
fn cleanup_decisions() -> Result<()> {
    let rows: Vec<_> = (0..32)
        .map(|bits| {
            let [a, b, c, d, e] = [16, 8, 4, 2, 1].map(|bit| bits & bit != 0);
            [a, b, c, d, e, may_remove(a, b, c, d, e)].map(u8::from)
        })
        .collect();
    assert_eq!(rows.iter().filter(|row| row[5] == 1).count(), 1);
    if let Some(dir) = std::env::var_os("CODER_TEST_RECEIPTS") {
        save(&Path::new(&dir).join("cleanupDecisions.json"), &rows)?;
    }
    Ok(())
}
