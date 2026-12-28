//! Register, seal and recheck local Coder ACP benchmark attempts.
//!
//! Use a new batch for every repetition. Register after session/new and before
//! session/prompt. Seal only when the ACP writer is stopped. No
//! session contents, provider credentials or raw diagnostics in CLI reports.

// Rust guideline compliant 2026-08-12

use anyhow::{Context, Result, ensure};
use clap::{Parser, Subcommand, ValueEnum};
use serde::{Deserialize, Serialize};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs::{self, File, OpenOptions},
    io::{self, Read, Write},
    os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt},
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

#[path = "trajectory/coordinator.rs"]
mod coordinator;
#[path = "trajectory/evidence.rs"]
mod evidence;
#[path = "trajectory/experiment.rs"]
mod experiment;
mod fixture_pool;
#[path = "trajectory/lab.rs"]
mod lab;
#[path = "trajectory/login.rs"]
mod login;
#[path = "trajectory/observe.rs"]
mod observe;
#[path = "trajectory/pareto.rs"]
mod pareto;
#[path = "trajectory/peer.rs"]
mod peer;
#[path = "tasks/registry.rs"]
mod registry;
#[path = "trajectory/sandbox.rs"]
mod sandbox;
#[path = "tasks/driver.rs"]
mod task;
use evidence::Evidence;

const MODEL: &str = "gpt-6.1-sol";
const EFFORT: &str = "medium";
const POLICIES: [&str; 4] = ["full", "core", "economic", "adaptive"];

#[derive(Parser)]
struct Args {
    /// Public, unique task/repetition label. Never reuse a batch for a retry.
    #[arg(long)]
    batch: Option<String>,
    /// Use the same Coder build as the benchmark.
    #[arg(long, default_value = "target/release/coder")]
    coder: PathBuf,
    #[command(subcommand)]
    command: Operation,
}
#[derive(Subcommand)]
enum Operation {
    /// Reproduce a verified live experiment’s chart from its results.json directory.
    Pareto { directory: PathBuf },
    /// Inspect or calibrate the embedded benchmark registry without a batch.
    Tasks {
        #[command(subcommand)]
        action: registry::Action,
    },
    /// Bootstrap Colima and team, run, preserve measurements and clean up.
    Lab(lab::Settings),
    /// Verify and preserve a coordinated batch, then remove only its scratch tree.
    Teardown,
    /// Run all four policies for a registered task or suite. Scripted loopback unless --live.
    Run(coordinator::Options),
    /// Reserve one policy slot. Read the ACP session ID on standard input.
    Begin {
        /// Digest returned by the task generator; required for observe.
        #[arg(long)]
        fixture_sha256: Option<String>,
        #[arg(long)]
        policy: String,
    },
    /// Preserve available evidence, including interrupted and failed attempts.
    Seal {
        #[arg(long)]
        policy: String,
        #[arg(long, value_enum)]
        grade: Grade,
    },
    /// Recheck all four slots, including stored checksums and native trace replay.
    Verify,
    /// Compare this batch with additional matched repetitions, in argument order.
    Observe { batches: Vec<String> },
}
#[derive(Clone, Copy, ValueEnum, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
enum Grade {
    Passed,
    Failed,
    Interrupted,
    Unscored,
}
#[derive(Serialize, Deserialize)]
struct Plan {
    profile: Option<coordinator::Profile>,
    fixture: Option<String>,
    batch: String,
    session: String,
    policy: String,
    model: String,
    effort: String,
    binary: String,
    started: String,
}
#[derive(Serialize, Deserialize)]
struct Manifest {
    outcome: Option<serde_json::Value>,
    version: u32,
    sealed: String,
    grade: Grade,
    files: BTreeMap<String, String>,
}

fn fingerprint(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit())
}
fn label(s: &str) -> bool {
    !s.is_empty()
        && s.len() <= 120
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-'))
}
fn directory(path: &Path, create: bool) -> Result<()> {
    if create && !path.try_exists()? {
        match fs::DirBuilder::new().mode(0o700).create(path) {
            Err(e) if e.kind() != io::ErrorKind::AlreadyExists => return Err(e.into()),
            _ => {}
        }
    }
    let m = path.symlink_metadata()?;
    ensure!(
        m.is_dir() && (!create || m.mode() & 0o077 == 0),
        "Unsafe directory"
    );
    Ok(())
}
fn open(path: &Path) -> Result<File> {
    let file = OpenOptions::new()
        .read(true)
        .custom_flags(nix::libc::O_NOFOLLOW | nix::libc::O_NONBLOCK)
        .open(path)?;
    let m = file.metadata()?;
    ensure!(
        m.is_file() && m.nlink() == 1,
        "Expected a single-link regular file"
    );
    Ok(file)
}
fn write(path: &Path, mut reader: impl Read) -> Result<()> {
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(path)?;
    io::copy(&mut reader, &mut file)?;
    file.sync_all()?;
    Ok(())
}
fn hex(bytes: &[u8]) -> String {
    use std::fmt::Write as _;
    let mut text = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        let _ = write!(text, "{b:02x}");
    }
    text
}
fn stream_digest(mut file: File) -> Result<String> {
    let mut hash = Sha256::new();
    let mut buf = [0u8; 16384];
    loop {
        let n = file.read(&mut buf)?;
        if n == 0 {
            break;
        }
        hash.update(&buf[..n]);
    }
    Ok(hex(&hash.finalize()))
}
fn digest(path: &Path) -> Result<String> {
    stream_digest(open(path)?)
}
fn save(path: &Path, value: &impl Serialize) -> Result<()> {
    let parent = path.parent().context("No parent")?;
    let mut file = tempfile::NamedTempFile::new_in(parent)?;
    serde_json::to_writer(&mut file, value)?;
    file.flush()?;
    file.as_file().sync_all()?;
    file.persist_noclobber(path)?;
    File::open(parent)?.sync_all()?;
    Ok(())
}

fn accepts(required: usize, checks: &[bool]) -> bool {
    checks.len() == required && checks.iter().all(|v| *v)
}

#[cfg(test)]
#[test]
fn fixture_order() -> Result<()> {
    use std::{
        sync::{Mutex, mpsc},
        time::Duration,
    };

    // Uneven groups and repeated values: each input must keep its position.
    let inputs = [7, 4, 7, 2, 5, 1, 3];
    let mut rows = Vec::new();
    for workers in [1, 3, 4] {
        let (tx, rx) = mpsc::channel();
        let rx = Mutex::new(rx);
        let output = fixture_pool::collect(&inputs, workers, |&n| {
            if workers > 1 && n == 4 {
                rx.lock()
                    .expect("receiver poisoned")
                    .recv_timeout(Duration::from_secs(10))?;
            } else if n == 3 {
                tx.send(())?;
            }
            Ok(n)
        })?;
        assert_eq!(output, inputs);
        rows.push(output);
    }
    let failed = fixture_pool::collect(&inputs, 3, |&n| {
        ensure!(n != 5, "fixture failure");
        Ok(n)
    });
    assert_eq!(failed.unwrap_err().to_string(), "fixture failure");
    if let Some(dir) = std::env::var_os("CODER_TEST_RECEIPTS") {
        save(&Path::new(&dir).join("fixtureOrder.json"), &rows)?;
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn milestone_grades() -> Result<()> {
    let mut rows = Vec::new();
    let variants = (0..16).map(|bits| [8, 4, 2, 1].map(|mask| bits & mask != 0).to_vec());
    for checks in variants.chain([vec![], vec![true; 3], vec![true; 5]]) {
        let mut row = checks.iter().copied().map(u8::from).collect::<Vec<_>>();
        row.push(accepts(4, &checks).into());
        rows.push(row);
    }
    assert_eq!(rows.iter().filter(|row| row.last() == Some(&1)).count(), 1);
    if let Some(dir) = std::env::var_os("CODER_TEST_RECEIPTS") {
        save(&Path::new(&dir).join("milestoneGrades.json"), &rows)?;
    }
    Ok(())
}

fn checkpoints_passed(row: &serde_json::Value, count: usize) -> Result<bool> {
    if count == 0 {
        return Ok(true);
    }
    let checks = row["checkpoints"]
        .as_array()
        .context("Missing historical checks")?;
    ensure!(
        row["completed_prompts"] == count + 1
            && checks.len() == count
            && checks.iter().all(serde_json::Value::is_boolean),
        "Invalid milestone count"
    );
    Ok(checks.iter().all(|v| v == true))
}

struct Archive {
    home: PathBuf,
    batch: String,
    root: PathBuf,
    coder: PathBuf,
    binary: String,
}
impl Archive {
    fn new(home: &Path, batch: String, coder: &Path) -> Result<Self> {
        ensure!(label(&batch), "Invalid batch");
        let home = home.canonicalize()?;
        let root = home.join("benchmark-trajectories");
        ensure!(
            !root.starts_with(Path::new(env!("CARGO_MANIFEST_DIR"))),
            "Private archives must be outside the checkout"
        );
        directory(&root, true)?;
        let root = root.join(&batch);
        directory(&root, true)?;
        let coder = coder.canonicalize()?;
        let binary = stream_digest(File::open(&coder)?)?;
        Ok(Self {
            home,
            batch,
            root,
            coder,
            binary,
        })
    }
    fn slot(&self, policy: &str) -> Result<PathBuf> {
        ensure!(POLICIES.contains(&policy), "Unsupported policy");
        Ok(self.root.join(policy))
    }
    fn source(&self, policy: &str, coordinated: bool) -> PathBuf {
        if coordinated {
            self.root.join("work").join(policy).join("home")
        } else {
            self.home.clone()
        }
    }
    fn begin(&self, policy: &str, session: &str, fixture: Option<String>) -> Result<()> {
        ensure!(label(session), "Invalid session");
        ensure!(
            fixture.as_deref().is_none_or(fingerprint),
            "Invalid fixture digest"
        );
        let dir = self.slot(policy)?;
        let config = self.root.join("coordinator.json");
        let profile = if config.try_exists()? {
            Some(serde_json::from_reader(open(&config)?)?)
        } else {
            None
        };
        let sessions = self.source(policy, profile.is_some()).join("sessions");
        directory(&sessions, false)?;
        directory(&sessions.join(session), false)?;
        fs::DirBuilder::new().mode(0o700).create(&dir)?;
        save(
            &dir.join("plan.json"),
            &Plan {
                profile,
                fixture,
                batch: self.batch.clone(),
                session: session.into(),
                policy: policy.into(),
                model: MODEL.into(),
                effort: EFFORT.into(),
                binary: self.binary.clone(),
                started: chrono::Utc::now().to_rfc3339(),
            },
        )
    }
    fn plan(&self, policy: &str) -> Result<(PathBuf, Plan)> {
        let dir = self.slot(policy)?;
        directory(&dir, false)?;
        ensure!(
            dir.symlink_metadata()?.mode() & 0o077 == 0,
            "Non-private archive"
        );
        let p: Plan = serde_json::from_reader(open(&dir.join("plan.json"))?)?;
        ensure!(
            label(&p.session)
                && p.profile
                    .as_ref()
                    .and_then(|v| v.task.as_ref())
                    .is_none_or(|t| t.valid(p.fixture.as_deref()))
                && p.fixture.as_deref().is_none_or(fingerprint)
                && fingerprint(&p.binary)
                && p.batch == self.batch
                && p.policy == policy
                && p.model == MODEL
                && p.effort == EFFORT,
            "Invalid attempt metadata"
        );
        Ok((dir, p))
    }
    fn seal(&self, policy: &str, grade: Grade) -> Result<()> {
        self.seal_with(policy, grade, None)
    }
    fn seal_with(
        &self,
        policy: &str,
        grade: Grade,
        outcome: Option<serde_json::Value>,
    ) -> Result<()> {
        let (dir, p) = self.plan(policy)?;
        ensure!(p.binary == self.binary, "Build changed since registration");
        let snapshot = dir.join("evidence");
        ensure!(!snapshot.try_exists()?, "Attempt already sealed");
        let staging = tempfile::Builder::new()
            .prefix(".capturing-")
            .tempdir_in(&dir)?;
        let root = staging.path();
        for sub in [
            "sessions",
            "sessions/run",
            "sessions/run/log",
            "sessions/run/log/outputs",
            "trace",
            "trace/run",
        ] {
            directory(&root.join(sub), true)?;
        }
        let mut files = BTreeMap::from([("plan.json".to_owned(), digest(&dir.join("plan.json"))?)]);
        for (src, name) in inventory(&self.source(policy, p.profile.is_some()), &p.session)? {
            let dest = root.join(&name);
            write(&dest, open(&src)?)?;
            files.insert(name, digest(&dest)?);
        }
        save(
            &root.join("manifest.json"),
            &Manifest {
                outcome,
                version: 1,
                sealed: chrono::Utc::now().to_rfc3339(),
                grade,
                files,
            },
        )?;
        let seal = digest(&root.join("manifest.json"))?;
        save(&root.join("manifest.sha256"), &seal)?;
        // Publish only a complete snapshot. Nonempty destinations cannot be replaced.
        fs::rename(root, &snapshot)?;
        File::open(&dir)?.sync_all()?;
        Ok(())
    }
    fn check(&self, policy: &str) -> Result<(Plan, Grade, Evidence)> {
        let (dir, plan) = self.plan(policy)?;
        let root = dir.join("evidence");
        directory(&root, false)?;
        let seal: String = serde_json::from_reader(open(&root.join("manifest.sha256"))?)?;
        ensure!(
            digest(&root.join("manifest.json"))? == seal,
            "Manifest changed"
        );
        let m: Manifest = serde_json::from_reader(open(&root.join("manifest.json"))?)?;
        ensure!(m.version == 1, "Unknown archive format");
        let mut files = BTreeMap::from([("plan.json".to_owned(), digest(&dir.join("plan.json"))?)]);
        for (path, name) in inventory(&root, "run")? {
            files.insert(name, digest(&path)?);
        }
        ensure!(files == m.files, "Archive changed");
        let verified = Command::new(&self.coder)
            .args(["trace", "--task"])
            .arg(root.join("sessions/run"))
            .arg("--verify")
            .env("CODER_HOME", &self.home)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()?
            .success();
        let mut e = evidence::inspect(&root, policy, verified)?;
        if let Some(task) = plan
            .profile
            .as_ref()
            .and_then(|profile| profile.task.as_ref())
        {
            let expected = task.driver()?.earlier.len();
            if expected > 0 {
                let row = m.outcome.as_ref().context("Missing milestone receipt")?;
                let hashes = row["checkpoint_digests"]
                    .as_array()
                    .context("Missing checkpoint digests")?;
                ensure!(
                    row["completed_prompts"] == e.completed
                        && e.completed <= expected + 1
                        && hashes.len() == expected.min(e.completed),
                    "Milestone sequence mismatch"
                );
                for (i, hash) in hashes.iter().enumerate() {
                    ensure!(
                        hash == &digest(&dir.join(format!("checkpoint-{i}.json")))?,
                        "Checkpoint changed"
                    );
                }
                if matches!(m.grade, Grade::Passed | Grade::Failed) {
                    let stages = checkpoints_passed(row, expected)?;
                    let final_checks = row["checks"].as_array().context("Missing final checks")?;
                    let success = stages
                        && row["public"] == true
                        && final_checks.len() == task.driver()?.expected.len()
                        && final_checks.iter().all(|v| v == true);
                    ensure!(
                        success == (m.grade == Grade::Passed),
                        "Inconsistent staged grade"
                    );
                }
            }
        }
        e.outcome = m.outcome;
        Ok((plan, m.grade, e))
    }
    fn report(&self) -> Result<bool> {
        let mut complete = true;
        let mut seen = std::collections::HashSet::new();
        let mut builds = std::collections::HashSet::new();
        for policy in POLICIES {
            let dir = self.slot(policy)?;
            let row = if !dir.try_exists()? {
                complete = false;
                json!({"state":"missing"})
            } else if !dir.join("evidence").try_exists()? {
                complete = false;
                json!({"state":"pending"})
            } else if let Ok((plan, grade, e)) = self.check(policy) {
                let distinct = seen.insert(plan.session);
                let profile = plan.profile.clone();
                builds.insert((plan.binary, plan.fixture, plan.profile));
                complete &= distinct && e.recorded() && e.accounted() && grade != Grade::Unscored;
                json!({"state":"sealed","profile":profile,"outcome":e.outcome,"usage":e.metrics(),"distinct":distinct,"grade":grade,"recorded":e.recorded(),"accounted":e.accounted(),"requests":e.requests.len(),"usage_events":e.charged.len(),"tool_calls":e.tools.len(),"projections":e.projections})
            } else {
                complete = false;
                json!({"state":"invalid"})
            };
            println!("{}", json!({"policy":policy,"archive":row}));
        }
        Ok(complete && builds.len() == 1)
    }
}

// Enumerate known evidence only; no configuration, auth, state or workspace trees.
fn inventory(home: &Path, id: &str) -> Result<Vec<(PathBuf, String)>> {
    let mut found = Vec::new();
    for (base, names) in [
        ("sessions", &["transcript.json", "log/journal.jsonl"][..]),
        ("trace", &["requests.jsonl", "blobs.jsonl"][..]),
    ] {
        let parent = home.join(base);
        if !parent.try_exists()? {
            continue;
        }
        directory(&parent, false)?;
        let source = parent.join(id);
        if !source.try_exists()? {
            continue;
        }
        directory(&source, false)?;
        let log = source.join("log");
        if base == "sessions" && log.try_exists()? {
            directory(&log, false)?;
        }
        for name in names {
            let path = source.join(name);
            if path.try_exists()? {
                found.push((path, format!("{base}/run/{name}")));
            }
        }
        let outputs = log.join("outputs");
        if base == "sessions" && outputs.try_exists()? {
            directory(&outputs, false)?;
            for file in fs::read_dir(outputs)? {
                let file = file?;
                let name = file
                    .file_name()
                    .into_string()
                    .map_err(|_| anyhow::anyhow!("Non-UTF8 log"))?;
                ensure!(
                    name.ends_with(".txt")
                        || name.starts_with("compaction-") && name.ends_with(".json"),
                    "Unexpected tool artifact"
                );
                found.push((file.path(), format!("sessions/run/log/outputs/{name}")));
            }
        }
    }
    Ok(found)
}

fn run() -> Result<()> {
    if std::env::args_os()
        .next()
        .is_some_and(|p| Path::new(&p).file_name().is_some_and(|n| n == "bash"))
    {
        return sandbox::shell();
    }
    let args = Args::parse();
    if let Operation::Pareto { directory } = &args.command {
        return pareto::generate(directory).inspect_err(|e| eprintln!("Pareto: {e}"));
    }
    if let Operation::Tasks { action } = args.command {
        return registry::command(action).inspect_err(|e| eprintln!("Task registry: {e}"));
    }
    let batch = args
        .batch
        .context("--batch is required")
        .inspect_err(|e| eprintln!("{e}"))?;
    let home = std::env::var_os("CODER_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|p| PathBuf::from(p).join(".coder")))
        .context("Missing Coder home")?;
    let selection = match &args.command {
        Operation::Run(o) => Some(&o.selection),
        Operation::Lab(s) => Some(&s.selection),
        _ => None,
    };
    if let Some(select) = selection {
        let jobs = registry::jobs(select).inspect_err(|e| eprintln!("Task selection: {e}"))?;
        let names = jobs
            .iter()
            .map(|job| {
                if select.suite.is_some() {
                    format!("{batch}-{}", job.identity.id)
                } else {
                    batch.clone()
                }
            })
            .collect::<Vec<_>>();
        ensure!(
            label(&batch) && names.iter().all(|n| label(n)),
            "Invalid batch label"
        );
        // Refuse collisions anywhere in the suite before dispatching its first member.
        for name in &names {
            let root = home.join("benchmark-trajectories").join(name);
            ensure!(
                !root.try_exists()? || fs::read_dir(root)?.next().is_none(),
                "Use fresh batches"
            );
        }
        for (name, job) in names.into_iter().zip(jobs) {
            let archive = Archive::new(&home, name, &args.coder)?;
            lab::execute(&archive, &args.command, Some(&job))?;
        }
        return Ok(());
    }
    let archive = Archive::new(&home, batch, &args.coder)?;
    match args.command {
        Operation::Teardown => lab::execute(&archive, &Operation::Teardown, None)?,
        Operation::Run(_)
        | Operation::Lab(_)
        | Operation::Tasks { .. }
        | Operation::Pareto { .. } => {
            unreachable!("Handled before opening the archive")
        }
        Operation::Begin {
            policy,
            fixture_sha256,
        } => {
            let mut id = String::new();
            io::stdin().read_line(&mut id)?;
            archive.begin(&policy, id.trim(), fixture_sha256)?;
            println!("Registered");
        }
        Operation::Seal { policy, grade } => {
            archive.seal(&policy, grade)?;
            let (_, _, e) = archive.check(&policy)?;
            println!(
                "{}",
                json!({"sealed":true,"recorded":e.recorded(),"accounted":e.accounted()})
            );
            ensure!(e.recorded(), "Incomplete evidence");
        }
        Operation::Verify => ensure!(archive.report()?, "Incomplete batch"),
        Operation::Observe { batches } => {
            let mut all = vec![archive];
            for batch in batches {
                all.push(Archive::new(&home, batch, &args.coder)?);
            }
            for row in observe::compare(&all)? {
                println!("{row}");
            }
        }
    }
    Ok(())
}
fn main() -> std::process::ExitCode {
    if run().is_ok() {
        std::process::ExitCode::SUCCESS
    } else {
        eprintln!(
            "Trajectory operation failed or evidence incomplete. Existing attempts are retained; check the private batch locally."
        );
        std::process::ExitCode::FAILURE
    }
}

#[cfg(test)]
#[path = "trajectory/drill.rs"]
mod drill;
