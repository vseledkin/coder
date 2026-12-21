//! Prepare, calibrate and grade a reproducible Rust usage-accounting repair.
//!
//! Grade executes candidate Rust. Use an isolated, disposable grader without
//! credentials or sensitive mounts; a fresh build directory is not a sandbox.

// Rust guideline compliant 2026-08-12

use anyhow::{Context, Result, ensure};
use clap::{Parser, Subcommand};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{
    fs,
    os::unix::fs::DirBuilderExt,
    path::{Path, PathBuf},
    process::{Command, ExitCode, Stdio},
};

#[derive(Parser)]
struct Args {
    #[command(subcommand)]
    operation: Operation,
}

#[derive(Subcommand)]
enum Operation {
    /// Check the reference, broken baseline and each individual defect offline.
    Check,
    /// Create a new workspace without the grader, reference or solutions.
    Prepare { directory: PathBuf },
    /// Execute a candidate in a fresh build tree. Requires external isolation.
    Grade { directory: PathBuf },
    /// Emit numeric observations for the independent Lean verifier.
    Receipt,
}

const PROMPT: &str = include_str!("usage-repair/prompt.txt");
const PROBE: &str = include_str!("usage-repair/probe.rs");
const FILES: &[(&str, &str)] = &[
    (
        "Cargo.toml",
        include_str!("usage-repair/reference/Cargo.toml"),
    ),
    (
        "Cargo.lock",
        include_str!("usage-repair/reference/Cargo.lock"),
    ),
    (
        "tests/accounting.rs",
        include_str!("usage-repair/reference/tests/accounting.rs"),
    ),
    (
        "tests/integration.rs",
        include_str!("usage-repair/reference/tests/integration.rs"),
    ),
    (
        "src/lib.rs",
        include_str!("usage-repair/reference/src/lib.rs"),
    ),
    (
        "src/partition.rs",
        include_str!("usage-repair/reference/src/partition.rs"),
    ),
    (
        "src/pricing.rs",
        include_str!("usage-repair/reference/src/pricing.rs"),
    ),
    (
        "src/ledger.rs",
        include_str!("usage-repair/reference/src/ledger.rs"),
    ),
    (
        "src/report.rs",
        include_str!("usage-repair/reference/src/report.rs"),
    ),
];

// The first five probes each isolate one of these mutations, in order.
const DEFECTS: &[(&str, &str, &str)] = &[
    ("src/partition.rs", "input.checked_sub(cached)?", "input"),
    (
        "src/partition.rs",
        "written.checked_sub(extended)?",
        "written",
    ),
    ("src/report.rs", "u.cached?", "u.cached.unwrap_or_default()"),
    ("src/pricing.rs", "input > 128", "input >= 128"),
    (
        "src/ledger.rs",
        "snapshot.covered;",
        "snapshot.covered.saturating_sub(1);",
    ),
];

// Independently checked against Coder.usageRepair in the conformance gate.
const EXPECTED: &[&[u64]] = &[
    &[46],
    &[85],
    &[],
    &[524],
    &[31],
    &[722],
    &[0],
    &[],
    &[],
    &[18],
    &[18],
    &[48],
    &[520],
    &[120],
];

type Workspace = Vec<(&'static str, String)>;

fn fixture(defects: &[(&str, &str, &str)]) -> Result<Workspace> {
    let mut files: Workspace = FILES
        .iter()
        .map(|&(path, s)| (path, s.to_owned()))
        .collect();
    for &(name, from, to) in defects {
        let (_, source) = files
            .iter_mut()
            .find(|(p, _)| *p == name)
            .context("Missing fixture file")?;
        ensure!(
            source.matches(from).count() == 1,
            "Regression no longer applies uniquely"
        );
        *source = source.replace(from, to);
    }
    Ok(files)
}

fn fingerprint(files: &Workspace) -> String {
    let mut hash = Sha256::new();
    for field in [PROMPT, PROBE]
        .into_iter()
        .chain(files.iter().flat_map(|(p, s)| [*p, s.as_str()]))
    {
        hash.update((field.len() as u64).to_be_bytes());
        hash.update(field);
    }
    use std::fmt::Write as _;
    let mut text = String::with_capacity(64);
    for byte in hash.finalize() {
        let _ = write!(text, "{byte:02x}");
    }
    text
}

fn write(root: &Path, files: &Workspace) -> Result<()> {
    for dir in ["src", "tests"] {
        fs::create_dir(root.join(dir))?;
    }
    for (name, source) in files {
        fs::write(root.join(name), source)?;
    }
    Ok(())
}

fn candidate(root: &Path) -> Result<Workspace> {
    for dir in ["", "src", "tests"] {
        let path = root.join(dir);
        ensure!(
            path.symlink_metadata()?.is_dir(),
            "Expected plain directory"
        );
        for entry in fs::read_dir(path)? {
            let entry = entry?;
            let name = Path::new(dir).join(entry.file_name());
            ensure!(
                matches!(name.to_str(), Some("src" | "tests" | "target" | ".git"))
                    || FILES.iter().any(|(p, _)| name == Path::new(p)),
                "Unexpected workspace file"
            );
        }
    }
    let mut files = fixture(&[])?;
    for (name, source) in &mut files {
        let path = root.join(*name);
        ensure!(path.symlink_metadata()?.is_file(), "Expected plain file");
        let text = fs::read_to_string(path)?;
        ensure!(
            name.starts_with("src/") || text == *source,
            "Modified protected fixture file"
        );
        *source = text;
    }
    Ok(files)
}

struct Score {
    public: bool,
    rows: Vec<Vec<u64>>,
}

impl Score {
    fn matches(&self) -> Vec<bool> {
        self.rows
            .iter()
            .zip(EXPECTED)
            .map(|(v, w)| v == w)
            .collect()
    }
    fn passed(&self) -> bool {
        self.public && self.rows == EXPECTED
    }
}

fn score(files: &Workspace) -> Result<Score> {
    let dir = tempfile::tempdir()?;
    let root = dir.path();
    write(root, files)?;
    fs::create_dir(root.join("examples"))?;
    fs::write(root.join("examples/probe.rs"), PROBE)?;
    let cargo = |args: &[&str]| {
        Command::new(env!("CARGO"))
            .current_dir(root)
            .env_clear()
            .env("HOME", root)
            .env("RUSTC", Path::new(env!("CARGO")).with_file_name("rustc"))
            .env("PATH", std::env::var_os("PATH").unwrap_or_default())
            .args(args)
            .args(["--quiet", "--frozen"])
            .stdin(Stdio::null())
            .stderr(Stdio::null())
            .output()
    };
    let probe = cargo(&["run", "--example", "probe"])?;
    ensure!(probe.status.success(), "Probe build or execution failed");
    let rows: Vec<Vec<u64>> = serde_json::from_slice(&probe.stdout)
        .ok()
        .context("Invalid probe response")?;
    ensure!(rows.len() == EXPECTED.len(), "Incomplete probe");
    let public = cargo(&["test", "--tests"])?.status.success();
    Ok(Score { public, rows })
}

fn run() -> Result<bool> {
    let broken = fixture(DEFECTS)?;
    let id = fingerprint(&broken);
    match Args::parse().operation {
        Operation::Prepare { directory } => {
            fs::DirBuilder::new().mode(0o700).create(&directory)?;
            write(&directory, &broken)?;
            println!(
                "{}",
                json!({"fixture_sha256":id,"prompt":PROMPT.trim_end()})
            );
        }
        Operation::Grade { directory } => {
            let files = candidate(&directory)?;
            let result = score(&files)?;
            println!(
                "{}",
                json!({"fixture_sha256":id,"candidate_sha256":fingerprint(&files),"passed":result.passed(),"public":result.public,"checks":result.matches()})
            );
            return Ok(result.passed());
        }
        operation @ (Operation::Check | Operation::Receipt) => {
            let reference = score(&fixture(&[])?)?;
            ensure!(
                reference.passed(),
                "Reference failed; inspect the numeric probe"
            );
            let baseline = score(&broken)?;
            ensure!(
                !baseline.public && baseline.matches()[..DEFECTS.len()].iter().all(|v| !v),
                "Broken baseline not detected"
            );
            for (i, defect) in DEFECTS.iter().enumerate() {
                let mutant = score(&fixture(std::slice::from_ref(defect))?)?;
                ensure!(
                    mutant.matches()[..DEFECTS.len()]
                        .iter()
                        .enumerate()
                        .all(|(j, pass)| *pass == (j != i)),
                    "Defect {} not isolated",
                    i + 1
                );
            }
            if matches!(operation, Operation::Receipt) {
                println!("{}", serde_json::to_string(&reference.rows)?);
            } else {
                println!(
                    "{}",
                    json!({"task":"usage-repair","fixture_sha256":id,"reference_passed":reference.passed(),"baseline_passed":baseline.passed(),"checks":EXPECTED.len(),"isolated_defects":DEFECTS.len()})
                );
            }
        }
    }
    Ok(true)
}

fn main() -> Result<ExitCode> {
    Ok(if run()? {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    })
}
