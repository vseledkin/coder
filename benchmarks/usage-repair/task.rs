//! Shared usage-repair fixture, candidate validation and independent scoring.

// Rust guideline compliant 2026-08-12

use anyhow::{Context, Result, ensure};
use sha2::{Digest, Sha256};
use std::{
    fs,
    path::Path,
    process::{Command, Stdio},
};

pub(crate) const PROMPT: &str = include_str!("prompt.txt");
pub(crate) const PROBE: &str = include_str!("probe.rs");
const FILES: &[(&str, &str)] = &[
    ("Cargo.toml", include_str!("reference/Cargo.toml")),
    ("Cargo.lock", include_str!("reference/Cargo.lock")),
    (
        "tests/accounting.rs",
        include_str!("reference/tests/accounting.rs"),
    ),
    (
        "tests/integration.rs",
        include_str!("reference/tests/integration.rs"),
    ),
    ("src/lib.rs", include_str!("reference/src/lib.rs")),
    (
        "src/partition.rs",
        include_str!("reference/src/partition.rs"),
    ),
    ("src/pricing.rs", include_str!("reference/src/pricing.rs")),
    ("src/ledger.rs", include_str!("reference/src/ledger.rs")),
    ("src/report.rs", include_str!("reference/src/report.rs")),
];

// The first five probes each isolate one of these mutations, in order.
pub(crate) const DEFECTS: &[(&str, &str, &str)] = &[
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
pub(crate) const EXPECTED: &[&[u64]] = &[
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

pub(crate) type Workspace = Vec<(&'static str, String)>;

pub(crate) fn fixture(defects: &[(&str, &str, &str)]) -> Result<Workspace> {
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

pub(crate) fn fingerprint(files: &Workspace) -> String {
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

pub(crate) fn write(root: &Path, files: &Workspace) -> Result<()> {
    for dir in ["src", "tests"] {
        fs::create_dir(root.join(dir))?;
    }
    for (name, source) in files {
        fs::write(root.join(name), source)?;
    }
    Ok(())
}

pub(crate) fn candidate(root: &Path) -> Result<Workspace> {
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
        let meta = path.symlink_metadata()?;
        ensure!(
            meta.is_file() && meta.len() <= 1024 * 1024,
            "Expected plain file"
        );
        let text = fs::read_to_string(path)?;
        ensure!(
            name.starts_with("src/") || text == *source,
            "Modified protected fixture file"
        );
        *source = text;
    }
    Ok(files)
}

pub(crate) struct Score {
    pub(crate) public: bool,
    pub(crate) rows: Vec<Vec<u64>>,
}

impl Score {
    pub(crate) fn matches(&self) -> Vec<bool> {
        self.rows
            .iter()
            .zip(EXPECTED)
            .map(|(v, w)| v == w)
            .collect()
    }
    pub(crate) fn passed(&self) -> bool {
        self.public && self.rows == EXPECTED
    }
}

pub(crate) fn local(root: &Path) -> Command {
    let mut cmd = Command::new(env!("CARGO"));
    cmd.current_dir(root)
        .env_clear()
        .env("HOME", root)
        .env("RUSTC", Path::new(env!("CARGO")).with_file_name("rustc"))
        .env("PATH", std::env::var_os("PATH").unwrap_or_default());
    cmd
}

pub(crate) fn grade_at(
    files: &Workspace,
    command: impl Fn(&Path) -> Command,
    parent: &Path,
) -> Result<Score> {
    let dir = tempfile::tempdir_in(parent)?;
    let root = dir.path();
    write(root, files)?;
    fs::create_dir(root.join("examples"))?;
    fs::write(root.join("examples/probe.rs"), PROBE)?;
    let cargo = |args: &[&str]| {
        command(root)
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
