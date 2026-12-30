//! Shared Rust repair fixtures, candidate validation and independent scoring.

// Rust guideline compliant 2026-08-12

use anyhow::{Context, Result, ensure};
use sha2::{Digest, Sha256};
use std::{
    fs,
    path::Path,
    process::{Command, Stdio},
};

#[path = "001-usage-repair/task.rs"]
mod usage;
pub(crate) use usage::USAGE;

pub(crate) type Mutation = (&'static str, &'static str, &'static str);
pub(crate) struct Milestone {
    pub(crate) prompt: &'static str,
    pub(crate) test: &'static str,
    pub(crate) mutation: Option<usize>,
}
pub(crate) struct Driver {
    pub(crate) earlier: &'static [Milestone],
    pub(crate) prompt: &'static str,
    pub(crate) probe: &'static str,
    pub(crate) files: &'static [(&'static str, &'static str)],
    pub(crate) defects: &'static [Mutation],
    pub(crate) expected: &'static [&'static [u64]],
}
pub(crate) type Workspace = Vec<(&'static str, String)>;

impl Driver {
    pub(crate) fn prompts(&self) -> impl Iterator<Item = &'static str> + '_ {
        self.earlier
            .iter()
            .map(|m| m.prompt)
            .chain(std::iter::once(self.prompt))
    }

    pub(crate) fn reference(&self, index: usize) -> Result<Workspace> {
        let edits = match self.earlier.get(index).and_then(|stage| stage.mutation) {
            Some(i) => {
                std::slice::from_ref(self.defects.get(i).context("Unknown milestone mutation")?)
            }
            None => &[],
        };
        self.fixture(edits)
    }

    pub(crate) fn checkpoint(
        &self,
        index: usize,
        files: &Workspace,
        command: impl Fn(&Path) -> Command,
        parent: &Path,
    ) -> Result<bool> {
        let stage = self.earlier.get(index).context("Unknown milestone")?;
        let dir = tempfile::tempdir_in(parent)?;
        let root = dir.path();
        write(root, files)?;
        fs::write(root.join("tests/checkpoint.rs"), stage.test)?;
        let status = command(root)
            .args(["test", "--quiet", "--frozen", "--test", "checkpoint"])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()?;
        ensure!(
            matches!(status.code(), Some(0 | 101)),
            "Checkpoint grader unavailable"
        );
        Ok(status.success())
    }

    pub(crate) fn fixture(&self, defects: &[Mutation]) -> Result<Workspace> {
        let mut files: Workspace = self
            .files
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

    pub(crate) fn fingerprint(&self, files: &Workspace) -> String {
        let mut hash = Sha256::new();
        for stage in self.earlier {
            for field in [stage.prompt, stage.test] {
                hash.update((field.len() as u64).to_be_bytes());
                hash.update(field);
            }
            hash.update((stage.mutation.map_or(0, |i| i + 1) as u64).to_be_bytes());
        }
        for field in [self.prompt, self.probe]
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

impl Driver {
    pub(crate) fn candidate(&self, root: &Path) -> Result<Workspace> {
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
                        || self.files.iter().any(|(p, _)| name == Path::new(p)),
                    "Unexpected workspace file"
                );
            }
        }
        let mut files = self.fixture(&[])?;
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
}

pub(crate) struct Score {
    expected: &'static [&'static [u64]],
    pub(crate) public: bool,
    pub(crate) rows: Vec<Vec<u64>>,
}

impl Score {
    pub(crate) fn matches(&self) -> Vec<bool> {
        self.rows
            .iter()
            .zip(self.expected)
            .map(|(v, w)| v == w)
            .collect()
    }
    pub(crate) fn passed(&self) -> bool {
        self.public && self.rows == self.expected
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

impl Driver {
    pub(crate) fn grade_at(
        &self,
        files: &Workspace,
        command: impl Fn(&Path) -> Command,
        parent: &Path,
    ) -> Result<Score> {
        let dir = tempfile::tempdir_in(parent)?;
        let root = dir.path();
        write(root, files)?;
        fs::create_dir(root.join("examples"))?;
        fs::write(root.join("examples/probe.rs"), self.probe)?;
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
        ensure!(rows.len() == self.expected.len(), "Incomplete probe");
        let public = cargo(&["test", "--tests"])?.status.success();
        Ok(Score {
            public,
            rows,
            expected: self.expected,
        })
    }

    /// Verify the reference, the broken starter and every isolated mutation offline.
    pub(crate) fn calibrate(&self) -> Result<Score> {
        ensure!(
            self.prompts().all(|prompt| !prompt.trim().is_empty()),
            "Empty prompt"
        );
        // Concurrent calibration reserves one slot per trusted fixture.
        // Bound each after env_clear without inheriting a cache or changing
        // candidate grading. Each fixture still builds in a fresh directory.
        let calibration = |root: &Path| {
            let mut cmd = local(root);
            cmd.env("CARGO_BUILD_JOBS", "1")
                .env("RUST_TEST_THREADS", "1");
            cmd
        };
        let score = |files: &Workspace| self.grade_at(files, calibration, &std::env::temp_dir());
        for (i, stage) in self.earlier.iter().enumerate() {
            ensure!(
                !stage.prompt.trim().is_empty() && !stage.test.trim().is_empty(),
                "Empty milestone"
            );
            let check =
                |files: &Workspace| self.checkpoint(i, files, calibration, &std::env::temp_dir());
            ensure!(check(&self.reference(i)?)?, "Milestone reference failed");
            if stage.mutation.is_some() {
                ensure!(
                    !check(&self.fixture(&[])?)?,
                    "Obsolete milestone accepted final-only solution"
                );
            }
        }
        let reference = score(&self.fixture(&[])?)?;
        ensure!(reference.passed(), "Reference failed");
        let n = self.defects.len();
        ensure!(
            n > 0 && n <= self.expected.len(),
            "Invalid mutation coverage"
        );
        let broken = score(&self.fixture(self.defects)?)?;
        ensure!(
            !broken.public && broken.matches()[..n].iter().all(|v| !v),
            "Broken baseline not detected"
        );
        for (i, defect) in self.defects.iter().enumerate() {
            let mutant = score(&self.fixture(std::slice::from_ref(defect))?)?;
            ensure!(
                mutant.matches()[..n]
                    .iter()
                    .enumerate()
                    .all(|(j, pass)| *pass == (j != i)),
                "Defect {} not isolated",
                i + 1
            );
        }
        Ok(reference)
    }
}
