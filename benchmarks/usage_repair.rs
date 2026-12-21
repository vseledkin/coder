//! Prepare, calibrate and grade a reproducible Rust usage-accounting repair.
//!
//! Grade executes candidate Rust. Use an isolated, disposable grader without
//! credentials or sensitive mounts; a fresh build directory is not a sandbox.

// Rust guideline compliant 2026-08-12
use anyhow::{Result, ensure};
use clap::{Parser, Subcommand};
use serde_json::json;
use std::{fs, os::unix::fs::DirBuilderExt, path::PathBuf, process::ExitCode};

#[path = "usage-repair/task.rs"]
mod task;
use task::{DEFECTS, EXPECTED, PROMPT, candidate, fingerprint, fixture, write};

fn score(files: &task::Workspace) -> Result<task::Score> {
    task::grade_at(files, task::local, &std::env::temp_dir())
}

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
