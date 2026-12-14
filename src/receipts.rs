//! Bind each Lean observation to its Rust test and preserve the first write.

// Rust guideline compliant 2026-08-12

use serde::Serialize;
use std::{
    env,
    fs::File,
    io::{self, Write},
    path::Path,
    thread,
};

pub(crate) fn observe(name: &str, rows: &[impl Serialize]) {
    if let Some(dir) = env::var_os("CODER_TEST_RECEIPTS") {
        let plan = include_str!("../verification/rust-tests.txt");
        write(Path::new(&dir), plan, name, rows)
            .unwrap_or_else(|e| panic!("Cannot record {name} for Lean: {e}"));
    }
}

pub(crate) fn write(dir: &Path, plan: &str, name: &str, rows: &[impl Serialize]) -> io::Result<()> {
    // Libtest names the test thread with the same qualified name as --list.
    let current = thread::current();
    let owner = current.name().unwrap_or_default();
    let id = name.strip_suffix(".json").unwrap_or_default();
    let expected = format!("core {owner} {id}");
    if owner.is_empty()
        || id.is_empty()
        || !id.bytes().all(|b| b.is_ascii_alphabetic())
        || !plan.lines().any(|line| line == expected)
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("test {owner:?} does not own {name:?} in the Lean plan"),
        ));
    }
    let bytes = serde_json::to_vec(rows)?;
    File::create_new(dir.join(name))?.write_all(&bytes)
}
