//! Keep session reads and journal appends inside the selected directory.

// Rust guideline compliant 2026-08-12

use crate::auth::Store;
use nix::{
    fcntl::{OFlag, open, openat},
    sys::stat::Mode,
};
use std::{
    fs::File,
    io::{self, Read},
    os::unix::fs::MetadataExt,
    path::{Component, Path},
};

pub(crate) const JOURNAL: &str = "log/journal.jsonl";

/// Resolve each component relative to the previous open directory. A check
/// during selection alone cannot protect an idle session from replacements.
fn access(dir: &Store, name: &str, append: bool) -> io::Result<File> {
    let base = OFlag::O_CLOEXEC | OFlag::O_NOFOLLOW | OFlag::O_NONBLOCK;
    let directory = base | OFlag::O_DIRECTORY | OFlag::O_RDONLY;
    let mut parent = open(&dir.0, directory, Mode::empty())?;
    let mut components = Path::new(name).components().peekable();
    while let Some(Component::Normal(part)) = components.next() {
        if components.peek().is_some() {
            parent = openat(&parent, part, directory, Mode::empty())?;
            continue;
        }
        let flags = if append {
            OFlag::O_WRONLY | OFlag::O_APPEND | OFlag::O_CREAT
        } else {
            OFlag::O_RDONLY
        };
        let file = File::from(openat(
            parent,
            part,
            base | flags,
            Mode::S_IRUSR | Mode::S_IWUSR,
        )?);
        let meta = file.metadata()?;
        if !meta.is_file() || (append && meta.nlink() != 1) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("Expected a private regular session file at {name}"),
            ));
        }
        return Ok(file);
    }
    Err(io::ErrorKind::InvalidInput.into())
}

pub(crate) fn append(dir: &Store, name: &str) -> io::Result<File> {
    access(dir, name, true)
}

pub(crate) fn reader(dir: &Store, name: &str) -> io::Result<File> {
    access(dir, name, false)
}

pub(crate) fn read(dir: &Store, name: &str) -> io::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    reader(dir, name)?.read_to_end(&mut bytes)?;
    Ok(bytes)
}

pub(crate) fn text(dir: &Store, name: &str) -> io::Result<String> {
    io::read_to_string(reader(dir, name)?)
}
