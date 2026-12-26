//! Browses local folders and binds phone selections to confirmed filesystem identities.

// Rust guideline compliant 2026-08-12

use std::collections::VecDeque;
use std::fs;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, ensure};
use nix::fcntl::OFlag;
use nix::sys::stat::{Mode, mkdirat};
use nix::unistd::{AccessFlags, access};
use serde_json::{Value, json};
use uuid::Uuid;

// Keep recent confirmations across navigation without retaining an unbounded history.
const MAX_HANDLES: usize = 128;
// Bound the sorted snapshot even for directories with millions of short names.
const MAX_NAMES: usize = 100_000;
// Limit phone rendering work and reserve space in the 64 KiB frame for the
// envelope, handle, offsets, and two escaped 4 KiB paths (current and parent).
const PAGE_ROWS: usize = 64;
const PAGE_BYTES: usize = 46 * 1024;
const MAX_PATH: usize = 4096;

pub(super) struct Browser {
    launch: PathBuf,
    handles: VecDeque<(String, Folder)>,
    listing: Option<Listing>,
}

struct Listing {
    folder: Folder,
    hidden: bool,
    names: Vec<String>,
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct Folder {
    pub(super) path: PathBuf,
    pub(super) dev: u64,
    pub(super) ino: u64,
}

impl Browser {
    pub(super) fn new(launch: PathBuf) -> Self {
        Self {
            launch,
            handles: VecDeque::new(),
            listing: None,
        }
    }

    /// Returns the canonical selection and optionally a page of navigation targets.
    ///
    /// # Errors
    /// Rejects malformed requests and unsafe, inaccessible, changed, or oversized listings.
    pub(super) fn browse(&mut self, body: &Value, list: bool) -> Result<Value> {
        let body = body.as_object().context("Expected a directory request")?;
        let path = match body.get("path") {
            None => self.launch.clone(),
            Some(value) => requested_path(value.as_str().context("Invalid path")?)?,
        };
        let folder = resolve(&path)?;
        self.describe(folder, body, list)
    }

    /// Creates a private child in the confirmed parent and opens its first page.
    ///
    /// # Errors
    /// Rejects malformed names, stale handles, collisions, and inaccessible folders.
    pub(super) fn create(&mut self, body: &Value) -> Result<Value> {
        let name = body["name"].as_str().context("Expected folder name")?;
        ensure!(
            !matches!(name, "" | "." | "..")
                && name.trim() == name
                && !name.contains('/')
                && name.len() <= 255
                && safe_text(name),
            "Invalid folder name"
        );
        ensure!(
            body.as_object().is_some_and(|obj| obj
                .keys()
                .all(|k| matches!(k.as_str(), "name" | "handle" | "hidden")))
                && body.get("hidden").is_none_or(Value::is_boolean),
            "Invalid folder request"
        );
        let parent = self.select(super::field(body, "handle")?)?;
        let path = parent.path.join(name);
        ensure!(path.as_os_str().len() < MAX_PATH, "Folder path too long");
        // Pin the checked parent through the mutation. Never follow or replace a
        // preexisting child, including a dangling symlink.
        let dir = fs::File::from(nix::fcntl::open(&parent.path, DIRECTORY, Mode::empty())?);
        parent.check_file(&dir)?;
        mkdirat(&dir, name, Mode::S_IRWXU)?;
        let child = fs::File::from(nix::fcntl::openat(&dir, name, DIRECTORY, Mode::empty())?);
        parent.verify()?;
        let folder = resolve(&path)?;
        ensure!(folder.path.parent() == Some(&parent.path), "Folder moved");
        folder.check_file(&child)?;
        self.describe(folder, body.as_object().context("Invalid request")?, true)
    }

    fn describe(
        &mut self,
        folder: Folder,
        body: &serde_json::Map<String, Value>,
        list: bool,
    ) -> Result<Value> {
        let handle = Uuid::new_v4().to_string();
        let mut reply = json!({
            "handle": handle,
            "path": folder.path,
            "parent": folder.path.parent(),
        });
        if list {
            let hidden = body
                .get("hidden")
                .map_or(Some(false), Value::as_bool)
                .context("Invalid hidden flag")?;
            let offset = body
                .get("offset")
                .map_or(Some(0), Value::as_u64)
                .context("Invalid directory offset")?;
            let offset = usize::try_from(offset).context("Invalid directory offset")?;
            // A new first page refreshes the snapshot. Continuations use the same
            // ordering even if the host creates or removes entries between calls.
            let listing = match &self.listing {
                Some(current)
                    if offset != 0 && current.folder == folder && current.hidden == hidden =>
                {
                    current
                }
                _ => self.listing.insert(Listing::read(&folder, hidden)?),
            };
            let (entries, next) = listing.page(offset)?;
            reply["entries"] = Value::Array(entries);
            reply["next"] = json!(next);
            folder.verify()?;
        }
        if self.handles.len() == MAX_HANDLES {
            self.handles.pop_front();
        }
        self.handles.push_back((handle, folder));
        Ok(reply)
    }

    /// Revalidates the displayed target without following the original alias again.
    ///
    /// # Errors
    /// Rejects unknown handles and changed or inaccessible targets.
    pub(super) fn select(&self, handle: &str) -> Result<Folder> {
        let (_, folder) = self
            .handles
            .iter()
            .find(|(key, _)| key == handle)
            .context("Unknown directory handle")?;
        folder.verify()?;
        Ok(folder.clone())
    }
}

fn safe_text(text: &str) -> bool {
    text.len() <= MAX_PATH && !text.chars().any(|c| {
        c.is_control() || matches!(c, '\u{061c}' | '\u{200e}' | '\u{200f}' | '\u{2028}'..='\u{202e}' | '\u{2066}'..='\u{2069}')
    })
}

fn requested_path(text: &str) -> Result<PathBuf> {
    ensure!(safe_text(text), "Invalid directory path");
    if text == "~" || text.starts_with("~/") {
        let home = std::env::home_dir().context("Home directory unavailable")?;
        return Ok(home.join(text[1..].trim_start_matches('/')));
    }
    Ok(PathBuf::from(text))
}

fn accessible(path: &Path) -> bool {
    access(path, AccessFlags::R_OK | AccessFlags::X_OK).is_ok()
}

fn resolve(path: &Path) -> Result<Folder> {
    ensure!(
        path.is_absolute() && path.to_str().is_some_and(safe_text),
        "Expected an absolute directory path"
    );
    let path = path.canonicalize().context("Directory unavailable")?;
    ensure!(
        path.to_str().is_some_and(safe_text),
        "Unsafe directory path"
    );
    let metadata = path.symlink_metadata().context("Directory unavailable")?;
    ensure!(
        metadata.is_dir() && accessible(&path),
        "Directory inaccessible"
    );
    Ok(Folder {
        path,
        dev: metadata.dev(),
        ino: metadata.ino(),
    })
}

const DIRECTORY: OFlag = OFlag::O_DIRECTORY
    .union(OFlag::O_NOFOLLOW)
    .union(OFlag::O_CLOEXEC);

impl Folder {
    fn check_file(&self, file: &fs::File) -> Result<()> {
        let meta = file.metadata()?;
        ensure!(
            (meta.dev(), meta.ino()) == (self.dev, self.ino),
            "Folder changed"
        );
        Ok(())
    }

    /// Checks the confirmed path, access, device, and inode immediately before dispatch.
    ///
    /// # Errors
    /// Rejects replaced, redirected, or inaccessible directories.
    pub(super) fn verify(&self) -> Result<()> {
        ensure!(
            resolve(&self.path)? == *self,
            "Directory changed; select it again"
        );
        Ok(())
    }

    /// Detects overlapping trees and sibling folders in the same Git worktree.
    pub(super) fn conflicts(&self, other: &Self) -> bool {
        if self.path.starts_with(&other.path)
            || other.path.starts_with(&self.path)
            || (self.dev, self.ino) == (other.dev, other.ino)
        {
            return true;
        }
        // Canonicalization resolves symlinks, but not bind mounts. Compare
        // ancestor identities as well as the nearest worktree roots.
        let left = ancestry(&self.path, other);
        let right = ancestry(&other.path, self);
        match (left, right) {
            (Ok(a), Ok(b)) => a.is_some() && a == b,
            _ => true, // Overlap or an incomplete filesystem check.
        }
    }
}

fn ancestry(path: &Path, other: &Folder) -> Result<Option<(u64, u64)>> {
    let mut worktree = None;
    for dir in path.ancestors() {
        let metadata = dir.metadata()?;
        let identity = (metadata.dev(), metadata.ino());
        ensure!(
            identity != (other.dev, other.ino),
            "Overlapping directories"
        );
        // Linked worktrees use a .git file rather than a directory. Never read it.
        if worktree.is_none() && dir.join(".git").try_exists()? {
            worktree = Some(identity);
        }
    }
    Ok(worktree)
}

impl Listing {
    fn read(folder: &Folder, hidden: bool) -> Result<Self> {
        let mut names = Vec::new();
        for entry in fs::read_dir(&folder.path).context("Cannot list directory")? {
            let entry = entry.context("Cannot list directory")?;
            let Ok(name) = entry.file_name().into_string() else {
                continue;
            };
            if (!hidden && name.starts_with('.')) || !safe_text(&name) {
                continue;
            }
            // Rows are navigation paths only. Opening a symlink returns its
            // canonical destination for confirmation before a handle can be used.
            let path = entry.path();
            if path.as_os_str().len() <= MAX_PATH && path.is_dir() && accessible(&path) {
                ensure!(
                    names.len() < MAX_NAMES,
                    "Too many folders to list; enter a path instead"
                );
                names.push(name);
            }
        }
        names.sort_unstable();
        Ok(Self {
            folder: folder.clone(),
            hidden,
            names,
        })
    }

    fn page(&self, offset: usize) -> Result<(Vec<Value>, Option<usize>)> {
        let mut entries = Vec::new();
        let mut bytes = 0;
        for name in self.names.iter().skip(offset).take(PAGE_ROWS) {
            let row = json!({"name": name, "path": self.folder.path.join(name)});
            bytes += serde_json::to_vec(&row)?.len() + 1; // Include the array separator.
            if bytes > PAGE_BYTES {
                break;
            }
            entries.push(row);
        }
        let end = offset + entries.len();
        Ok((entries, (end < self.names.len()).then_some(end)))
    }
}
