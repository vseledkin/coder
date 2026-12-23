//! On-demand local index of Coder session metadata.

// Rust guideline compliant 2026-08-12

use rustix::fs::{CWD, Dir, Mode, OFlags, openat};
use serde::Deserialize;
use std::{
    fs::File,
    io::{self, Read},
    os::{fd::OwnedFd, unix::fs::MetadataExt},
    path::Path,
};

// Bound both the viewer's result set and each untrusted metadata read.
const MAX_ENTRIES: usize = 100;
const MAX_BYTES: u64 = 65_536;
const READ: OFlags = OFlags::RDONLY
    .union(OFlags::CLOEXEC)
    .union(OFlags::NOFOLLOW)
    .union(OFlags::NONBLOCK);
const DIRECTORY: OFlags = READ.union(OFlags::DIRECTORY);

/// Only the fields the local viewer can display.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq)]
pub(crate) struct Entry {
    pub id: String,
    /// Milliseconds since the Unix epoch.
    pub updated: i64,
    #[serde(default)]
    pub interactive: bool,
    #[serde(default)]
    pub agent: bool,
}

/// List the newest local sessions, breaking timestamp ties by descending ID.
///
/// Missing storage yields an empty list. Skip unreadable or invalid sessions.
///
/// # Errors
/// Returns an error if existing storage cannot be opened or enumerated.
pub(crate) fn scan(home: &Path) -> io::Result<Vec<Entry>> {
    // A trailing slash would make the final component bypass NOFOLLOW.
    let home = home.components().as_path();
    let sessions = match openat(CWD, home, DIRECTORY, Mode::empty())
        .and_then(|root| openat(root, "sessions", DIRECTORY, Mode::empty()))
    {
        Ok(dir) => dir,
        Err(rustix::io::Errno::NOENT) => return Ok(Vec::new()),
        Err(error) => return Err(error.into()),
    };

    let mut newest: Vec<Entry> = Vec::with_capacity(MAX_ENTRIES + 1);
    let mut text = String::with_capacity(MAX_BYTES as usize + 1);
    for item in Dir::read_from(&sessions)? {
        let item = item?;
        let Ok(id) = item.file_name().to_str() else {
            continue;
        };
        if !session_id(id) {
            continue;
        }
        let Some(entry) = read_entry(&sessions, id, &mut text) else {
            continue;
        };
        // Keep only the best rows seen so far, regardless of directory order.
        let index =
            newest.partition_point(|row| (row.updated, &row.id) > (entry.updated, &entry.id));
        if index < MAX_ENTRIES {
            newest.insert(index, entry);
            newest.truncate(MAX_ENTRIES);
        }
    }
    Ok(newest)
}

// Match YYYYMMDD-HHMMSS-xxxxxx by shape, not by calendar validity.
fn session_id(id: &str) -> bool {
    let Some((date, rest)) = id.split_once('-') else {
        return false;
    };
    let Some((time, suffix)) = rest.split_once('-') else {
        return false;
    };
    date.len() == 8
        && time.len() == 6
        && suffix.len() == 6
        && date.bytes().chain(time.bytes()).all(|b| b.is_ascii_digit())
        && suffix
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn read_entry(sessions: &OwnedFd, id: &str, text: &mut String) -> Option<Entry> {
    let dir = openat(sessions, id, DIRECTORY, Mode::empty()).ok()?;
    let file = File::from(openat(dir, "session.json", READ, Mode::empty()).ok()?);
    let meta = file.metadata().ok()?;
    if !meta.is_file() || meta.nlink() != 1 || meta.len() > MAX_BYTES {
        return None;
    }

    // Check the read too: the file can grow after the descriptor stat.
    text.clear();
    let bytes = file.take(MAX_BYTES + 1).read_to_string(text).ok()?;
    // Serde also accepts positional arrays for structs. Require a JSON object.
    if bytes > MAX_BYTES as usize || !text.trim_start().starts_with('{') {
        return None;
    }
    let entry: Entry = serde_json::from_str(text).ok()?;
    (entry.id == id && entry.updated >= 0).then_some(entry)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{fs, os::unix::fs::symlink, path::PathBuf, process::Command};
    use tempfile::tempdir;

    const ID: &str = "20261223-010203-abcdef";

    fn metadata(home: &Path, id: &str) -> PathBuf {
        let dir = home.join("sessions").join(id);
        fs::create_dir_all(&dir).unwrap();
        dir.join("session.json")
    }

    #[test]
    fn recognizes_only_coder_id_shapes() {
        assert!(session_id("99999999-999999-0a1b2f"));
        for id in [
            "2026122-010203-abcdef",
            "20261223-01020-abcdef",
            "20261223-010203-abcde",
            "20261223-010203-abcdef0",
            "20261223_010203-abcdef",
            "20261223-010203_abcdef",
            "2026122a-010203-abcdef",
            "20261223-01020a-abcdef",
            "20261223-010203-abcdeF",
            "20261223-010203-abcdeg",
        ] {
            assert!(!session_id(id), "{id}");
        }
    }

    #[test]
    fn missing_storage_is_empty_and_only_session_metadata_counts() {
        let home = tempdir().unwrap();
        let home = home.path();
        assert!(scan(home).unwrap().is_empty());
        assert!(!home.join("sessions").exists());
        let path = metadata(home, ID);
        let data = format!(r#"{{"id":"{ID}","updated":0,"title":"ignored","cwd":"ignored"}}"#);
        fs::write(path.with_file_name("config.json"), &data).unwrap();
        fs::write(metadata(home, "other"), r#"{"id":"other","updated":1}"#).unwrap();
        assert!(scan(home).unwrap().is_empty());
        fs::write(path, data).unwrap();
        assert_eq!(
            scan(home).unwrap(),
            [Entry {
                id: ID.into(),
                updated: 0,
                interactive: false,
                agent: false,
            }]
        );
    }

    #[test]
    fn malformed_metadata_is_skipped_without_losing_valid_neighbors() {
        let home = tempdir().unwrap();
        let path = metadata(home.path(), ID);
        fs::write(
            path,
            format!(
                r#"{{"id":"{ID}","updated":9223372036854775807,"interactive":true,"agent":true}}"#
            ),
        )
        .unwrap();
        for (i, fields) in [
            "",
            r#", "updated":-1"#,
            r#", "updated":1.5"#,
            r#", "updated":9223372036854775808"#,
            r#", "updated":"1""#,
            r#", "updated":1, "updated":2"#,
            r#", "updated":1, "interactive":null"#,
            r#", "updated":1, "agent":1"#,
        ]
        .iter()
        .enumerate()
        {
            let id = format!("20261223-010203-{i:06x}");
            let data = format!(r#"{{"id":"{id}"{fields}}}"#);
            fs::write(metadata(home.path(), &id), data).unwrap();
        }
        let other = "20261223-010203-ffffff";
        let path = metadata(home.path(), other);
        for data in [
            "{".into(),
            r#"{"updated":1}"#.into(),
            format!(r#"{{"id":"{ID}","updated":1}}"#),
            format!(r#"["{other}",1,true,true]"#),
        ] {
            fs::write(&path, data).unwrap();
            assert_eq!(
                scan(home.path()).unwrap(),
                [Entry {
                    id: ID.into(),
                    updated: i64::MAX,
                    interactive: true,
                    agent: true,
                }]
            );
        }
    }

    #[test]
    fn accepts_exact_byte_limit_but_not_one_more() {
        let home = tempdir().unwrap();
        let path = metadata(home.path(), ID);
        let mut data = format!(r#"{{"id":"{ID}","updated":0}}"#).into_bytes();
        data.resize(65_536, b' ');
        fs::write(&path, &data).unwrap();
        assert_eq!(scan(home.path()).unwrap().len(), 1);
        data.push(b' ');
        fs::write(path, data).unwrap();
        assert!(scan(home.path()).unwrap().is_empty());
    }

    #[test]
    fn rejects_linked_directories_and_nonprivate_or_special_files() {
        let home = tempdir().unwrap();
        let home = home.path();
        let sessions = home.join("sessions");
        let outside = home.join("outside");
        let source = metadata(&outside, ID);
        fs::write(&source, format!(r#"{{"id":"{ID}","updated":1}}"#)).unwrap();
        symlink(outside.join("sessions"), &sessions).unwrap();
        assert!(scan(home).is_err());
        fs::remove_file(&sessions).unwrap();
        fs::create_dir(&sessions).unwrap();
        symlink(source.parent().unwrap(), sessions.join(ID)).unwrap();
        assert!(scan(home).unwrap().is_empty());
        fs::remove_file(sessions.join(ID)).unwrap();

        let path = metadata(home, ID);
        symlink(&source, &path).unwrap();
        assert!(scan(home).unwrap().is_empty());
        fs::remove_file(&path).unwrap();
        fs::hard_link(&source, &path).unwrap();
        assert!(scan(home).unwrap().is_empty());
        fs::remove_file(&path).unwrap();
        fs::create_dir(&path).unwrap();
        assert!(scan(home).unwrap().is_empty());
        fs::remove_dir(&path).unwrap();
        assert!(
            Command::new("/usr/bin/mkfifo")
                .arg(path)
                .status()
                .unwrap()
                .success()
        );
        assert!(scan(home).unwrap().is_empty());
    }

    #[test]
    fn keeps_newest_hundred_with_descending_full_id_ties() {
        let home = tempdir().unwrap();
        for i in 0..105 {
            let id = format!("20261223-010203-{i:06x}");
            let updated = if i == 0 { 2 } else { 1 };
            let data = format!(r#"{{"id":"{id}","updated":{updated}}}"#);
            fs::write(metadata(home.path(), &id), data).unwrap();
        }
        let id = "20261224-000000-000000";
        fs::write(
            metadata(home.path(), id),
            format!(r#"{{"id":"{id}","updated":1}}"#),
        )
        .unwrap();
        let rows = scan(home.path()).unwrap();
        assert_eq!(rows.len(), 100);
        assert_eq!(rows[0].id, "20261223-010203-000000");
        assert_eq!(rows[1].id, id);
        for (row, i) in rows[2..].iter().zip((7..105).rev()) {
            assert_eq!(row.id, format!("20261223-010203-{i:06x}"));
        }
    }
}
