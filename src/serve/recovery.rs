//! Recover terminal phone receipts from the bound native session journal.

// Rust guideline compliant 2026-08-12

use super::{directory::Folder, ledger::Job};
use crate::{auth::Store, history::files};
use serde::{Deserialize, de::DeserializeOwned};
use std::{
    fs::File,
    io::{BufRead, BufReader, Read},
    os::unix::fs::MetadataExt,
};
use uuid::Uuid;

// Match the worker pipe's record budget. Never buffer a whole conversation.
const MAX_RECORD: u64 = 8 * 1024 * 1024;

/// Return only an unambiguous terminal receipt for this exact job spelling.
pub(super) fn completed(home: &Store, job: &Job) -> Option<(&'static str, String)> {
    recover(
        home,
        &job.session.folder,
        &job.session.id,
        &job.id,
        &job.text,
    )
}

fn private(home: &Store, name: &str) -> Option<File> {
    let file = files::reader(home, name).ok()?;
    let meta = file.metadata().ok()?;
    (meta.nlink() == 1 && meta.mode() & 0o022 == 0).then_some(file)
}

fn metadata<T: DeserializeOwned>(home: &Store, name: &str) -> Option<T> {
    let mut bytes = Vec::new();
    private(home, name)?
        .take(MAX_RECORD + 1)
        .read_to_end(&mut bytes)
        .ok()?;
    if bytes.len() as u64 > MAX_RECORD {
        return None;
    }
    object(&bytes)
}

// A derived struct also accepts a positional JSON array. Only named fields
// are evidence, and deriving Deserialize rejects duplicate evidence fields.
fn object<T: DeserializeOwned>(bytes: &[u8]) -> Option<T> {
    let text = std::str::from_utf8(bytes).ok()?;
    text.trim_start().starts_with('{').then_some(())?;
    serde_json::from_str(text).ok()
}

#[derive(Deserialize)]
struct Info {
    id: String,
    cwd: String,
}

#[derive(Deserialize)]
struct Config {
    workdir: String,
}

fn recover(
    home: &Store,
    folder: &Folder,
    session: &str,
    job: &str,
    prompt: &str,
) -> Option<(&'static str, String)> {
    if Uuid::parse_str(session).ok()?.to_string() != session {
        return None;
    }
    Uuid::parse_str(job).ok()?;
    let dir = home.sessions().ok()?.join(session);
    let identity = || {
        folder.verify().ok()?;
        let meta = dir.symlink_metadata().ok()?;
        meta.is_dir().then_some(())?;
        let key = format!(
            "{}:{}:{}:{}",
            folder.dev,
            folder.ino,
            meta.dev(),
            meta.ino()
        );
        let binding = private(home, &format!("phone-bindings/{session}"))?;
        let mut bytes = Vec::with_capacity(key.len() + 1);
        binding
            .take(key.len() as u64 + 1)
            .read_to_end(&mut bytes)
            .ok()?;
        (bytes == key.as_bytes()).then_some(key)
    };

    // Take the native writer's exclusive lock without creating missing state.
    // Open every component relative to home, including .state and log.
    let lock_path = format!("sessions/{session}/.state/session.lock");
    let lock = private(home, &lock_path)?;
    lock.try_lock().ok()?;
    let key = identity()?;
    let info: Info = metadata(home, &format!("sessions/{session}/session.json"))?;
    let config: Config = metadata(home, &format!("sessions/{session}/config.json"))?;
    let cwd = folder.path.to_str()?;
    if info.id != session || info.cwd != cwd || config.workdir != cwd {
        return None;
    }
    let path = format!("sessions/{session}/{}", files::JOURNAL);
    let journal = private(home, &path)?;
    let before = journal.metadata().ok()?;
    let receipt = scan(BufReader::new(journal), session, job, prompt)?;
    let after = private(home, &path)?.metadata().ok()?;
    let held = lock.metadata().ok()?;
    let current = private(home, &lock_path)?.metadata().ok()?;
    (identity()? == key
        && (held.dev(), held.ino()) == (current.dev(), current.ino())
        && (before.dev(), before.ino(), before.len()) == (after.dev(), after.ino(), after.len()))
        .then_some(receipt)
}

#[derive(Deserialize)]
struct Event {
    #[serde(rename = "type")]
    event: String,
    kind: String,
    time: i64,
    ts: f64,
    #[serde(rename = "turn")]
    _turn: u64,
    id: Option<String>,
    #[serde(default, deserialize_with = "job_tag")]
    job: Option<String>,
    text: Option<String>,
    status: Option<String>,
    summary: Option<String>,
}

// An omitted tag denotes a native event. Explicit null or empty tags are invalid.
fn job_tag<'de, D: serde::Deserializer<'de>>(input: D) -> Result<Option<String>, D::Error> {
    let tag = String::deserialize(input)?;
    Uuid::parse_str(&tag).map_err(serde::de::Error::custom)?;
    Ok(Some(tag))
}

fn scan(
    mut reader: impl BufRead,
    session: &str,
    job: &str,
    prompt: &str,
) -> Option<(&'static str, String)> {
    let mut line = Vec::new();
    let mut pending = None;
    let mut submitted = false;
    let mut receipt = None;
    loop {
        line.clear();
        if reader
            .by_ref()
            .take(MAX_RECORD)
            .read_until(b'\n', &mut line)
            .ok()?
            == 0
        {
            return receipt;
        }
        let row: Event = object(line.strip_suffix(b"\n")?)?;
        if row.event.is_empty() || row.kind.is_empty() || row.time != row.ts as i64 {
            return None;
        }
        // Session::log records both names. Do not let a tool or reasoning
        // event masquerade as a terminal event under either discriminator.
        let kind = match row.event.as_str() {
            "model_call" => "request_start",
            "usage" => "model_call",
            "tool_start" => "tool_call",
            "tool_end" => "tool_result",
            "context_edit" => "transcript_edit",
            "image_recovery" => "image_strip",
            "reasoning_recovery" => "reasoning_strip",
            "result" => "finish",
            "finish" => return None,
            other => other,
        };
        if row.kind != kind {
            return None;
        }
        match row.event.as_str() {
            "phone_job" => {
                let tag = row.job?;
                if pending.is_some() || tag == job && receipt.is_some() {
                    return None;
                }
                pending = Some(tag);
            }
            "result" => {
                if pending.take() != row.job {
                    return None;
                }
                let status = row.status?;
                let summary = row.summary?;
                if row.job.as_deref() == Some(job) {
                    receipt = Some(match status.as_str() {
                        "done" => ("done", summary),
                        "interrupted" => ("stopped", String::new()),
                        "error"
                        | "context_full"
                        | "stopped_max_turns"
                        | "stopped_max_cost"
                        | "stopped_usage_limit"
                        | "stopped_refusal" => ("failed", String::new()),
                        _ => return None,
                    });
                }
            }
            _ if row.job.is_some() => return None,
            "session" => {
                // A previous worker may have died before recording a result.
                // Never pair its marker with a result from the next opening.
                if row.id.as_deref()? != session || pending.take().as_deref() == Some(job) {
                    return None;
                }
            }
            "user" if pending.as_deref() == Some(job) => {
                if submitted || row.text.as_deref()? != prompt {
                    return None;
                }
                submitted = true;
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Folder, Store, recover, scan};
    use serde_json::{Value, json};
    use std::{
        fs,
        os::unix::fs::{MetadataExt, PermissionsExt, symlink},
    };

    const SESSION: &str = "12345678-1234-4234-8234-123456789abc";
    const JOB: &str = "ABCDEF01-1234-4234-8234-123456789abc";

    fn line(mut row: Value) -> String {
        row["turn"] = json!(1);
        row["time"] = json!(2);
        row["ts"] = json!(2.5);
        format!("{row}\n")
    }

    fn marker() -> String {
        line(json!({"type":"phone_job","kind":"phone_job","job":JOB}))
    }

    fn result(status: &str) -> String {
        line(json!({"type":"result","kind":"finish","job":JOB,"status":status,"summary":"answer"}))
    }

    fn read(data: &str) -> Option<(&'static str, String)> {
        scan(data.as_bytes(), SESSION, JOB, "prompt")
    }

    #[test]
    fn exposes_only_the_successful_result_summary() {
        let mut data = marker();
        data += &line(json!({"type":"user","kind":"user","text":"prompt"}));
        data += &line(json!({"type":"reasoning","kind":"reasoning","text":"private"}));
        data += &line(json!({"type":"tool_end","kind":"tool_result","result":"private"}));
        data += &line(json!({"type":"assistant","kind":"assistant","text":"draft"}));
        data += &result("done");
        assert_eq!(read(&data), Some(("done", "answer".into())));
        assert_eq!(read(&data.replace("prompt", "different")), None);
        for (status, expected) in [
            ("interrupted", "stopped"),
            ("error", "failed"),
            ("stopped_max_turns", "failed"),
        ] {
            assert_eq!(
                read(&(marker() + &result(status))),
                Some((expected, String::new()))
            );
        }
    }

    #[test]
    fn rejects_missing_conflicting_or_torn_evidence() {
        let start = marker();
        let end = result("done");
        let pair = format!("{start}{end}");
        let reopen = line(json!({"type":"session","kind":"session","id":SESSION}));
        let earlier = start.replace(JOB, &JOB.to_lowercase());
        assert_eq!(
            read(&format!("{earlier}{reopen}{pair}")),
            Some(("done", "answer".into()))
        );
        for invalid in [
            start.clone(),
            end.clone(),
            format!("{end}{start}"),
            format!("{start}{pair}"),
            format!("{pair}{end}"),
            pair.repeat(2),
            format!("{start}{reopen}{end}"),
            pair.replace(JOB, &JOB.to_lowercase()),
            format!("{start}{}", end.replace(JOB, &JOB.to_lowercase())),
            pair.replace("\"done\"", "\"unknown\""),
            pair.replace("\"done\"", "\"error\",\"status\":\"done\""),
            pair.trim_end().to_owned(),
            format!("{pair}{{"),
            format!("{pair}not-json\n"),
        ] {
            assert_eq!(read(&invalid), None);
        }
    }

    #[test]
    fn requires_the_bound_unlocked_session_and_confirmed_workdir() -> anyhow::Result<()> {
        let temp = tempfile::tempdir()?;
        let home = Store(temp.path().canonicalize()?);
        let path = home.0.join("workspace");
        fs::create_dir(&path)?;
        let root = path.metadata()?;
        let folder = Folder {
            path,
            dev: root.dev(),
            ino: root.ino(),
        };
        let dir = Store(home.0.join("sessions").join(SESSION));
        fs::create_dir_all(dir.0.join("log"))?;
        fs::create_dir(home.0.join("phone-bindings"))?;
        let binding = home.0.join("phone-bindings").join(SESSION);
        let meta = dir.0.metadata()?;
        let key = format!(
            "{}:{}:{}:{}",
            root.dev(),
            root.ino(),
            meta.dev(),
            meta.ino()
        );
        let journal = dir.0.join("log/journal.jsonl");
        let config = dir.0.join("config.json");
        for (file, contents) in [
            (binding.clone(), key.clone()),
            (journal.clone(), marker() + &result("done")),
            (
                dir.0.join("session.json"),
                json!({"id":SESSION,"cwd":folder.path}).to_string(),
            ),
            (config.clone(), json!({"workdir":folder.path}).to_string()),
        ] {
            fs::write(&file, contents)?;
            fs::set_permissions(file, fs::Permissions::from_mode(0o600))?;
        }
        let read = || recover(&home, &folder, SESSION, JOB, "prompt");
        let lock = crate::history::lock(&dir)?;
        assert_eq!(read(), None);
        drop(lock);
        assert_eq!(read(), Some(("done", "answer".into())));
        fs::write(&binding, format!("{key}\n"))?;
        assert_eq!(read(), None);
        fs::write(
            &binding,
            format!("{}:{}:{}:0", root.dev(), root.ino(), meta.dev()),
        )?;
        assert_eq!(read(), None);
        fs::write(&binding, &key)?;
        let mut replaced = folder.clone();
        replaced.ino ^= 1;
        assert_eq!(recover(&home, &replaced, SESSION, JOB, "prompt"), None);
        assert_eq!(read(), Some(("done", "answer".into())));
        let moved = home.0.join("moved");
        fs::rename(&journal, &moved)?;
        symlink(&moved, &journal)?;
        assert_eq!(read(), None);
        fs::rename(&moved, &journal)?;
        fs::write(config, br#"{"workdir":"/different"}"#)?;
        assert_eq!(read(), None);
        Ok(())
    }
}
