//! A failed tool turn can return to the console without reaching Finish.
//! Protect its last published prefix from error and interruption saves.

// Rust guideline compliant 2026-08-12

use super::{PENDING, STATE, Session, Store, files, history, shared::Refresh};
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{fs, os::unix::fs::MetadataExt};

type Identity = (u64, u64);

fn owner(dir: &Store) -> Result<[Identity; 2]> {
    let identity = |name: &str| -> Result<Identity> {
        let m = fs::symlink_metadata(dir.0.join(name))?;
        ensure!(m.is_dir(), "Invalid session directory");
        Ok((m.dev(), m.ino()))
    };
    Ok([identity("")?, identity(".state")?])
}

/// Only a successful pending.json replacement changes this witness. A failed
/// rewrite can leave the volatile tool counts and requested goal ahead of it.
pub(super) struct Published {
    stamp: String,
    generation: u64,
    digest: [u8; 32],
    owner: Option<[Identity; 2]>,
    config: Option<[u8; 32]>,
    metadata: Option<[u8; 32]>,
    deferred: bool,
}

impl Session {
    pub(super) fn publish_pending(&mut self, bytes: &[u8]) -> Result<()> {
        let stamp = &self
            .pending_stamp
            .as_ref()
            .context("Missing billing ID")?
            .id;
        if let Some(p) = &self.published {
            ensure!(
                p.stamp == *stamp && p.generation == self.generation && !p.deferred,
                "A previous tool reply is still pending"
            );
        }
        self.dir.write(PENDING, bytes)?;
        // Failure to pin disables automatic repair; it must never prevent
        // publishing a paid reply. Store::write appends exactly one newline.
        let digest = Sha256::new()
            .chain_update(bytes)
            .chain_update(b"\n")
            .finalize()
            .into();
        if let Some(p) = &mut self.published {
            p.digest = digest;
        } else {
            self.published = Some(Published {
                stamp: stamp.clone(),
                generation: self.generation,
                digest,
                owner: owner(&self.dir).ok(),
                config: files::read(&self.dir, "config.json")
                    .ok()
                    .map(|raw| Sha256::digest(raw).into()),
                // Replacing a tool slot cannot transfer the reply to a
                // different objective, even at the same generation.
                metadata: files::read(&self.dir, ".state/meta.json")
                    .ok()
                    .map(|raw| Sha256::digest(raw).into()),
                deferred: false,
            });
        }
        Ok(())
    }

    pub(crate) fn check_pending_owner(&self) -> Result<()> {
        let Some(p) = &self.published else {
            return Ok(());
        };
        ensure!(
            Some(owner(&self.dir)?) == p.owner,
            "Session directory changed"
        );
        self.check_lock()?;
        history::validate_layout(&self.dir)?;
        let info: Value = super::read(&self.dir, "session.json")?;
        ensure!(
            info["id"].as_str() == Some(self.record.id.as_str())
                && info["cwd"].as_str().map(std::path::Path::new)
                    == Some(self.record.cwd.as_path()),
            "Session identity changed"
        );
        let raw = files::read(&self.dir, PENDING)?;
        ensure!(Sha256::digest(raw)[..] == p.digest, "Pending reply changed");
        let metadata = files::read(&self.dir, ".state/meta.json")?;
        ensure!(
            Some(Sha256::digest(&metadata).into()) == p.metadata,
            "Session metadata changed"
        );
        let m: Value = serde_json::from_slice(&metadata)?;
        ensure!(
            m["generation"] == p.generation
                && self.generation == p.generation
                && m["session_id"] == self.extra["session_id"]
                && m["session_id"].is_string()
                && m["last_billing_id"] != p.stamp
                && m["last_billing_id"] == self.extra["last_billing_id"]
                && self.pending_stamp.as_ref().is_some_and(|x| x.id == p.stamp)
                && !self.dir.0.join(STATE).try_exists()?,
            "Cannot verify unposted tool reply"
        );
        Ok(())
    }

    /// Only the graph can attest that it still holds the undispatched token.
    pub(crate) fn defer_unperformed(&mut self) -> Result<()> {
        ensure!(
            !self.goal.as_ref().is_some_and(|g| g.active()),
            "Outstanding goal reply"
        );
        self.published
            .as_mut()
            .context("Missing pending reply")?
            .deferred = true;
        Ok(())
    }

    pub(crate) fn requires_reopen(&self) -> bool {
        self.checkpoint_failed || self.published.as_ref().is_some_and(|p| !p.deferred)
    }

    /// Never retry Finish on a speculative buffer. Resume against the same
    /// locked record, with no opportunity to accept another command first.
    pub(crate) fn recover_returned(&mut self, store: &Store, settings: &Value) -> Result<()> {
        ensure!(!self.checkpoint_failed, "Transcript publication failed");
        let Some(p) = &self.published else {
            return Ok(());
        };
        self.check_pending_owner()?;
        if p.deferred {
            return Ok(());
        }
        let config = files::read(&self.dir, "config.json")?;
        ensure!(
            Some(Sha256::digest(&config).into()) == p.config,
            "Session settings changed"
        );
        let saved = history::Record::load(&self.dir)?;
        ensure!(
            saved.config["connection_id"] == self.record.config["connection_id"]
                && saved.route.provider == self.record.route.provider
                && saved.route.model == self.record.route.model
                && saved.route.permits_refresh(&self.record.route),
            "Session connection changed"
        );
        ensure!(
            self.dir.0.join(super::TRANSCRIPT).try_exists()?,
            "Missing session transcript"
        );
        // Unlike a normal idle reload this path cannot reconfigure the
        // console. Compare the settings that Resume would give its driver,
        // including edits that predate the first successful pending save.
        ensure!(
            [
                "max_cost_usd",
                "shell_environment_policy",
                "bash_timeout_s",
                "tool_output_max_chars"
            ]
            .iter()
            .all(|&key| saved.config.get(key).unwrap_or(&settings[key]) == &self.record.config[key])
                && [
                    "context_policy",
                    "request_max_retries",
                    "stream_max_retries",
                    "stream_idle_timeout_ms",
                    "unbounded_connection_retries",
                    "retry_budget_s"
                ]
                .iter()
                .all(|&key| saved.config[key] == self.record.config[key]),
            "Session control settings changed"
        );
        let stamp = p.stamp.clone();
        ensure!(
            matches!(self.refresh(store, settings, None)?, Refresh::Reloaded)
                && self.extra["last_billing_id"] == stamp
                && !self.dir.0.join(PENDING).try_exists()?,
            "Could not recover the pending tool reply"
        );
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use crate::{
        auth::Store,
        config::{RESPONSES, Route},
        goal::Goal,
        history::{Record, files::JOURNAL},
        session::{GOOD, OpenMode, PENDING, STATE, Session, TRANSCRIPT, task},
    };
    use serde_json::{Value, json};
    use std::{
        collections::BTreeMap,
        fs::{self, File, TryLockError},
        io,
        path::PathBuf,
    };

    const META: &str = ".state/meta.json";
    const LOCK: &str = ".state/session.lock";

    fn read(s: &Session, name: &str) -> Value {
        serde_json::from_slice(&fs::read(s.dir.0.join(name)).unwrap()).unwrap()
    }

    // Compare all names and contents, not just the expected recovery files.
    fn image(s: &Session) -> BTreeMap<PathBuf, Option<Vec<u8>>> {
        let mut files = BTreeMap::new();
        let mut dirs = vec![s.dir.0.clone()];
        while let Some(dir) = dirs.pop() {
            for entry in fs::read_dir(dir).unwrap() {
                let path = entry.unwrap().path();
                let m = fs::symlink_metadata(&path).unwrap();
                if m.is_dir() {
                    dirs.push(path.clone());
                    files.insert(path, None);
                } else {
                    assert!(m.is_file());
                    files.insert(path.clone(), Some(fs::read(path).unwrap()));
                }
            }
        }
        files
    }

    fn held(probe: &File) {
        assert!(matches!(probe.try_lock(), Err(TryLockError::WouldBlock)));
    }

    fn fixture() -> (tempfile::TempDir, Store, Session, File) {
        let tmp = tempfile::tempdir().unwrap();
        let store = Store(tmp.path().canonicalize().unwrap());
        let route = Route {
            provider: RESPONSES.into(),
            model: "local".into(),
            base: "https://example.invalid".into(),
            mode: "none".into(),
            effort: "high".into(),
            key: None,
            gateway: Value::Null,
        };
        let mut record = Record::new(&route, false, store.0.clone(), "returned").unwrap();
        record.cwd = store.0.clone();
        record.config = json!({"project_instructions":false,"context_window":32768});
        let mut s = Session::open(&store, &json!({}), record, OpenMode::New, false).unwrap();
        let mut goal = Goal::new("inspect progress", Some(100)).unwrap();
        goal.start().unwrap();
        let text = goal.prompt();
        s.goal = Some(goal);
        task::append_prompt(&mut s, &route, &text).unwrap();
        let probe = File::open(s.dir.0.join(LOCK)).unwrap();
        held(&probe);
        assert!(!s.requires_reopen());
        (tmp, store, s, probe)
    }

    fn publish(s: &mut Session) -> Value {
        let usage = json!({
            "input_tokens":100,"output_tokens":7,
            "input_tokens_details":{"cached_tokens":80,"cache_write_tokens":5},
        });
        let missing = "[harness] Interrupted before a result was recorded. Check side effects before retrying.";
        let mut tail = [
            json!({"type":"function_call","call_id":"a","name":"get_goal","arguments":"{}"}),
            json!({"type":"function_call","call_id":"b","name":"update_goal","arguments":r#"{"status":"complete"}"#}),
            json!({"type":"function_call_output","call_id":"a","output":missing}),
            json!({"type":"function_call_output","call_id":"b","output":missing}),
        ];
        s.pending(&tail, &usage).unwrap();
        let first = read(s, PENDING);
        let result = s
            .goal
            .as_mut()
            .unwrap()
            .tool("get_goal", &json!({}), &usage)
            .unwrap();
        tail[2]["output"] = json!(result);
        s.extra["tool_calls"] = json!(1);
        s.pending(&tail, &usage).unwrap();
        let p = read(s, PENDING);
        assert!(
            p["tail"] == json!(tail) && p["tail"] != first["tail"] && p["stamp"] == first["stamp"]
        );
        let m = read(s, META);
        assert!(
            p["stamp"]["id"].as_str().is_some_and(|id| !id.is_empty())
                && p["generation"] == m["generation"]
        );
        assert!(
            m["model_calls"] == 0
                && m["thread_goal"]["status"] == "active"
                && m["thread_goal"]["tokens_used"] == 0
        );
        assert!(p["tool_calls"] == 1 && p["bash_calls"] == 0 && s.requires_reopen());
        s.check_pending_owner().unwrap();
        p
    }

    fn refuse(s: &mut Session, store: &Store, probe: &File, case: &str) {
        held(probe);
        let before = image(s);
        assert!(s.requires_reopen(), "{case}");
        assert!(s.recover_returned(store, &json!({})).is_err(), "{case}");
        assert!(s.requires_reopen() && image(s) == before, "{case}");
        held(probe);
    }

    fn postings(s: &Session) -> (Vec<Value>, usize) {
        let mut ids = Vec::new();
        let mut recovered = 0;
        for line in fs::read_to_string(s.dir.0.join(JOURNAL)).unwrap().lines() {
            let event: Value = serde_json::from_str(line).unwrap();
            match event["type"].as_str().unwrap() {
                "usage" => ids.push(event["billing_id"].clone()),
                "recovery" => recovered += 1,
                "tool_start" | "tool_end" => panic!("unexpected dispatch"),
                _ => (),
            }
        }
        (ids, recovered)
    }

    fn settled(s: &Session, p: &Value, items: &[Value]) {
        assert!(!s.requires_reopen() && !s.dir.0.join(PENDING).try_exists().unwrap());
        assert!(!s.dir.0.join(STATE).try_exists().unwrap());
        assert!(s.items == items && read(s, TRANSCRIPT)["items"] == json!(items));
        assert_eq!(s.generation, p["generation"].as_u64().unwrap() + 1);
        let x = &p["stamp"]["id"];
        assert!(postings(s) == (vec![x.clone()], 1));
        for m in [s.meta("idle"), read(s, META)] {
            assert!(
                m["last_billing_id"] == *x
                    && m["billing_receipt"].is_null()
                    && m["generation"] == s.generation
            );
            assert!(
                m["model_calls"] == 1
                    && m["turn"] == 1
                    && m["tool_calls"] == 1
                    && m["bash_calls"] == 0
            );
            assert!(
                m["input_tokens"] == 100
                    && m["cached_tokens"] == 80
                    && m["cache_write_tokens"] == 5
                    && m["output_tokens"] == 7
            );
            let g = &m["thread_goal"];
            assert!(g["status"] == "paused" && g["tokens_used"] == 27 && g["estimated"] == false);
        }
    }

    #[test]
    fn reload_published_prefix() {
        let (_tmp, store, mut s, probe) = fixture();
        let p = publish(&mut s);
        let mut expected = s.items.clone();
        let mut tail = p["tail"].as_array().unwrap().clone();
        expected.extend_from_slice(&tail);
        let goal = s.goal.as_mut().unwrap();
        let preview = goal
            .tool("update_goal", &json!({"status":"complete"}), &p["usage"])
            .unwrap();
        assert!(
            serde_json::from_str::<Value>(&preview).unwrap()["status"] == "complete"
                && goal.stopping(&p["usage"])
        );
        tail[3]["output"] = json!(preview);
        // Poison both volatile totals independently of the persisted prefix.
        s.extra["tool_calls"] = json!(2);
        s.extra["bash_calls"] = json!(1);
        // Failed replacement must not advance the in-process digest.
        let path = s.dir.0.join(PENDING);
        let old = s.dir.0.join("held");
        fs::rename(&path, &old).unwrap();
        fs::create_dir(&path).unwrap();
        let e = s.pending(&tail, &p["usage"]).unwrap_err();
        assert!(e.is::<tempfile::PersistError>());
        drop(e);
        fs::remove_dir(&path).unwrap();
        fs::rename(old, path).unwrap();
        assert!(read(&s, PENDING) == p);
        held(&probe);
        s.recover_returned(&store, &json!({})).unwrap();
        held(&probe);
        settled(&s, &p, &expected);
        let before = image(&s);
        s.recover_returned(&store, &json!({})).unwrap();
        assert!(image(&s) == before);
        drop(s);
        probe.try_lock().unwrap();
    }

    #[test]
    fn settings_before_reservation() {
        let (_tmp, store, mut s, probe) = fixture();
        // An edit while the provider is working predates the pending pin.
        let mut config = read(&s, "config.json");
        assert!(config["max_cost_usd"].is_null());
        config["max_cost_usd"] = json!(0.10);
        s.dir
            .write("config.json", &serde_json::to_vec(&config).unwrap())
            .unwrap();
        publish(&mut s);
        refuse(&mut s, &store, &probe, "new cap before reserve");
    }

    #[test]
    fn refuse_changed_evidence() {
        for case in [
            "lock",
            "directory",
            "state",
            "session",
            "cwd",
            "config",
            "connection",
            "live connection",
            "route",
            "missing metadata",
            "identity",
            "ledger",
            "objective",
            "paid",
            "generation",
            "live generation",
            "stamp",
            "disk stamp",
            "tail",
            "checkpoint",
            "transcript",
        ] {
            let (_tmp, store, mut s, probe) = fixture();
            let p = publish(&mut s);
            let base = &s.dir.0;
            let change = |file: &str, key: &str, value: Value| {
                let path = base.join(file);
                let mut v: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
                assert!(v[key] != value);
                v[key] = value;
                fs::write(path, serde_json::to_vec(&v).unwrap()).unwrap();
            };
            match case {
                "lock" => {
                    fs::rename(base.join(LOCK), base.join("held")).unwrap();
                    File::create_new(base.join(LOCK)).unwrap();
                }
                "directory" | "state" => {
                    // Preserve every child inode, including the actual held lock.
                    let path = if case == "state" {
                        base.join(".state")
                    } else {
                        base.clone()
                    };
                    let old = store.0.join("original");
                    fs::rename(&path, &old).unwrap();
                    fs::create_dir(&path).unwrap();
                    for e in fs::read_dir(old).unwrap() {
                        let e = e.unwrap();
                        fs::rename(e.path(), path.join(e.file_name())).unwrap();
                    }
                }
                "cwd" => change("session.json", "cwd", json!("/")),
                "session" => change("session.json", "id", json!("different")),
                "config" => change("config.json", "context_window", json!(65536)),
                "connection" => change("config.json", "connection_id", json!("other")),
                "live connection" => s.record.config["connection_id"] = json!("other"),
                "missing metadata" => fs::remove_file(base.join(META)).unwrap(),
                "route" => s.record.route.model = "other".into(),
                "identity" => change(
                    META,
                    "session_id",
                    json!("00000000000000000000000000000001"),
                ),
                "ledger" => change(META, "last_billing_id", json!("other")),
                "objective" => {
                    let mut goal = read(&s, META)["thread_goal"].clone();
                    assert!(goal["objective"].is_string());
                    goal["objective"] = json!("A different objective");
                    change(META, "thread_goal", goal);
                }
                "paid" => {
                    // Equal disk/live last IDs are insufficient when both name X.
                    let x = p["stamp"]["id"].clone();
                    change(META, "last_billing_id", x.clone());
                    s.extra["last_billing_id"] = x;
                }
                "generation" => change(META, "generation", json!(s.generation + 1)),
                "live generation" => s.generation += 1,
                "stamp" => s.pending_stamp.as_mut().unwrap().id.push('0'),
                "disk stamp" | "tail" => {
                    let mut other = p.clone();
                    if case == "tail" {
                        other["tail"][2]["output"] = json!("changed");
                    } else {
                        other["stamp"]["id"] = json!("other");
                    }
                    s.dir
                        .write(PENDING, &serde_json::to_vec(&other).unwrap())
                        .unwrap();
                }
                "checkpoint" => {
                    // Parseable and matching, not an unrelated JSON error in load_shared.
                    let c = json!({
                        "items":s.items,"rollback":null,"meta":read(&s,META),
                        "hash":s.hash,"previous_hash":s.hash,"generation":s.generation,
                    });
                    s.dir
                        .write(STATE, &serde_json::to_vec(&c).unwrap())
                        .unwrap();
                }
                "transcript" => fs::remove_file(base.join(TRANSCRIPT)).unwrap(),
                _ => unreachable!(),
            }
            if matches!(case, "session" | "cwd") {
                assert!(s.check_pending_owner().is_err(), "{case}");
            }
            refuse(&mut s, &store, &probe, case);
        }
    }

    #[test]
    fn partial_account_requires_fresh_owner() {
        let (_tmp, store, mut s, probe) = fixture();
        let p = publish(&mut s);
        let mut items = s.items.clone();
        items.extend_from_slice(p["tail"].as_array().unwrap());
        let dir = Store(s.dir.0.clone());
        let link = dir.0.join("second-name");
        fs::hard_link(dir.0.join(JOURNAL), &link).unwrap();
        let route = s.record.route.clone();
        let err = s.account(&route, &p["usage"], None).unwrap_err();
        fs::remove_file(link).unwrap();
        assert_eq!(
            err.downcast_ref::<io::Error>().unwrap().kind(),
            io::ErrorKind::InvalidData
        );
        let m = read(&s, META);
        let x = &p["stamp"]["id"];
        assert!(m["billing_receipt"]["billing_id"] == *x && m["last_billing_id"] == *x);
        assert!(m["model_calls"] == 1 && m["thread_goal"]["tokens_used"] == 27);
        assert!(read(&s, PENDING) == p && postings(&s) == (vec![], 0));
        refuse(&mut s, &store, &probe, "debited");
        drop(s);
        for _ in 0..2 {
            let next = Session::open(
                &store,
                &json!({}),
                Record::load(&dir).unwrap(),
                OpenMode::Resume,
                false,
            )
            .unwrap();
            held(&probe);
            settled(&next, &p, &items);
        }
    }

    #[test]
    fn direct_checkpoint_failure() {
        for name in [STATE, GOOD] {
            let (_tmp, store, mut s, probe) = fixture();
            let path = s.dir.0.join(name);
            let old = s.dir.0.join("held");
            if name == GOOD {
                fs::rename(&path, &old).unwrap();
            }
            fs::create_dir(&path).unwrap();
            let prior = read(&s, META);
            let route = s.record.route.clone();
            let e = task::append_prompt(&mut s, &route, "next").unwrap_err();
            assert!(e.is::<tempfile::PersistError>());
            drop(e);
            fs::remove_dir(&path).unwrap();
            if name == GOOD {
                fs::rename(old, path).unwrap();
            }
            assert!(!s.dir.0.join(PENDING).try_exists().unwrap());
            assert_eq!(s.dir.0.join(STATE).try_exists().unwrap(), name == GOOD);
            assert!(
                read(&s, META) == prior
                    && s.generation == prior["generation"].as_u64().unwrap() + 1
            );
            let before = image(&s);
            refuse(&mut s, &store, &probe, "checkpoint failure");
            assert!(s.save_meta("idle").is_err() && s.save("idle").is_err());
            for interactive in [false, true] {
                assert!(s.result("replied", "not saved", interactive).is_err());
                assert!(s.result("done", "not saved", interactive).is_err());
                s.result("error", "original error", interactive).unwrap();
                assert!(!s.dir.0.join("log/result.md").try_exists().unwrap());
            }
            assert!(s.requires_reopen() && image(&s) == before);
            held(&probe);
        }
    }
}

#[cfg(test)]
mod task_checkpoint {
    //! Task checkpoints on either side of transcript replacement.

    use super::super::{
        Checkpoint, GOOD, OpenMode, PENDING, STATE, Session, TRANSCRIPT, files, hex, read, task,
    };
    use crate::{
        auth::Store,
        config::{RESPONSES, Route},
        control::Control,
        history::Record,
    };
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::{fs, path::Path, time::Instant};

    const META: &str = ".state/meta.json";
    const REPORT: &str = "log/result.md";

    fn open(home: &Store, dir: &Path) -> anyhow::Result<Session> {
        let route = Route {
            provider: RESPONSES.into(),
            base: "https://example.invalid".into(),
            model: "local".into(),
            effort: "high".into(),
            mode: "none".into(),
            key: None,
            gateway: Value::Null,
        };
        let mut record = Record::new(&route, false, dir.to_owned(), "").unwrap();
        record.id = "task".into();
        record.cwd = dir.to_owned();
        record.info["interactive"] = json!(false);
        record.config = json!({"project_instructions":false,"context_window":32768});
        let s = Session::open(home, &Value::Null, record, OpenMode::Task(dir), false)?;
        assert!(s.task_store && s.dir.0 == dir && !s.requires_reopen());
        Ok(s)
    }

    fn ledger(m: &Value, id: &Value, generation: u64, raw: &[u8], receipt: bool) {
        assert!(m["generation"] == generation && m["transcript_bytes"] == raw.len());
        assert!(m["transcript_sha"] == hex(&Sha256::digest(raw)));
        assert!(m["turn"] == 1 && m["model_calls"] == 1 && m["usage_complete"] == true);
        assert!(m["input_tokens"] == 40 && m["cached_tokens"] == 8 && m["output_tokens"] == 2);
        assert!(&m["last_billing_id"] == id && m["finish_summary"].is_null());
        if receipt {
            assert!(&m["billing_receipt"]["billing_id"] == id);
        } else {
            assert!(m["billing_receipt"].is_null());
        }
    }

    fn journal(dir: &Path, id: &Value) {
        let mut count = 0;
        for line in fs::read_to_string(dir.join(files::JOURNAL))
            .unwrap()
            .lines()
        {
            let e: Value = serde_json::from_str(line).unwrap();
            match e["type"].as_str().unwrap() {
                "session" | "user" => (),
                "usage" => {
                    count += 1;
                    assert!(&e["billing_id"] == id && e["cache_measured"] == true);
                    assert!(
                        e["input_tokens"] == 40
                            && e["cached_tokens"] == 8
                            && e["output_tokens"] == 2
                    );
                }
                _ => panic!("unexpected journal event"),
            }
        }
        assert_eq!(count, 1);
    }

    fn fault(target: &str, pending: bool, status: &str, conflict: bool) {
        let tmp = tempfile::tempdir().unwrap();
        let home = Store(tmp.path().to_owned());
        let dir = home.0.join("task");
        fs::create_dir(&dir).unwrap();
        let mut s = open(&home, &dir).unwrap();
        assert!(!s.resumed);
        let route = s.record.route.clone();
        task::append_prompt(&mut s, &route, "inspect").unwrap();
        let bytes = |name: &str| fs::read(dir.join(name)).unwrap();
        let prior = bytes(TRANSCRIPT);
        let good = bytes(GOOD);
        let generation = s.generation;
        assert!(generation == 1 && !dir.join(STATE).try_exists().unwrap());
        let usage =
            json!({"input_tokens":40,"input_tokens_details":{"cached_tokens":8},"output_tokens":2});
        let tail = if pending {
            vec![
                json!({"type":"function_call","call_id":"one","name":"inspect","arguments":"{}"}),
                json!({"type":"function_call_output","call_id":"one","output":"checked"}),
            ]
        } else {
            vec![
                json!({"type":"message","role":"assistant","content":[{"type":"output_text","text":"answer"}]}),
            ]
        };
        if pending {
            s.pending(&tail, &usage).unwrap();
        }
        let p = pending.then(|| bytes(PENDING));
        let mut items = s.items.clone();
        items.extend_from_slice(&tail);
        let mut next = serde_json::to_vec_pretty(&json!({"items":items})).unwrap();
        next.push(b'\n');
        let installed = target == GOOD;
        let phase = if pending { "running" } else { "done" };
        let path = dir.join(target);
        let held = home.0.join("held");
        fs::rename(&path, &held).unwrap();
        fs::create_dir(&path).unwrap();
        let error = if installed {
            s.finish_turn(&route, tail, &usage, !pending).unwrap_err()
        } else {
            // A directory at TRANSCRIPT would stop merge_turn's edit read before
            // the transaction. Enter save directly with the paid, assembled tail.
            assert_eq!(target, TRANSCRIPT);
            s.account(&route, &usage, None).unwrap();
            s.items.extend(tail);
            s.save(phase).unwrap_err()
        };
        assert!(error.is::<tempfile::PersistError>() && path.is_dir());
        assert_eq!(crate::agent::stop_status(&error), "error");
        drop(error);
        fs::remove_dir(&path).unwrap();
        fs::rename(held, path).unwrap();

        let cp: Checkpoint = read(&s.dir, STATE).unwrap();
        let id = &cp.meta["last_billing_id"];
        assert!(id.as_str().is_some_and(|v| !v.is_empty()));
        assert!(cp.items == items && cp.generation == generation + 1 && cp.meta["status"] == phase);
        assert!(
            cp.previous_hash[..] == Sha256::digest(&prior)[..]
                && cp.hash[..] == Sha256::digest(&next)[..]
        );
        ledger(&cp.meta, id, generation + 1, &next, false);
        assert!(s.checkpoint_failed && s.requires_reopen() && s.generation == cp.generation);
        assert!(s.published.is_some() == pending && s.pending_stamp.is_none());
        if let Some(raw) = &p {
            let saved: Value = serde_json::from_slice(raw).unwrap();
            assert!(saved["generation"] == generation && &saved["stamp"]["id"] == id);
        }
        assert!(bytes(GOOD) == good);
        let m: Value = read(&s.dir, META).unwrap();
        if installed {
            assert!(bytes(TRANSCRIPT) == next && m["status"] == phase);
            ledger(&m, id, generation + 1, &next, false);
        } else {
            assert!(bytes(TRANSCRIPT) == prior && m["status"] == "running");
            ledger(&m, id, generation, &prior, true);
        }
        journal(&dir, id);
        let image = || [TRANSCRIPT, GOOD, META, STATE, files::JOURNAL].map(bytes);
        let before = image();
        let extra = s.extra.clone();
        let control = Control::preview(Default::default(), Instant::now());
        control.delta("uncommitted fragment");
        assert_eq!(control.partial(), "uncommitted fragment");
        s.stopped(&route, &control, status).unwrap();
        assert!(control.partial().is_empty() && s.items == items);
        for interactive in [false, true] {
            s.result(status, "fault", interactive).unwrap();
            for rejected in ["done", "replied", "stopped_max_turns"] {
                assert!(s.result(rejected, "not committed", interactive).is_err());
            }
            assert!(!dir.join(REPORT).try_exists().unwrap());
        }
        assert!(s.save_meta("error").is_err() && s.save("idle").is_err());
        assert!(s.requires_reopen() && s.extra == extra && image() == before);
        assert_eq!(dir.join(PENDING).try_exists().unwrap(), pending);
        if let Some(raw) = p {
            assert!(bytes(PENDING) == raw);
        }
        drop(s);

        if conflict {
            assert!(installed);
            // A normal paid answer has no pending file. In both cases the
            // installed transcript may be newer than the rollback copy.
            for raw in ["{", r#"{"items":[{"role":"user","content":"edited"}]}"#] {
                fs::write(dir.join(TRANSCRIPT), raw).unwrap();
                let damaged = image();
                let saved = pending.then(|| bytes(PENDING));
                for _ in 0..2 {
                    let attempt = open(&home, &dir);
                    if let Ok(reopened) = &attempt {
                        panic!(
                            "unexpected reopen: tail retained={}, pending={}, staged={}, calls={}",
                            reopened.items == items,
                            dir.join(PENDING).exists(),
                            dir.join(STATE).exists(),
                            reopened.extra["model_calls"]
                        );
                    }
                    assert!(
                        attempt
                            .err()
                            .unwrap()
                            .is::<super::super::UnverifiedPrefix>()
                    );
                    assert!(image() == damaged);
                    assert_eq!(dir.join(PENDING).try_exists().unwrap(), pending);
                    assert!(pending.then(|| bytes(PENDING)) == saved);
                }
            }
            fs::write(dir.join(TRANSCRIPT), &next).unwrap();
        }

        for _ in 0..2 {
            let reopened = open(&home, &dir).unwrap();
            assert!(
                reopened.resumed
                    && reopened.items == items
                    && reopened.generation == generation + 1
            );
            assert!(bytes(TRANSCRIPT) == next && bytes(GOOD) == next);
            let m: Value = read(&reopened.dir, META).unwrap();
            assert!(m["status"] == "idle");
            ledger(&m, id, generation + 1, &next, false);
            for name in [STATE, PENDING, REPORT] {
                assert!(!dir.join(name).try_exists().unwrap());
            }
            journal(&dir, id);
        }
    }

    #[test]
    fn task_before_raw_install() {
        for status in ["error", "interrupted"] {
            for pending in [false, true] {
                fault(TRANSCRIPT, pending, status, false);
            }
        }
    }

    #[test]
    fn task_after_raw_install() {
        for status in ["error", "interrupted"] {
            for pending in [false, true] {
                fault(GOOD, pending, status, false);
            }
        }
    }

    #[test]
    fn task_conflicting_transcript() {
        fault(GOOD, true, "error", true);
        fault(GOOD, false, "error", true);
    }

    const EDIT_CHILD: &str = "CODER_TEST_REOPEN_EDIT_DEBIT";
    const EDIT_ARGS: [&str; 3] = [
        "--exact",
        "session::returned::task_checkpoint::pending_edit_survives_debit_cut",
        "--nocapture",
    ];

    // Compare only synthetic contents and transitions, never paths, timestamps or IDs.
    #[derive(Debug, PartialEq)]
    struct EditTrace {
        backup: Value,
        rollback: Option<Vec<Value>>,
        edit_pending: bool,
        edits: u64,
        restored: bool,
        final_items: Vec<Value>,
        events: [usize; 4],
    }

    fn paid_once(m: &Value) {
        assert!(m["cost_known"] == true && m["cost_usd"] == 0.125);
        assert!(m["input_tokens"] == 40 && m["cached_tokens"] == 8 && m["output_tokens"] == 2);
    }

    fn edit_events(dir: &Path, id: &Value) -> [usize; 4] {
        let mut counts = [0; 4];
        for line in fs::read_to_string(dir.join(files::JOURNAL))
            .unwrap()
            .lines()
        {
            let row: Value = serde_json::from_str(line).unwrap();
            match row["type"].as_str().unwrap() {
                "session" | "user" => (),
                "usage" => {
                    assert!(&row["billing_id"] == id && row["cache_measured"] == true);
                    paid_once(&row);
                    assert!(row["provider_cost_usd"] == 0.125);
                    counts[0] += 1;
                }
                "context_edit" => {
                    assert!(row["when"] == "mid-turn" && row["tail"] == 2);
                    counts[1] += 1;
                }
                "recovery" => counts[2] += 1,
                "transcript_revert" => {
                    assert!(row["error"] == "HTTP 422");
                    counts[3] += 1;
                }
                _ => panic!("unexpected recovery event"),
            }
        }
        counts
    }

    fn recover_edit(cut: bool) -> EditTrace {
        let tmp = tempfile::tempdir().unwrap();
        let home = Store(tmp.path().to_owned());
        let dir = home.0.join("task");
        fs::create_dir(&dir).unwrap();
        let bytes = |name: &str| fs::read(dir.join(name)).unwrap();
        let disk = |name: &str| serde_json::from_slice::<Value>(&bytes(name)).unwrap();
        let absent = |name: &str| !dir.join(name).try_exists().unwrap();
        let mut s = open(&home, &dir).unwrap();
        let route = s.record.route.clone();
        task::append_prompt(&mut s, &route, "accepted prefix").unwrap();
        let accepted = s.items.clone();
        let generation = s.generation;
        assert!(generation == 1 && s.rollback.is_none());
        let good = bytes(GOOD);
        assert_eq!(disk(GOOD), json!({"items":accepted}));
        assert!(good == bytes(TRANSCRIPT) && absent(STATE));
        let pair = vec![
            json!({"type":"function_call","call_id":"one","name":"inspect","arguments":"{}"}),
            json!({"type":"function_call_output","call_id":"one","output":"finished-once"}),
        ];
        // Use a nonzero provider quote, not a price inferred from these counts.
        let usage = json!({
            "input_tokens": 40, "output_tokens": 2, "cost_usd": 0.125,
            "input_tokens_details": {"cached_tokens": 8, "cache_write_tokens": 0}
        });
        s.pending(&pair, &usage).unwrap();
        let pending = bytes(PENDING);
        let p = disk(PENDING);
        let id = &p["stamp"]["id"];
        assert!(id.is_string() && p["generation"] == generation && p["tail"] == json!(pair));
        assert!(p["usage"] == usage);
        let base = disk(META);
        assert!(base["model_calls"] == 0 && base["transcript_edit_pending"] == false);
        assert!(base["transcript_sha"] == hex(&Sha256::digest(&good)));
        // First interruption: a completed tool pair, no Finish, no debit yet.
        drop(s);
        let mut edited = vec![crate::session::message(RESPONSES, "user", "later edit")];
        fs::write(
            dir.join(TRANSCRIPT),
            serde_json::to_vec_pretty(&json!({"items":edited})).unwrap(),
        )
        .unwrap();
        let external = bytes(TRANSCRIPT);
        assert!(external != good);
        if cut {
            use std::process::{Command, Stdio};
            let status = Command::new(std::env::current_exe().unwrap())
                .args(EDIT_ARGS)
                .current_dir(&home.0)
                .env_clear()
                .env("HOME", &home.0)
                .env("CODER_HOME", &home.0)
                .env(EDIT_CHILD, "1")
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status()
                .unwrap();
            assert_eq!(status.code(), Some(88), "missed recovery debit cut");
            let m = disk(META);
            assert!(m["generation"] == generation && m["model_calls"] == 1);
            assert!(&m["last_billing_id"] == id && &m["billing_receipt"]["billing_id"] == id);
            paid_once(&m);
            paid_once(&m["billing_receipt"]);
            assert!(bytes(PENDING) == pending && bytes(GOOD) == good && absent(STATE));
            assert!(bytes(TRANSCRIPT) == external);
            assert_eq!(edit_events(&dir, id)[0], 0);
        }

        edited.extend_from_slice(&pair);
        let first = open(&home, &dir).unwrap();
        let merged = bytes(TRANSCRIPT);
        let backup = disk(GOOD);
        let m = disk(META);
        ledger(&m, id, generation + 1, &merged, false);
        assert_eq!(first.items, edited);
        assert_eq!(disk(TRANSCRIPT)["items"], json!(edited));
        assert!(absent(PENDING) && absent(STATE));
        paid_once(&m);
        let posted = edit_events(&dir, id);
        let [usage_count, _, recoveries, reverts] = posted;
        assert_eq!([usage_count, recoveries, reverts], [1, 1, 0]);
        let rollback = first.rollback.clone();
        drop(first);

        // A second passive open must not silently accept the external edit.
        let mut again = open(&home, &dir).unwrap();
        assert_eq!(again.items, edited);
        assert_eq!(again.rollback, rollback);
        assert_eq!(disk(GOOD), backup);
        assert!(bytes(TRANSCRIPT) == merged);
        let stable = disk(META);
        ledger(&stable, id, generation + 1, &merged, false);
        paid_once(&stable);
        assert_eq!(edit_events(&dir, id), posted);
        assert!(absent(PENDING) && absent(STATE));
        assert!(stable["transcript_edit_pending"] == m["transcript_edit_pending"]);
        assert!(stable["transcript_edits"] == m["transcript_edits"]);

        // Actually try rejection on both paths before comparing the two outcomes.
        let restored = again.restore(&route, 422).unwrap();
        let final_items = again.items.clone();
        drop(again);
        let last = open(&home, &dir).unwrap();
        assert_eq!(last.items, final_items);
        assert_eq!(disk(TRANSCRIPT)["items"], json!(final_items));
        assert!(absent(PENDING) && absent(STATE));
        let end = disk(META);
        ledger(
            &end,
            id,
            generation + 1 + u64::from(restored),
            &bytes(TRANSCRIPT),
            false,
        );
        paid_once(&end);
        let trace = EditTrace {
            backup,
            rollback,
            edit_pending: m["transcript_edit_pending"].as_bool().unwrap(),
            edits: m["transcript_edits"].as_u64().unwrap(),
            restored,
            final_items,
            events: edit_events(&dir, id),
        };
        // The uninterrupted oracle is independent of what the cut arm returns.
        if !cut {
            assert_eq!(trace.backup, json!({"items":accepted,"tail":pair}));
            let mut safe = accepted;
            safe.extend(pair);
            assert_eq!(trace.rollback.as_ref(), Some(&safe));
            assert!(trace.edit_pending && trace.edits == 1 && trace.restored);
            assert_eq!(posted, [1, 1, 1, 0]);
            assert_eq!(trace.events, [1, 1, 1, 1]);
            assert_eq!(trace.final_items.len(), safe.len() + 1);
            assert!(trace.final_items.starts_with(&safe));
            let notice = &trace.final_items[safe.len()];
            assert_eq!(notice["role"], "developer");
            assert!(
                notice["content"][0]["text"]
                    .as_str()
                    .unwrap()
                    .contains("HTTP 422")
            );
        }
        if restored {
            assert!(last.rollback.is_none() && end["transcript_edit_pending"] == false);
            assert_eq!(disk(GOOD), json!({"items":trace.final_items}));
        }
        trace
    }

    #[test]
    fn pending_edit_survives_debit_cut() {
        if std::env::var_os(EDIT_CHILD).is_some() {
            assert!(
                std::env::args_os()
                    .skip(1)
                    .eq(EDIT_ARGS.map(std::ffi::OsString::from))
            );
            let home = Store(std::env::current_dir().unwrap());
            let dir = home.0.join("task");
            assert!(dir.join(PENDING).is_file() && dir.join(GOOD).is_file());
            let root = std::env::var_os("CODER_HOME").unwrap();
            assert!(Path::new(&root).canonicalize().unwrap() == home.0.canonicalize().unwrap());
            crate::agent::tool_cut::arm_recovery_debit();
            let _session = open(&home, &dir).unwrap();
            panic!("passive reopen missed the debit cut");
        }
        let control = recover_edit(false);
        let interrupted = recover_edit(true);
        assert_eq!(
            interrupted, control,
            "a receipt is not acceptance of the later edit"
        );
    }
}
