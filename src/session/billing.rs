//! Commit each model charge with a recoverable, timestamped journal receipt.

// Rust guideline compliant 2026-08-12

use super::{Session, files};
use crate::usage::SummaryId;
use anyhow::{Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::io::{BufRead, BufReader, ErrorKind};

/// A tool checkpoint keeps this identity across all partial results and forks.
#[derive(Serialize, Deserialize)]
pub(super) struct Stamp {
    pub(super) id: String,
    #[serde(default = "crate::auth::now")]
    ts: f64,
}

impl Stamp {
    pub(super) fn new() -> Self {
        Self {
            id: uuid::Uuid::new_v4().simple().to_string(),
            ts: crate::auth::now(),
        }
    }

    pub(super) fn legacy(session: &Session, generation: u64) -> Self {
        Self {
            id: format!("pending:{}:{generation}", session.record.id),
            ts: crate::auth::now(),
        }
    }
}

impl Session {
    /// A missing reply after this point cannot certify a zero expense.
    pub(crate) fn submit_summary(&mut self, prompt_hash: &str) -> Result<SummaryId> {
        self.recover_billing()?;
        let mut intent = json!(Stamp::new());
        intent["prompt_hash"] = json!(prompt_hash);
        intent["model"] = json!(self.record.route.model);
        self.extra["summary_submission"] = intent;
        self.save_meta("running")?;
        Ok(self.meter.summary_id())
    }

    pub(crate) fn reject_summary(&mut self) -> Result<()> {
        self.extra["summary_submission"] = Value::Null;
        self.save_meta("running")
    }

    /// Commit the charge and journal intent in one atomic metadata write.
    pub(super) fn commit_charge(&mut self, mut event: Value) -> Result<()> {
        let summary = event["purpose"] == "compaction";
        let stamp = if summary {
            let intent = self.extra["summary_submission"].take();
            event["request_model"] = intent["model"].clone();
            event["model"] = event["request_model"].clone();
            serde_json::from_value(intent)?
        } else {
            self.pending_stamp.take().unwrap_or_else(Stamp::new)
        };
        event["billing_id"] = json!(stamp.id);
        event["ts"] = json!(stamp.ts);
        // The transcript generation may still match pending.json after a
        // restart. A settled debit must not be applied again during merge.
        self.extra["last_billing_id"] = event["billing_id"].clone();
        self.extra["billing_receipt"] = event.clone();
        self.save_meta("running")?;
        self.log(event)?;
        self.extra["billing_receipt"] = Value::Null;
        // Ordinary turns immediately save the merged transcript or error.
        if summary {
            self.save_meta("running")?;
        }
        Ok(())
    }

    pub(super) fn recover_receipt(&mut self) -> Result<()> {
        for key in ["summary_receipt", "billing_receipt"] {
            let event = &self.extra[key];
            if event.is_null() {
                continue;
            }
            ensure!(
                event["type"] == "usage"
                    && (key != "summary_receipt" || event["purpose"] == "compaction")
                    && event["billing_id"].as_str().is_some_and(|s| !s.is_empty()),
                "Invalid billing receipt"
            );
            // Only an interrupted commit needs to scan the raw journal. A
            // rewind can hide the entry in the user-facing timeline.
            let mut found = false;
            match files::reader(&self.dir, files::JOURNAL) {
                Ok(file) => {
                    for line in BufReader::new(file).split(b'\n') {
                        if let Ok(row) = serde_json::from_slice::<Value>(&line?)
                            && row["type"] == "usage"
                            && row["billing_id"] == event["billing_id"]
                        {
                            found = true;
                            break;
                        }
                    }
                }
                Err(e) if e.kind() == ErrorKind::NotFound => (),
                Err(e) => return Err(e.into()),
            }
            if !found {
                self.log(event.clone())?;
            }
            self.extra["last_billing_id"] = event["billing_id"].clone();
            self.extra[key] = Value::Null;
            self.save_meta("idle")?;
        }
        Ok(())
    }

    pub(super) fn recover_billing(&mut self) -> Result<()> {
        self.recover_receipt()?;
        if !self.extra["summary_submission"].is_null() {
            self.uncertain_summary(self.meter.summary_id())?;
        }
        Ok(())
    }

    // Keep the suppression marker and its billing ID in the same atomic
    // metadata update as the charge. A fork must inherit both.
    pub(crate) fn uncertain_summary(&mut self, id: SummaryId) -> Result<()> {
        let intent = &self.extra["summary_submission"];
        if let Some(hash) = intent["prompt_hash"].as_str() {
            let key = hash.to_owned();
            self.extra["uncertain_summaries"][key] = intent["id"].clone();
        }
        self.account(&self.record.route.clone(), &Value::Null, Some(id))
    }

    pub(crate) fn summary_pending(&self, hash: &str) -> bool {
        !self.extra["uncertain_summaries"][hash].is_null()
    }
}

#[test]
fn changed_transcript_without_rollback_discards_projection() {
    use super::{OpenMode, Record, Store};
    use crate::config::{RESPONSES, Route};
    let tmp = tempfile::tempdir().unwrap();
    let store = Store(tmp.path().to_owned());
    let route = Route {
        provider: RESPONSES.into(),
        base: "https://example.invalid".into(),
        model: "fixture".into(),
        effort: "high".into(),
        mode: "none".into(),
        key: None,
        gateway: Value::Null,
    };
    let mut record = Record::new(&route, false, store.0.clone(), "").unwrap();
    record.config["context_window"] = json!(250000);
    let mut session = Session::open(&store, &json!({}), record, OpenMode::New, false).unwrap();
    session.meter.begin_compaction();
    let id = session.submit_summary("fixture").unwrap();
    session
        .account(&route, &json!({"cost_usd":0.13}), Some(id))
        .unwrap();
    session.meter.compacted(100000, 20000, false);
    session.save("idle").unwrap();
    let dir = Store(session.dir.0.clone());
    let saved = Record::load(&dir).unwrap();
    assert_eq!(session.meter.meta()["economics"]["active"], 80000);
    drop(session);
    std::fs::remove_file(dir.0.join(super::GOOD)).unwrap();
    dir.write(
        super::TRANSCRIPT,
        br#"{"items":[{"role":"user","content":"replacement"}]}"#,
    )
    .unwrap();
    let reopened = Session::open(&store, &json!({}), saved, OpenMode::Resume, false).unwrap();
    let meta = reopened.meter.meta();
    assert_eq!(meta["economics"]["active"], 0);
    assert!(meta["economics"]["anchor"].is_null());
    assert_eq!(meta["cost_usd"], 0.13);
    assert_eq!(
        reopened.meter.savings().as_deref(),
        Some("Est. extra cost $0.13")
    );
}

#[test]
fn pending_recovery_replays_only_unfinished_work() {
    use super::{OpenMode, PENDING, Record, Store};
    use crate::config::{RESPONSES, Route};
    use std::fs;
    let mut rows = vec![];
    for stage in 0..4 {
        let tmp = tempfile::tempdir().unwrap();
        let store = Store(tmp.path().to_owned());
        let route = Route {
            provider: RESPONSES.into(),
            base: "https://example.invalid".into(),
            model: "fixture".into(),
            effort: "high".into(),
            mode: "none".into(),
            key: None,
            gateway: Value::Null,
        };
        let record = Record::new(&route, false, store.0.clone(), "").unwrap();
        let mut session = Session::open(&store, &json!({}), record, OpenMode::New, false).unwrap();
        let dir = Store(session.dir.0.clone());
        let usage = json!({"input_tokens":50,"output_tokens":3,"cost_usd":0.12});
        let tail = [
            json!({"type":"function_call","call_id":"tool"}),
            json!({"type":"function_call_output","call_id":"tool","output":"saved"}),
        ];
        session.pending(&tail, &usage).unwrap();
        let stamp = dir.read(PENDING, Value::Null).unwrap()["stamp"].clone();
        session.pending(&tail, &usage).unwrap();
        assert_eq!(stamp, dir.read(PENDING, Value::Null).unwrap()["stamp"]);
        // Stop before debit, on either side of journal append, or after
        // receipt clearance but before committing the merged transcript.
        if stage > 0 {
            let journal = dir.0.join(files::JOURNAL);
            let prefix = fs::read(&journal).unwrap();
            session.account(&route, &usage, None).unwrap();
            if stage == 1 {
                fs::write(journal, prefix).unwrap();
            } else if stage == 3 {
                session.save_meta("running").unwrap();
            }
        }
        drop(session);
        for _ in 0..2 {
            let record = Record::load(&dir).unwrap();
            let s = Session::open(&store, &json!({}), record, OpenMode::Resume, false).unwrap();
            let events = fs::read_to_string(dir.0.join(files::JOURNAL)).unwrap();
            let charges: Vec<Value> = events
                .lines()
                .filter_map(|line| serde_json::from_str::<Value>(line).ok())
                .filter(|v| v["type"] == "usage")
                .collect();
            assert_eq!(charges.len(), 1);
            assert_eq!(charges[0]["billing_id"], stamp["id"]);
            assert_eq!(charges[0]["ts"], stamp["ts"]);
            assert!(!dir.0.join(PENDING).exists());
            assert!(s.extra["billing_receipt"].is_null());
            rows.push(vec![
                stage,
                s.meter.meta()["model_calls"].as_u64().unwrap(),
                charges.len() as u64,
                (s.meter.meta()["cost_usd"].as_f64().unwrap() * 100.).round() as u64,
                s.items.iter().filter(|v| v["output"] == "saved").count() as u64,
            ]);
        }
    }
    crate::receipts::observe("pendingBilling.json", &rows);
}
