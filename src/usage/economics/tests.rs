//! Check economic evidence across provider responses and persisted snapshots.

// Rust guideline compliant 2026-08-12

use super::Meter;
use crate::auth::Store;
use serde_json::{Value, json};

fn snapshot(meter: &Meter) -> Vec<u64> {
    let state = meter.meta();
    let ledger = &state["economics"];
    let mut row = ["attempts", "summary_calls", "compacted", "removed"]
        .map(|key| ledger[key].as_u64().unwrap())
        .to_vec();
    row.extend([
        u64::from(ledger["summaries"].is_u64()),
        ledger["summaries"].as_u64().unwrap_or_default(),
        u64::from(ledger["estimated"] == true),
    ]);
    row
}

#[test]
fn summary_evidence_recovery_and_route_changes() {
    let temp = tempfile::tempdir().unwrap();
    let store = Store(temp.path().to_owned());
    let settings = json!({"context_window": 250000,"pricing_per_token":{
        "per_million":[10,2,12,30],"long_above":100000,"long":[20,4,24,40]}});
    let new = |model| Meter::new(&store, model, &settings);
    let mut m = new("first");
    let usage =
        |n| json!({"input_tokens":n,"input_tokens_details":{"cached_tokens":0},"output_tokens":0});
    m.record(&usage(99000), false);
    m.begin_compaction();
    let stale = m.summary_id();
    m.begin_compaction();
    let quoted = json!({"input_tokens":10000,"output_tokens":1000,"cost_usd":0.031});
    assert!(m.record_summary(stale, &quoted).is_none());
    let mut rows = vec![snapshot(&m)];
    let id = m.summary_id();
    assert_eq!(m.record_summary(id, &quoted).unwrap().cost, Some(0.031));
    rows.push(snapshot(&m));
    assert!(m.record_summary(id, &quoted).is_none());
    rows.push(snapshot(&m));
    assert_eq!(m.calls(), 2);
    assert_eq!(m.known_cost(), Some(1.021));
    assert_eq!(m.compacted(99000, 88000), "Compaction cost $0.031");
    rows.push(snapshot(&m));
    let saved: Value = serde_json::from_slice(&serde_json::to_vec(&m.meta()).unwrap()).unwrap();
    for model in ["first", "other"] {
        let mut restored = new(model);
        restored.resume(&saved, &[]);
        rows.push(snapshot(&restored));
        assert_eq!(restored.economics_report(), m.economics_report());
        restored.record(&usage(98000), false);
        rows.push(snapshot(&restored));
        assert_eq!(restored.known_cost(), Some(2.001));
    }
    for path in [
        "/economics_version",
        "/economics/missing",
        "/economics/removed",
        "/economics/summaries",
        "/cost_usd",
        "/output_tokens",
        "/cache_write_tokens",
    ] {
        let mut bad = saved.clone();
        *bad.pointer_mut(path).unwrap() = json!(42);
        let mut restored = new("first");
        restored.resume(&bad, &[]);
        assert_eq!(restored.meta()["economics"]["removed"], 0, "{path}");
        assert_eq!(super::saved_cache_ratio(&bad), None, "{path}");
        rows.push(snapshot(&restored));
    }
    let mut failed = new("first");
    failed.begin_compaction();
    failed
        .record_summary(failed.summary_id(), &Value::Null)
        .unwrap();
    rows.push(snapshot(&failed));
    let mut restored = new("first");
    restored.resume(&failed.meta(), &[]);
    assert!(
        restored
            .economics_report()
            .contains("Compactions 0 / 1 attempt · 1 summary call")
    );
    assert!(restored.economics_report().contains("Summary cost unknown"));
    assert_eq!(restored.limit_cost(), None);
    restored.begin_compaction();
    restored
        .record_summary(restored.summary_id(), &quoted)
        .unwrap();
    assert_eq!(restored.limit_cost(), None);
    rows.push(snapshot(&restored));
    let mut chained = new("first");
    chained.record(&usage(100000), false);
    for (before, after) in [(100000, 50000), (90000, 80000)] {
        chained.begin_compaction();
        chained
            .record_summary(chained.summary_id(), &usage(1000))
            .unwrap();
        chained.compacted(before, after);
        rows.push(snapshot(&chained));
    }
    let mut resumed = new("first");
    resumed.resume(&chained.meta(), &[]);
    resumed.record(&usage(85000), false);
    assert_eq!(resumed.economics.removed, 60000);
    rows.push(snapshot(&resumed));
    let mut estimated = new("first");
    estimated.record(&usage(99000), false);
    estimated.begin_compaction();
    estimated
        .record_summary(
            estimated.summary_id(),
            &json!({"input_tokens":10000,"output_tokens":1000}),
        )
        .unwrap();
    assert_eq!(estimated.compacted(99000, 88000), "Compaction cost ≈$0.130");
    assert_eq!(estimated.known_cost(), Some(1.12));
    rows.push(snapshot(&estimated));
    resumed.resume(&estimated.meta(), &[]);
    assert!(resumed.economics_report().contains("Summary cost ≈$0.130"));
    rows.push(snapshot(&resumed));
    let mut equal = Meter::new(
        &store,
        "first",
        &json!({"context_window":250000,"pricing_per_token":{"per_million":[10,10,12,30]}}),
    );
    equal.record(&usage(99000), false);
    equal.begin_compaction();
    equal
        .record_summary(
            equal.summary_id(),
            &json!({"input_tokens":10000,"output_tokens":1000}),
        )
        .unwrap();
    assert_eq!(equal.compacted(99000, 86000), "Compaction cost $0.130");
    equal.set_auth(Some("chatgpt"));
    assert_eq!(equal.batch_expense(), "Compaction API cost $0.130");
    rows.push(snapshot(&equal));
    crate::receipts::observe("economicRecovery.json", &rows);
}

#[test]
fn unpublished_cache_rates_leave_cost_unknown() {
    let temp = tempfile::tempdir().unwrap();
    let store = Store(temp.path().to_owned());
    for (read, write, available) in [
        (None, Some(true), false),
        (Some(false), Some(true), false),
        (Some(true), Some(true), true),
        (Some(true), None, false),
        (Some(true), Some(false), false),
    ] {
        let mut tier =
            json!({"input":0.00001,"output":0.00002,"cached_input":0.0,"cache_write":0.00001});
        if let Some(flag) = read {
            tier["read_published"] = json!(flag);
        }
        if let Some(flag) = write {
            tier["write_published"] = json!(flag);
        }
        let data = json!({"models":{"custom":{"pricing":tier}}});
        store
            .write("models.json", data.to_string().as_bytes())
            .unwrap();
        let mut meter = Meter::new(&store, "custom", &Value::Null);
        meter.record(
            &json!({"input_tokens":10000,"output_tokens":0,
            "input_tokens_details":{"cached_tokens":5000,"cache_write_tokens":1000}}),
            false,
        );
        assert_eq!(meter.cache_ratio().as_deref(), Some("50%"));
        assert_eq!(meter.known_cost().is_some(), available);
    }
    let data = json!({"models":{"custom":{"pricing":{"input":0.00001,"output":0.00002}}}});
    store
        .write("models.json", data.to_string().as_bytes())
        .unwrap();
    for (read, write) in [(10000, 0), (5000, 0), (0, 1000)] {
        let mut meter = Meter::new(&store, "custom", &Value::Null);
        meter.record(
            &json!({"input_tokens":10000,"output_tokens":0,
            "input_tokens_details":{"cached_tokens":read,"cache_write_tokens":write}}),
            false,
        );
        assert_eq!(meter.limit_cost(), None);
        assert_eq!(meter.known_cost(), None);
    }
    let mut m = Meter::new(&store, "legacy", &Value::Null);
    for (hits, label) in [(0, None), (250, Some("≥25%"))] {
        let old =
            json!({"model_calls":1,"input_tokens":1000,"output_tokens":0,"cached_tokens":hits});
        m.resume(&old, &[]);
        assert_eq!(m.cache_ratio().as_deref(), label);
        assert_eq!(super::saved_cache_ratio(&old).as_deref(), label);
        assert!(super::missing_reads(&old));
    }
}

#[test]
fn legacy_ledger_keeps_cache_and_charges_only() {
    // A version 1 snapshot with reordered keys and the original checksum.
    let mut meta = json!({
        "economics_version":1,"economics_scope":["fixture","first"],"turn":1,
        "model_calls":2,"input_tokens":11000,"output_tokens":0,"cached_tokens":5000,
        "cache_write_tokens":0,"reasoning_tokens":0,"cost_usd":0.07,"cost_known":true,
        "usage_complete":true,"economics_checksum":"cf39d89f06c8e00a21fc68f99cbdb29882c247bbd713a1238e8d0311727e4d02",
        "economics":{
            "calls":2,"read":5000,"input":11000,"missing":0,"summaries":10000000000_u64,
            "ordinary":{"paid":60000000000_u64,"baseline":100000000000_u64,"uncached":100000000000_u64},
            "attempts":1,"summary_calls":1,"compacted":1,"removed":2000,"active":2000,
            "anchor":10000,"last_read":null
        }
    });
    let temp = tempfile::tempdir().unwrap();
    let mut m = Meter::new(&Store(temp.path().to_owned()), "first", &Value::Null);
    m.resume(&meta, &[]);
    assert_eq!(m.cache_ratio().as_deref(), Some("45.5%"));
    assert_eq!(m.known_cost(), Some(0.07));
    assert!(m.economics_report().ends_with("Summary cost $0.010"));
    let upgraded = m.meta();
    assert_eq!(upgraded["economics_version"], 2);
    for key in ["ordinary", "active", "anchor", "last_read"] {
        assert!(upgraded["economics"].get(key).is_none());
    }
    // Reopen the serialized upgrade on a different model. A broken v2 seal
    // would turn measured hits into a lower bound and lose summary evidence.
    let path = temp.path().join("meta.json");
    std::fs::write(&path, serde_json::to_vec(&upgraded).unwrap()).unwrap();
    let saved = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    let mut reopened = Meter::new(&Store(temp.path().to_owned()), "other", &Value::Null);
    reopened.resume(&saved, &[]);
    assert_eq!(reopened.economics_report(), m.economics_report());
    assert_eq!(reopened.meta()["economics"], upgraded["economics"]);
    assert_eq!(reopened.limit_cost(), Some(0.07));
    let mut rows = Vec::new();
    for (source, meter) in [(&meta, &m), (&saved, &reopened)] {
        let mut row = vec![
            source["economics_version"].as_u64().unwrap(),
            (meter.known_cost().unwrap() * 1_000_000.).round() as u64,
            meter.economics.input,
            meter.economics.read,
            meter.economics.missing.unwrap(),
        ];
        row.extend(snapshot(meter));
        row.extend(meter.cache_ratio().unwrap().chars().map(u64::from));
        rows.push(row);
    }
    meta["economics"]["active"] = json!(0);
    assert_eq!(super::saved_cache_ratio(&meta).as_deref(), Some("≥45.4%"));
    for forecast in [
        "net savings next step $0.020",
        "net extra cost next step $0.010",
        "break-even next step",
    ] {
        let old = json!({
            "tokens_before":10000, "estimated_tokens_after":8000,
            "economics":format!("Compaction cost $0.010 · Est. {forecast} (cold cache)")
        });
        let note = crate::history::compaction_note(&old);
        assert!(note.ends_with("Compaction cost $0.010"));
        rows.push(note.chars().map(u64::from).collect());
    }
    crate::receipts::observe("legacyLedger.json", &rows);
}
