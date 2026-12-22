//! External process checks for composition and the shared summary graph.

// Rust guideline compliant 2026-08-12

use super::{Cli, array, number, path};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::fs;

impl Cli {
    fn scripted(&self, file: &str, entry: &str, script: &Value, exit: &str) -> Result<Value> {
        let fixture = self.tmp.path().join("host.json");
        fs::write(&fixture, serde_json::to_vec(script)?)?;
        let args = [
            "--program",
            file,
            "--entry",
            entry,
            "-p",
            "test",
            "--script",
            path(&fixture)?,
        ];
        let status = i32::from(exit != "success");
        let out = self.call(&args, status)?;
        ensure!(
            out.stderr.is_empty() && out.stdout == self.call(&args, status)?.stdout,
            "unstable frame replay"
        );
        let result: Value = serde_json::from_slice(&out.stdout)?;
        ensure!(
            result["exit"] == exit && result.get("output").is_some() == (status == 0),
            "wrong frame exit in {entry}"
        );
        let visits = array(&result["visits"])?;
        for (i, v) in visits.iter().enumerate() {
            let frame = number(&v["frame"])?;
            ensure!(
                number(&v["id"])? == i as u64 + 1 && frame <= i as u64,
                "invalid visit parent"
            );
            if frame == 0 {
                ensure!(v["agent"] == entry, "wrong root agent");
            }
        }
        Ok(result)
    }
    // Compare the common boundaries, not internal visits: each composite
    // adds a ticket, so activation counts should deliberately differ.
    pub(super) fn compare_retry(&self, flat: &Value, script: &Value) -> Result<()> {
        let nested = self.scripted(
            "nested-retry.sgl",
            "NestedRetry",
            script,
            flat["exit"].as_str().context("exit")?,
        )?;
        fn project(result: &Value) -> Result<Value> {
            let mut projected = result.clone();
            projected["visits"] = Value::Array(
                array(&result["visits"])?
                    .iter()
                    .filter(|v| {
                        matches!(
                            v["site"].as_str(),
                            Some("open" | "turn" | "ask" | "classify" | "finish")
                        )
                    })
                    .map(|v| json!([v["site"], v["outcome"]]))
                    .collect(),
            );
            Ok(projected)
        }
        ensure!(
            project(flat)? == project(&nested)?,
            "nested and flat Retry disagree"
        );
        Ok(())
    }
    pub(super) fn frames(&self) -> Result<Vec<Vec<u64>>> {
        let mut rows = vec![];
        let script = json!({"turn_limit":2,"grants":["model"],"replies":["empty","answer"]});
        for (fuel, limit, grant, empty, exit) in [
            (15, 2, true, false, "success"),
            (15, 1, true, false, "TurnLimit"),
            (5, 2, true, false, "ActivationLimit"),
            (6, 2, true, false, "ActivationLimit"),
            (15, 2, false, false, "SG301"),
            (15, 2, true, true, "ScriptExhausted"),
        ] {
            let mut cfg = script.clone();
            cfg["activation_limit"] = json!(fuel);
            cfg["turn_limit"] = json!(limit);
            if !grant {
                cfg["grants"] = json!([]);
            }
            if empty {
                cfg["replies"] = json!([]);
            }
            let r = self.scripted("nested-retry.sgl", "NestedRetry", &cfg, exit)?;
            if exit == "success" {
                ensure!(
                    r["output"] == json!({"answer":"answer"}),
                    "lost child reply"
                );
            }
            let status = match r["exit"].as_str() {
                Some("success") => 0,
                Some("TurnLimit") => 2,
                Some("ActivationLimit") => 4,
                Some("ScriptExhausted") => 5,
                Some("SG301") => 301,
                _ => anyhow::bail!("unknown nested exit"),
            };
            let mut row = vec![status, number(&r["calls"])?];
            let visits = array(&r["visits"])?;
            for v in visits {
                let frame = number(&v["frame"])?;
                if frame > 0 {
                    let caller = &visits[frame as usize - 1];
                    ensure!(
                        (v["agent"] == "Fetch" && caller["site"] == "invoke")
                            || (v["agent"] == "RequestText" && caller["site"] == "request"),
                        "wrong child call site"
                    );
                }
                if matches!(v["site"].as_str(), Some("invoke" | "request")) {
                    ensure!(
                        v["outcome"] == if fuel == 5 || empty { "failed" } else { "done" },
                        "bad return from child"
                    );
                }
                row.push(frame);
            }
            rows.push(row);
        }
        // Exercise the exact coding subgraph, not a hand-transcribed copy.
        let probe = self.tmp.path().join("probe.sgl");
        let source = fs::read_to_string(self.fixtures.join("coder.sgl"))?;
        let wrapper = fs::read_to_string(self.fixtures.join("summary-probe.sgl.in"))?;
        fs::write(&probe, source + &wrapper)?;
        let file = path(&probe)?;
        let cfg = json!({"turn_limit":1,"grants":["model"],"summary":{"over_limit":true,"projection_fits":false,"parts":["ok","ok"],"smaller":true,"transcript_matches":true}});
        let sites = [
            "measure", "plan", "check", "chunk", "admit", "send", "settle", "append", "validate",
            "commit", "failed",
        ];
        for (parts, smaller, same, fits) in [
            (vec!["ok", "ok"], true, true, false),
            (vec!["ok", "pending"], true, true, false),
            (vec!["ok", "denied"], true, true, false),
            (vec!["ok", "lost"], true, true, false),
            (vec!["ok", "invalid"], true, true, false),
            (vec!["ok"], false, true, false),
            (vec!["ok"], true, false, false),
            (vec!["ok"], true, true, true),
            (vec![], true, true, false),
        ] {
            let mut host = cfg.clone();
            let s = &mut host["summary"];
            s["parts"] = json!(parts);
            s["smaller"] = json!(smaller);
            s["transcript_matches"] = json!(same);
            s["projection_fits"] = json!(fits);
            let r = self.scripted(file, "SummaryProbe", &host, "success")?;
            let visits = array(&r["visits"])?;
            ensure!(
                r["calls"] == 0
                    && visits.len() >= 6
                    && visits[3]["site"] == "probe"
                    && visits[3]["outcome"] == "done"
                    && visits.last().context("missing parent")?["site"] == "inspect",
                "wrong summary boundary"
            );
            let counts = &r["summary"];
            let changed = r["output"]["changed"].as_bool().context("missing report")?;
            let mut row = vec![
                u64::from(changed),
                number(&counts["sent"])?,
                number(&counts["reported"])?,
                number(&counts["archives"])?,
            ];
            for v in &visits[4..visits.len() - 1] {
                ensure!(
                    v["agent"] == "CompactContext" && v["frame"] == 4,
                    "summary escaped its frame"
                );
                row.push(
                    1 + sites
                        .iter()
                        .position(|site| v["site"] == *site)
                        .context("unknown summary site")? as u64,
                );
            }
            rows.push(row);
        }
        let mut interrupted = cfg.clone();
        interrupted["activation_limit"] = json!(10);
        let r = self.scripted(file, "SummaryProbe", &interrupted, "ActivationLimit")?;
        ensure!(
            r["summary"] == json!({"sent":1,"reported":0,"archives":0})
                && r["visits"][3]["outcome"] == "failed",
            "unsettled send was erased or committed"
        );
        let unsupported = self.scripted(file, "SummaryProbe", &script, "SG302")?;
        ensure!(
            unsupported["visits"] == json!([]),
            "unsupported descendant ran"
        );
        let coder = self.scripted(file, "Coder", &cfg, "SG302")?;
        ensure!(
            coder["visits"] == json!([]),
            "summary script unlocked Coding"
        );
        // Opt in to the scripted Full host on the original input file. A
        // real child return must precede the cost recheck and main attempt.
        let mut full = cfg.clone();
        full["profile"] = json!("full");
        full["replies"] = json!(["answer"]);
        let run = self.scripted("coder.sgl", "Coder", &full, "success")?;
        ensure!(
            run["summary"] == json!({"sent":2,"reported":2,"archives":1}) && run["calls"] == 1,
            "summary and main counters mixed"
        );
        let visits = array(&run["visits"])?;
        let order: Vec<_> = visits
            .iter()
            .filter_map(|v| v["site"].as_str())
            .filter(|s| matches!(*s, "send" | "commit" | "recheck" | "ask"))
            .collect();
        ensure!(
            order == ["send", "send", "commit", "recheck", "ask"],
            "main request did not follow summary commit"
        );
        let variant = self.tmp.path().join("twice.sgl");
        let source = fs::read_to_string(self.fixtures.join("coder.sgl"))?;
        let edited = source.replace(
            "final.ready       -> queue",
            "final.ready -> final when host.turn_limit < 2\n    final.ready -> queue otherwise",
        );
        ensure!(source != edited, "stale finalization mutation");
        fs::write(&variant, edited)?;
        let duplicate = self.scripted(path(&variant)?, "Coder", &full, "SG103")?;
        ensure!(duplicate["calls"] == 1, "reopened the turn");
        full["summary"]["projection_fits"] = json!(true);
        let invalid = self.scripted("coder.sgl", "Coder", &full, "SG102")?;
        ensure!(
            invalid["visits"] == json!([]),
            "Full accepted a projected context"
        );
        self.child_boundaries(&script)?;
        self.depth_boundary()?;
        Ok(rows)
    }
    fn depth_boundary(&self) -> Result<()> {
        use std::fmt::Write;
        let file = self.tmp.path().join("depth.sgl");
        let mut source = String::from("sigil 0\n");
        let mut kind = String::from("Identity");
        for i in 1..=65 {
            writeln!(
                source,
                "agent A{i} {{ input value : Text output value : Text node n : {kind} {{ value = input.value }} start -> n n.done -> success(value = n.value) }}"
            )?;
            kind = format!("A{i}");
            if i == 64 {
                fs::write(&file, &source)?;
                let r = self.scripted(
                    path(&file)?,
                    &kind,
                    &json!({"activation_limit":64}),
                    "success",
                )?;
                ensure!(
                    r["output"]["value"] == "test"
                        && array(&r["visits"])?.len() == 64
                        && array(&r["visits"])?
                            .iter()
                            .enumerate()
                            .all(|(i, v)| v["frame"] == i),
                    "bad return at maximum depth"
                );
            }
        }
        fs::write(&file, source)?;
        self.reject(path(&file)?, "SG001")?;
        Ok(())
    }
    fn child_boundaries(&self, script: &Value) -> Result<()> {
        let file = self.tmp.path().join("child.sgl");
        let name = path(&file)?;
        let source = fs::read_to_string(self.fixtures.join("nested-retry.sgl"))?;
        fs::write(
            &file,
            source.replace(
                "context = input.view",
                "context = input.view, tools = host.permitted_tools",
            ),
        )?;
        let r = self.scripted(name, "NestedRetry", script, "SG302")?;
        ensure!(
            r["visits"] == json!([]),
            "unsupported grandchild started work"
        );
        fs::write(&file, source.replacen("needs model", "needs model?", 1))?;
        self.reject(name, "SG301")?;
        fs::write(
            &file,
            source.replace("view = view.view", "view = turn.current"),
        )?;
        self.reject(name, "SG101")?;
        fs::write(&file,source.replace("ask.replied -> success(reply = ask.reply)","ask.replied -> fail ChildFailed when host.turn_limit < 3\n ask.replied -> success(reply = ask.reply) otherwise"))?;
        let result = self.scripted(name, "NestedRetry", script, "ChildFailed")?;
        ensure!(
            result["calls"] == 1
                && array(&result["visits"])?.len() == 6
                && result["visits"][2]["outcome"] == "failed"
                && result["visits"][4]["outcome"] == "failed",
            "child failure did not propagate"
        );
        // Sibling invocations reuse both site names and output keys.
        fs::write(
            &file,
            r#"sigil 0
agent Pair {
    input task : Text output first : Text output last : Text
    node copy : Echo { x = input.task }
    node other : Echo { x = "second" }
    start -> copy
    copy.done -> other
    other.done -> success(first = copy.y, last = other.y)
}
agent Echo {
    input x : Text output y : Text
    node copy : Identity { value = input.x }
    start -> copy
    copy.done -> success(y = copy.value)
}"#,
        )?;
        let pair = self.scripted(name, "Pair", &json!({"activation_limit":4}), "success")?;
        ensure!(
            pair["output"] == json!({"first":"test","last":"second"}),
            "sibling leaked a binding"
        );
        Ok(())
    }
}
