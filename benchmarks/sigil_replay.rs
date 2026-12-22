//! Drive the real offline Sigil CLI and normalize its observations for Lean.
//!
//! No interpreter imports. The child has neither a usable home nor PATH.

// Rust guideline compliant 2026-08-12

#[path = "sigil/frames.rs"]
mod frames;

use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

struct Cli {
    bin: PathBuf,
    fixtures: PathBuf,
    tmp: tempfile::TempDir,
}

fn number(v: &Value) -> Result<u64> {
    v.as_u64().context("expected number")
}
fn array(v: &Value) -> Result<&Vec<Value>> {
    v.as_array().context("expected array")
}
fn site(v: &Value) -> Result<u64> {
    Ok(match v.as_str() {
        Some("open") => 1,
        Some("turn") => 2,
        Some("context") => 3,
        Some("ask") => 4,
        Some("classify") => 5,
        Some("finish") => 6,
        Some("copy") => 7,
        Some("use") => 8,
        _ => bail!("unexpected visit site"),
    })
}
impl Cli {
    fn call(&self, args: &[&str], status: i32) -> Result<Output> {
        let out = Command::new(&self.bin)
            .env_clear()
            .env("PATH", "")
            .env("HOME", self.tmp.path().join("absent"))
            .current_dir(&self.fixtures)
            .args(args)
            .output()?;
        ensure!(
            out.status.code() == Some(status),
            "unexpected status {} for {args:?}",
            out.status
        );
        ensure!(
            !self.tmp.path().join("absent").exists(),
            "offline invocation opened HOME"
        );
        Ok(out)
    }
    fn execute(&self, row: &Value) -> Result<Vec<u64>> {
        let file = row["file"].as_str().context("missing file")?;
        let input = self.tmp.path().join("input.json");
        let script = self.tmp.path().join("script.json");
        fs::write(&input, serde_json::to_vec(&row["input"])?)?;
        let mut host = json!({});
        for key in ["replies", "grants", "activation_limit", "turn_limit"] {
            if let Some(v) = row.get(key) {
                host[key] = v.clone();
            }
        }
        fs::write(&script, serde_json::to_vec(&host)?)?;
        let expected = &row["expect"];
        let args = [
            "--program",
            file,
            "--input",
            path(&input)?,
            "--script",
            path(&script)?,
        ];
        let code = i32::from(expected["exit"] != "success");
        let out = self.call(&args, code)?;
        ensure!(
            out.stderr.is_empty() && out.stdout == self.call(&args, code)?.stdout,
            "nondeterministic or noisy execution"
        );
        let report: Value = serde_json::from_slice(&out.stdout)?;
        if file == "retry.sgl" {
            self.compare_retry(&report, &host)?;
        }
        ensure!(
            report["exit"] == expected["exit"] && report["calls"] == expected["calls"],
            "wrong terminal observation in {file}"
        );
        if code == 0 {
            let answer = json!({"answer":"answer"});
            ensure!(
                &report["output"] == expected.get("output").unwrap_or(&answer),
                "wrong output in {file}"
            );
        } else {
            ensure!(
                report.get("output").is_none(),
                "failed run published outputs"
            );
        }
        let status = match report["exit"].as_str() {
            Some("success") => 0,
            Some("EmptyReply") => 1,
            Some("TurnLimit") => 2,
            Some("ActivationLimit") => 4,
            Some("SG301") => 301,
            _ => bail!("unknown exit"),
        };
        let calls = number(&report["calls"])?;
        let mut observed = vec![status, calls];
        let mut asks = 0;
        for (idx, v) in array(&report["visits"])?.iter().enumerate() {
            ensure!(number(&v["id"])? == idx as u64 + 1, "nonconsecutive visit");
            let id = site(&v["site"])?;
            if id == 4 {
                asks += 1;
                ensure!(v["outcome"] == "replied", "missing reply");
            }
            observed.push(id);
        }
        ensure!(calls == asks, "call count disagrees with observed visits");
        Ok(observed)
    }
    fn reject(&self, file: &str, code: &str) -> Result<Value> {
        let out = self.call(&["program", "check", file], 2)?;
        ensure!(out.stdout.is_empty(), "rejected graph produced output");
        let error: Value = serde_json::from_slice(&out.stderr)?;
        let s = &error["span"];
        ensure!(
            error["code"] == code
                && number(&s["line"])? > 0
                && number(&s["column"])? > 0
                && number(&s["start"])? <= number(&s["end"])?,
            "wrong diagnostic for {file}"
        );
        Ok(error)
    }
    fn graph(&self, file: &str) -> Result<Value> {
        self.call(&["program", "check", file], 0)?;
        let out = self.call(&["program", "graph", file, "--format", "json"], 0)?;
        let g: Value = serde_json::from_slice(&out.stdout)?;
        ensure!(g["version"] == 0, "wrong language version");
        Ok(g)
    }
    fn topology(&self) -> Result<Vec<Vec<u64>>> {
        let g = self.graph("retry.sgl")?;
        let retry = &g["agents"]["Retry"];
        let mut rows = vec![vec![0, 0, site(&retry["start"])?, 0]];
        for e in array(&retry["edges"])? {
            let src = site(&e["source"]["site"])?;
            let outcome = match e["source"]["name"].as_str() {
                Some("ready") => 1,
                Some("exhausted") => 2,
                Some("replied") => 3,
                Some("cutoff") => 4,
                Some("empty") => 5,
                Some("final") => 6,
                Some("more") => 7,
                _ => bail!("unknown outcome"),
            };
            let target = &e["target"];
            let dst = if target["Success"]
                == json!({"answer":{"Port":{"site":"finish","name":"answer"}}})
            {
                0
            } else if target["Fail"] == "TurnLimit" {
                10
            } else if target["Fail"] == "EmptyReply" {
                11
            } else {
                site(&target["Site"])?
            };
            let guard = match e["guard"].as_str() {
                Some("Always") => 0,
                Some("Otherwise") => 1,
                _ => {
                    let range = &e["guard"]["Range"];
                    ensure!(
                        range["selector"] == json!({"site":"finish","name":"consecutive_empty"})
                            && range["lower"] == 0,
                        "wrong guard selector"
                    );
                    number(&range["upper"])?
                }
            };
            rows.push(vec![src, outcome, dst, guard]);
        }
        rows.sort();
        Ok(rows)
    }
    fn input_limits(&self) -> Result<()> {
        let doc = self.tmp.path().join("boundary.json");
        let file = path(&doc)?;
        for data in [
            r#"{"text":"a","text":"b"}"#,
            r#"{"text":null}"#,
            r#"{"text":[]}"#,
        ] {
            fs::write(&doc, data)?;
            let out = self.call(&["--program", "echo.sgl", "--input", file], 1)?;
            ensure!(
                out.stdout.is_empty() && String::from_utf8_lossy(&out.stderr).contains("SG102"),
                "malformed entry accepted"
            );
        }
        for data in [
            json!({}),
            json!({"text":2}),
            json!({"text":"a","extra":true}),
        ] {
            fs::write(&doc, serde_json::to_vec(&data)?)?;
            let out = self.call(&["--program", "echo.sgl", "--input", file], 1)?;
            let report: Value = serde_json::from_slice(&out.stdout)?;
            ensure!(
                report == json!({"exit":"SG102","calls":0,"visits":[]}),
                "invalid entry started work"
            );
        }
        for (script, exit, visits) in [
            (
                json!({"grants":["model"],"activation_limit":0}),
                "ActivationLimit",
                0,
            ),
            (json!({"grants":["model"],"turn_limit":0}), "TurnLimit", 2),
            (
                json!({"grants":["model"],"turn_limit":1}),
                "ScriptExhausted",
                4,
            ),
            (json!({"grants":["workspace.shell"]}), "SG301", 0),
        ] {
            fs::write(&doc, serde_json::to_vec(&script)?)?;
            let out = self.call(
                &["--program", "retry.sgl", "-p", "test", "--script", file],
                1,
            )?;
            let report: Value = serde_json::from_slice(&out.stdout)?;
            ensure!(
                report["exit"] == exit
                    && report["calls"] == 0
                    && array(&report["visits"])?.len() == visits,
                "unexpected host admission"
            );
        }
        let variant = self.tmp.path().join("maximum.sgl");
        // Exercise the one-past-maximum equality cut and fallback-first order.
        fs::write(
            &variant,
            "sigil 0 agent Max { input x : Nat output x : Nat node n : Identity { value = input.x } start -> n n.done -> fail NotMax otherwise n.done -> success(x = n.value) when n.value == 18446744073709551615 }",
        )?;
        fs::write(&doc, serde_json::to_vec(&json!({"x":u64::MAX}))?)?;
        let out = self.call(&["--program", path(&variant)?, "--input", file], 0)?;
        let report: Value = serde_json::from_slice(&out.stdout)?;
        ensure!(
            number(&report["output"]["x"])? == u64::MAX,
            "truncated guard endpoint"
        );
        Ok(())
    }
    fn boundaries(&self) -> Result<()> {
        let g = self.graph("coder.sgl")?;
        for (name, start, nodes, edges) in [
            ("Coder", "open", 31, 54),
            ("CompactContext", "measure", 11, 21),
        ] {
            let a = &g["agents"][name];
            ensure!(a["start"] == start, "wrong entry site");
            ensure!(
                a["nodes"].as_object().context("nodes")?.len() == nodes
                    && array(&a["edges"])?.len() == edges,
                "{name} inventory changed"
            );
            let out = self.call(
                &["--program", "coder.sgl", "--entry", name, "-p", "test"],
                1,
            )?;
            let report: Value = serde_json::from_slice(&out.stdout)?;
            ensure!(
                report == json!({"exit":"SG302","calls":0,"visits":[]}),
                "unsupported entry attempted work"
            );
        }
        self.reject("brief.sgl", "SG302")?;
        self.call(&["--program", "invalid/cycle.sgl", "-p", "test"], 2)?;
        self.call(&["--program", "echo.sgl", "-p", "test", "--input", "-"], 2)?;
        self.call(&["--program", "echo.sgl", "-p", "test", "--allow-bash"], 2)?;
        let tmp = self.tmp.path().join("variant.sgl");
        let file = path(&tmp)?;
        let retry = fs::read_to_string(self.fixtures.join("retry.sgl"))?;
        for (from, to, code) in [
            ("sigil 0", "sigil 1", "SG001"),
            ("task : Text", "task : Unknown", "SG102"),
            ("needs model", "", "SG301"),
            ("start             -> open", "start -> unknown", "SG101"),
            ("classify.empty    -> finish", "", "SG202"),
            (
                "turn.exhausted    -> fail TurnLimit",
                "turn.exhausted -> context",
                "SG103",
            ),
            ("task = input.task", "task = 3", "SG102"),
            (
                "task = input.task",
                "task = input.task, task = input.task",
                "SG101",
            ),
        ] {
            let changed = retry.replace(from, to);
            ensure!(changed != retry, "stale mutation");
            fs::write(&tmp, changed)?;
            self.reject(file, code)?;
        }
        // Exercise an actual graph edit, not just a fixed Retry implementation.
        fs::write(
            &tmp,
            retry
                .replace("< 3", "< 2")
                .replace("finish.", "settle.")
                .replace("finish   :", "settle   :")
                .replace("-> finish", "-> settle"),
        )?;
        let script = self.tmp.path().join("short.json");
        fs::write(
            &script,
            r#"{"turn_limit":4,"grants":["model"],"replies":["empty","empty","answer"]}"#,
        )?;
        let out = self.call(
            &["--program", file, "-p", "test", "--script", path(&script)?],
            1,
        )?;
        let report: Value = serde_json::from_slice(&out.stdout)?;
        ensure!(
            report["calls"] == 2
                && report["exit"] == "EmptyReply"
                && report["visits"][10]["site"] == "settle",
            "ignored program edit"
        );
        let echo = fs::read_to_string(self.fixtures.join("echo.sgl"))?;
        fs::write(&tmp, echo.replace('\n', "\r\n"))?;
        let out = self.call(&["--program", file, "-p", "λ//"], 0)?;
        ensure!(
            serde_json::from_slice::<Value>(&out.stdout)?["output"]["text"] == "λ//",
            "lost Unicode text"
        );
        Ok(())
    }
}
fn path(p: &Path) -> Result<&str> {
    p.to_str().context("expected UTF-8 path")
}
fn main() -> Result<()> {
    let mut args = env::args_os().skip(1);
    let cli = Cli {
        bin: fs::canonicalize(args.next().context("expected coder binary")?)?,
        fixtures: fs::canonicalize("benchmarks/sigil")?,
        tmp: tempfile::tempdir()?,
    };
    let cases: Value = serde_json::from_slice(&fs::read(cli.fixtures.join("cases.json"))?)?;
    let mut rows = vec![];
    ensure!(
        cases["language"] == "sigil 0"
            && array(&cases["execute"])?.len() == 9
            && array(&cases["reject"])?.len() == 6,
        "fixture inventory changed"
    );
    for row in array(&cases["execute"])? {
        rows.push(cli.execute(row)?);
    }
    for row in array(&cases["reject"])? {
        let error = cli.reject(
            row["file"].as_str().context("filename")?,
            row["code"].as_str().context("code")?,
        )?;
        ensure!(error["witness"] == row["witness"], "wrong counterexample");
        let mut obs = vec![
            error["code"]
                .as_str()
                .and_then(|s| s.strip_prefix("SG"))
                .context("code")?
                .parse()?,
        ];
        if !error["witness"].is_null() {
            obs.push(number(&error["witness"])?);
        }
        rows.push(obs);
    }
    cli.boundaries()?;
    cli.input_limits()?;
    let frames = cli.frames()?;
    let topology = cli.topology()?;
    if let Some(file) = args.next() {
        fs::write(file, serde_json::to_vec(&topology)?)?;
    }
    if let Some(file) = args.next() {
        fs::write(file, serde_json::to_vec(&frames)?)?;
    }
    println!("{}", serde_json::to_string(&rows)?);
    Ok(())
}
