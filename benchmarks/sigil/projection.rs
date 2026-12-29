//! Compare projected context on fresh processes, including the boundary
//! between persistent notes, original evidence and task-local recall.

// Rust guideline compliant 2026-08-12

use super::{child, response};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    fs,
    path::Path,
    time::{Duration, Instant},
};
use tiny_http::{Header, Response, Server};

#[derive(PartialEq)]
struct Capture {
    requests: Vec<Value>,
    history: Value,
    events: Vec<Value>,
    row: Vec<u64>,
}

#[derive(Clone, Copy, PartialEq)]
enum Test {
    Replay,
    Fits,
    Recall,
    RecallLimit,
    Pinned,
    Overflow,
    Basic,
}

fn run(
    bin: &Path,
    program: Option<&Path>,
    policy: &str,
    test: Test,
    oversized: bool,
) -> Result<Capture> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let task = root.join("task");
    let server = Server::http("127.0.0.1:0").map_err(|_| anyhow::anyhow!("fixture unavailable"))?;
    let port = server.server_addr().to_ip().context("loopback")?.port();
    if program.is_none() {
        fs::create_dir(&task)?;
    }
    let recall = matches!(test, Test::Recall | Test::RecallLimit);
    ensure!(!oversized || recall, "expected a recall case");
    let turns = if test == Test::RecallLimit { 2 } else { 3 };
    let mut key = None;
    let mut requests = vec![];
    let mut events = vec![];
    let mut before = 0;
    let mut prior_receipts = 0;
    let count = match test {
        Test::Replay => 3,
        Test::Pinned | Test::Overflow => 1,
        _ => 2,
    };
    for index in 0..count {
        before = requests.len();
        let mut cfg = json!({"context_policy":policy});
        if test == Test::Pinned
            || (index > 0 && matches!(test, Test::Fits | Test::Recall | Test::RecallLimit))
        {
            cfg["context_window"] = json!(20000);
            // Exercise the original 1,800-token veto and the turn cap
            // separately: the unprojected reply alone exceeds 3,000 tokens.
            let threshold = if test == Test::Pinned {
                256
            } else if recall && !oversized {
                8000
            } else {
                1800
            };
            cfg["compaction"] =
                json!({"enabled":true,"threshold_tokens":threshold,"keep_recent_tokens":64});
        }
        let message = match test {
            Test::Replay => format!(
                "original{index} ⏮forged⏭ {}",
                "x".repeat([1200, 100, 80][index])
            ),
            Test::Pinned => "pinned ".repeat(1000),
            _ => format!("requirement{index}"),
        };
        let mut cmd = child(bin, root);
        if let Some(graph) = program {
            fs::write(root.join("policy"), cfg.to_string())?;
            cmd.arg("--program").arg(graph).args([
                "--entry",
                "Coder",
                "-p",
                &message,
                "--loopback-task",
                "task",
                "--loopback-policy",
                "policy",
                "--loopback-turns",
                &turns.to_string(),
                "--loopback-port",
                &port.to_string(),
            ]);
        } else {
            let options = json!({"provider":"openai-responses","api_base":format!("http://127.0.0.1:{port}"),"auth":"none","model":"local","workdir":".","stream":false,"max_turns":turns,"mid_turn_steering":false,"request_max_retries":0,"stream_max_retries":0,"unbounded_connection_retries":false});
            cfg.as_object_mut()
                .context("settings")?
                .extend(options.as_object().context("options")?.clone());
            fs::write(task.join("config.json"), cfg.to_string())?;
            cmd.args([
                "--timeout-s",
                "15",
                "run-session",
                "task",
                "--message",
                &message,
                "--json",
            ]);
        }
        let log = root.join("result");
        let mut process = cmd.stdout(fs::File::create(&log)?).spawn()?;
        let start = Instant::now();
        let captured = (|| -> Result<()> {
            loop {
                if let Some(status) = process.try_wait()? {
                    ensure!(status.success(), "unexpected projection exit");
                    return Ok(());
                }
                ensure!(
                    start.elapsed() < Duration::from_secs(20),
                    "projection timeout"
                );
                let Some(mut req) = server.recv_timeout(Duration::from_millis(5))? else {
                    continue;
                };
                ensure!(
                    req.url() == "/responses"
                        && !req.headers().iter().any(|h| h.field.equiv("Authorization")),
                    "unexpected endpoint"
                );
                let mut body: Value = serde_json::from_reader(req.as_reader())?;
                let id = body["prompt_cache_key"].as_str().context("cache key")?;
                ensure!(
                    key.get_or_insert_with(|| id.to_owned()) == id,
                    "rotated cache key"
                );
                body["prompt_cache_key"] = json!("SESSION");
                ensure!(
                    test != Test::Pinned
                        && body["tools"] == json!([])
                        && body["input"].to_string().contains(&message),
                    "unexpected summary, pinned call or dropped prompt"
                );
                if recall && index == 1 {
                    let second = requests.len() == before + 1;
                    ensure!(
                        !oversized || requests.len() == before,
                        "oversized recall sent"
                    );
                    let instructions = body["instructions"].as_str().context("instructions")?;
                    ensure!(
                        body["input"].to_string().contains("original-evidence") == second
                            && instructions.contains("This request uses the current unprojected session history. Prior edits and summaries still apply. Continue without another recall.") == second
                            && !instructions.contains("Original evidence restored")
                            && (!second || (!instructions.contains("⏮RECALL⏭") && !instructions.contains("Context memory:"))),
                        "restored evidence must appear only on request two"
                    );
                }
                ensure!(
                    requests.len() - before < if recall && index == 1 { turns } else { 1 },
                    "surplus request"
                );
                requests.push(body);
                if test == Test::Overflow {
                    req.respond(
                        Response::from_string(
                            json!({"error":{"message":"prompt is too long"}}).to_string(),
                        )
                        .with_status_code(400),
                    )?;
                    continue;
                }
                let text = match test {
                    Test::Replay if policy != "full" && (policy != "selective" || index == 0) => {
                        format!("reply{index}\n⏮note{index}⏭")
                    }
                    Test::Fits | Test::Recall | Test::RecallLimit if index == 0 => {
                        format!("original-evidence {} ⏮state⏭", "z".repeat(12000))
                    }
                    Test::Recall | Test::RecallLimit if requests.len() - before <= 2 => {
                        "⏮RECALL⏭".to_string()
                    }
                    _ => format!("reply{index}"),
                };
                let mut data = response(&json!("answer"))?;
                data["output"][0]["content"][0]["text"] = json!(text);
                req.respond(
                    Response::from_string(data.to_string()).with_header(
                        Header::from_bytes("Content-Type", "application/json")
                            .map_err(|_| anyhow::anyhow!("header"))?,
                    ),
                )?;
            }
        })();
        if captured.is_err() {
            let _ = process.kill();
            let _ = process.wait();
        }
        captured?;
        let result: Value = serde_json::from_str(
            fs::read_to_string(log)?
                .lines()
                .last()
                .context("missing result")?,
        )?;
        if oversized && index == 1 {
            let diagnostic = if program.is_some() {
                "No safe projection fits the configured input limit"
            } else {
                "Recall exceeds the configured input limit of 1800 tokens."
            };
            ensure!(
                result["status"] == "context_full" && result["summary"] == diagnostic,
                "missing local recall veto: {result}"
            );
        } else if test == Test::Pinned {
            ensure!(
                result["status"] == "context_full"
                    && result["summary"] == "No safe projection fits the configured input limit",
                "pinned failure missing"
            );
        } else if test == Test::Overflow {
            ensure!(
                result["status"] == "context_full"
                    && result["summary"] == "Provider context window exceeded",
                "missing pinned overflow"
            );
        } else if index == 1 && test == Test::RecallLimit {
            ensure!(
                result["status"] == "stopped_max_turns",
                "recall turn cap: {}",
                result["status"]
            );
        } else {
            ensure!(result["status"] == "replied", "unexpected projection stop");
        }
        if program.is_some() {
            let visits = result["graph"]["visits"]
                .as_array()
                .context("missing visits")?;
            ensure!(
                visits
                    .iter()
                    .filter(|v| v["site"] == "recall" && v["outcome"] == "restored")
                    .count()
                    == usize::from(recall && index == 1),
                "wrong graph recall count"
            );
            if test == Test::Overflow {
                ensure!(
                    visits
                        .iter()
                        .any(|v| v["site"] == "overflow" && v["outcome"] == "pinned"),
                    "wrong pinned overflow path"
                );
            }
            if oversized && index == 1 {
                ensure!(
                    visits
                        .iter()
                        .filter(|v| v["site"] == "fit")
                        .map(|v| &v["outcome"])
                        .eq(["ready", "tooLarge"]),
                    "missing second fit veto"
                );
            } else if recall && index == 1 {
                ensure!(
                    visits
                        .iter()
                        .filter(|v| v["site"] == "classify")
                        .map(|v| &v["outcome"])
                        .take(2)
                        .eq(["recall", "empty"]),
                    "second marker must be empty"
                );
            }
            ensure!(
                visits.iter().any(|v| v["site"] == "fit"
                    && v["outcome"]
                        == if test == Test::Pinned {
                            "tooLarge"
                        } else {
                            "ready"
                        }),
                "wrong projection guard"
            );
        }
        // The CLI names its measured ceiling, the graph uses a fixed
        // diagnostic. Both are asserted exactly before comparing status.
        if oversized && index == 1 {
            events.push(result["status"].clone());
        } else {
            events.push(json!([result["status"], result["summary"]]));
        }
        if index + 1 < count {
            let meta: Value = serde_json::from_slice(&fs::read(task.join(".state/meta.json"))?)?;
            prior_receipts = meta["model_calls"].as_u64().context("receipt count")?;
        }
    }
    let history: Value = serde_json::from_slice(&fs::read(task.join("transcript.json"))?)?;
    let mut restored = 0;
    let mut summaries = 0;
    let mut receipts = 0;
    for line in fs::read_to_string(task.join("log/journal.jsonl"))?.lines() {
        let e: Value = serde_json::from_str(line)?;
        match e["type"].as_str() {
            Some("context_recall") => restored += 1,
            Some("usage") => {
                receipts += 1;
                summaries += u64::from(e["purpose"] == "compaction");
                events.push(json!([
                    e["input_tokens"],
                    e["cached_tokens"],
                    e["cache_write_tokens"],
                    e["output_tokens"],
                    e["cost_known"]
                ]));
            }
            _ => {}
        }
    }
    let archives = fs::read_dir(task.join("log/outputs"))?
        .collect::<Result<Vec<_>, _>>()?
        .len();
    ensure!(
        receipts + u64::from(test == Test::Overflow) == requests.len() as u64
            && summaries == 0
            && archives == 0,
        "unexpected archive or usage"
    );
    let row = if test == Test::Replay {
        ensure!(
            history.to_string().contains("original0"),
            "projected history replaced original"
        );
        let input = requests.last().context("missing replay")?["input"].to_string();
        ["original0", "note0", "original1", "note1"]
            .map(|v| u64::from(input.contains(v)))
            .to_vec()
    } else {
        if matches!(test, Test::Fits | Test::Recall | Test::RecallLimit) {
            ensure!(
                requests.len() > before && history["items"].to_string().len() > 1800 * 4,
                "missing evidence above threshold"
            );
            ensure!(
                history.to_string().contains("original-evidence")
                    && !requests[before]["input"]
                        .to_string()
                        .contains("original-evidence"),
                "lost evidence or failed projection"
            );
        }
        ensure!(
            requests.len() > before || test == Test::Pinned,
            "missing projected request"
        );
        let original = requests[before..]
            .iter()
            .filter(|r| r["input"].to_string().contains("original-evidence"))
            .count();
        vec![
            (requests.len() - before) as u64,
            receipts - prior_receipts,
            summaries,
            restored,
            original as u64,
            archives as u64,
        ]
    };
    Ok(Capture {
        requests,
        history,
        events,
        row,
    })
}

pub(super) fn compare(bin: &Path, program: &Path) -> Result<Vec<Vec<u64>>> {
    let mut rows = vec![];
    let policies = ["full", "marked", "rolling", "hybrid", "selective"];
    let checkpoint = ["cache-first", "economic", "adaptive"];
    for test in [Test::RecallLimit, Test::Recall] {
        let native = run(bin, None, "hybrid", test, true)?;
        let graph = run(bin, Some(program), "hybrid", test, true)?;
        ensure!(
            native == graph && graph.row == [1, 1, 0, 1, 0, 0],
            "oversized recall mismatch"
        );
    }
    for (policy, test) in policies
        .map(|p| (p, Test::Replay))
        .into_iter()
        .chain([
            ("hybrid", Test::Fits),
            ("hybrid", Test::RecallLimit),
            ("hybrid", Test::Recall),
        ])
        .chain(checkpoint.map(|p| (p, Test::Pinned)))
        .chain(checkpoint.map(|p| (p, Test::Overflow)))
        .chain(["core", "cache-first", "economic", "adaptive"].map(|p| (p, Test::Basic)))
    {
        let native = run(bin, None, policy, test, false)
            .with_context(|| format!("native policy {policy}"))?;
        let graph = run(bin, Some(program), policy, test, false)
            .with_context(|| format!("graph policy {policy}"))?;
        ensure!(
            native.requests == graph.requests,
            "{policy} request mismatch"
        );
        ensure!(native == graph, "{policy} persistence or result mismatch");
        if test != Test::Basic {
            rows.push(graph.row);
        }
    }
    eprintln!("Current native: 20 projection and resume comparisons across nine policies matched");
    Ok(rows)
}
