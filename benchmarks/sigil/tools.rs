//! Exercise fixed tool operations with real CLI processes and private task
//! directories. Kill after visible output but before durable completion.

// Rust guideline compliant 2026-08-12

use super::{Mode, child};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    fs,
    path::Path,
    process::Command,
    time::{Duration, Instant},
};
use tiny_http::{Header, Response, Server};

const CASES: [&str; 12] = [
    "ordered",
    "cutoff",
    "partial",
    "invalid",
    "duplicate",
    "reused",
    "limit",
    "denied",
    "crash",
    "prefix",
    "cancel",
    "write-failure",
];
const REPAIRS: [&str; 10] = [
    "reason",
    "repeat-reason",
    "no-reason",
    "rollback",
    "strip",
    "bad-input",
    "rollback-limit",
    "no-image",
    "refusal",
    "malformed",
];
const PAUSE: &str = "printf alpha; exec /bin/sleep 1";

pub(super) fn call(id: &str, cmd: &str) -> Value {
    json!({"type":"function_call","call_id":id,"name":"bash","arguments":json!({"command":cmd,"description":"Run the fixed local fixture operation"}).to_string()})
}
// Inject an edit while the first tool response is still in flight. The
// accepted revision must acquire the new result even when restored later.
fn repair_reply(case: &str, n: usize, path: &Path) -> Result<(u16, Value)> {
    ensure!(n < 3, "surplus repair request");
    let mut data = super::response(&json!("answer"))?;
    if n == 0 {
        if matches!(case, "rollback" | "strip" | "bad-input" | "rollback-limit") {
            let edit = json!({"items":[{"role":"user","content":[{"type":"input_text","text":"edited"},{"type":"input_image","image_url":"data:image/png;base64,YQ=="}]}]});
            fs::write(path, edit.to_string())?;
        }
        let a = call("a", "printf alpha");
        data["output"] = if matches!(case, "reason" | "repeat-reason") {
            json!([{"type":"reasoning","encrypted_content":"fixture"},a])
        } else {
            json!([a])
        };
    } else if n == 1 || case == "repeat-reason" {
        let code = match case {
            "reason" | "repeat-reason" | "no-reason" => "invalid_encrypted_content",
            "bad-input" => "invalid_input",
            "refusal" | "malformed" => {
                return Ok((
                    200,
                    super::response(&json!(if case == "refusal" {
                        "refusal"
                    } else {
                        "invalid"
                    }))?,
                ));
            }
            _ => "invalid_image",
        };
        return Ok((
            if case == "strip" { 422 } else { 400 },
            json!({"error":{"message":code,"code":code}}),
        ));
    }
    Ok((200, data))
}
fn response(case: &str, n: usize) -> Result<Value> {
    ensure!(n < 2, "surplus tool request");
    let mut data = super::response(&json!("answer"))?;
    if n == 1 && case != "reused" {
        return Ok(data);
    }
    let a = call("a", "printf alpha");
    let mut b = call("b", "printf beta");
    let batch = match case {
        "ordered" => vec![a, b],
        "cutoff" | "partial" => {
            data["status"] = json!("incomplete");
            data["incomplete_details"] = json!({"reason":"max_output_tokens"});
            if case == "cutoff" {
                b["status"] = json!("incomplete");
            } else {
                b["arguments"] = json!("{");
            }
            vec![a, b]
        }
        "invalid" => {
            let mut broken = a;
            broken["arguments"] = json!("{");
            b["name"] = json!("unsupported");
            vec![broken, b, call("c", "exit 7")]
        }
        "duplicate" => vec![a, call("a", "printf beta")],
        "reused" | "limit" => vec![a],
        "denied" => vec![call("a", "printf alpha; printf denied")],
        "crash" | "cancel" => vec![call("a", PAUSE), b],
        "prefix" | "write-failure" => vec![a, call("b", PAUSE)],
        _ => bail!("unknown fixture"),
    };
    data["output"] = json!(batch);
    Ok(data)
}

// Normalize only the timed suffix of completed fixture calls. Do not hide
// output, exit status, tool ID, skipped slots, order or cutoff notices.
pub(super) fn normalize(items: &mut Value) -> Result<Vec<u64>> {
    let mut slots = vec![];
    for item in items.as_array_mut().context("missing native history")? {
        if item["type"] != "function_call_output" {
            continue;
        }
        let text = item["output"].as_str().context("missing result slot")?;
        let id =
            if let Some((body, secs)) = text.rsplit_once(", ").filter(|(_, s)| s.ends_with("s]")) {
                ensure!(
                    secs.trim_end_matches("s]").parse::<f64>()?.is_finite(),
                    "invalid duration"
                );
                let code = match body {
                    "alpha\n[exit 0" => 1,
                    "beta\n[exit 0" => 2,
                    "[exit 7" => 3,
                    _ => bail!("unexpected fixture output"),
                };
                item["output"] = json!(format!("{body}]"));
                code
            } else if text == "bash: Interrupted" {
                9
            } else if text.contains("cut off") {
                4
            } else if text.contains("not valid JSON") {
                5
            } else if text == "unknown tool unsupported" {
                6
            } else if text.contains("Interrupted before a result was recorded") {
                7
            } else if text.contains("Not a permitted loopback fixture") {
                8
            } else {
                bail!("unexpected result slot")
            };
        slots.push(id);
    }
    Ok(slots)
}

#[derive(PartialEq)]
struct Capture {
    requests: Vec<Value>,
    history: Value,
    events: Vec<Value>,
    logs: Vec<String>,
    result: Value,
    row: Vec<u64>,
}

pub(super) fn launch(
    bin: &Path,
    mode: Mode<'_>,
    root: &Path,
    port: u16,
    turns: u32,
    message: &str,
) -> Command {
    let mut cmd = child(bin, root);
    cmd.env("PATH", "/bin:/usr/bin");
    if let Mode::Graph(program) = mode {
        cmd.arg("--program").arg(program).args([
            "--entry",
            "Coder",
            "-p",
            message,
            "--loopback-task",
            "task",
            "--loopback-port",
            &port.to_string(),
            "--loopback-turns",
            &turns.to_string(),
            "--loopback-tools",
        ]);
    } else {
        if matches!(mode, Mode::Full) {
            cmd.args(["--context-policy", "full"]);
        }
        cmd.args([
            "--timeout-s",
            "15",
            "--allow-bash",
            "run-session",
            "task",
            "--message",
            message,
            "--json",
        ]);
    }
    cmd
}

fn run(bin: &Path, mode: Mode<'_>, case: &str) -> Result<Capture> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let task = root.join("task");
    let server =
        Server::http("127.0.0.1:0").map_err(|_| anyhow::anyhow!("loopback unavailable"))?;
    let port = server.server_addr().to_ip().context("local server")?.port();
    let repair = REPAIRS.contains(&case);
    let turns = match case {
        "limit" => 1,
        "reason" | "repeat-reason" | "rollback-limit" => 2,
        _ => 3,
    };
    let mut delivered = 0;
    if !matches!(mode, Mode::Graph(_)) {
        ensure!(case != "denied", "denial case is graph-only");
        fs::create_dir(&task)?;
        let cfg = json!({"provider":"openai-responses","api_base":format!("http://127.0.0.1:{port}"),"auth":"none","model":"local","workdir":".","mid_turn_steering":false,"stream":false,"status_line":false,"max_turns":turns,"shell_environment_policy":{"inherit":"none"},"request_max_retries":0,"stream_max_retries":0,"unbounded_connection_retries":false});
        fs::write(task.join("config.json"), cfg.to_string())?;
    }
    let blocked = case == "write-failure";
    let crash = blocked || matches!(case, "crash" | "prefix");
    let mut failure_evidence = vec![];
    let log = root.join("events");
    let mut requests = vec![];
    let mut key = None;
    let mut billing = None;
    let outputs = task.join("log/outputs");
    let pending = task.join(".state/pending.json");
    for restart in 0..=usize::from(crash) {
        let mut process = launch(
            bin,
            mode,
            root,
            port,
            turns,
            if restart == 0 { "test" } else { "follow-up" },
        )
        .stdout(fs::File::create(&log)?)
        .spawn()?;
        let start = Instant::now();
        let mut signaled = false;
        let capture = (|| -> Result<()> {
            loop {
                ensure!(start.elapsed() < Duration::from_secs(20), "fixture timeout");
                if let Some(status) = process.try_wait()? {
                    ensure!(
                        !crash || restart == 1,
                        "fixture finished before interruption"
                    );
                    ensure!(
                        status.code()
                            == Some(if case == "cancel" {
                                130
                            } else {
                                i32::from(matches!(
                                    case,
                                    "duplicate"
                                        | "reused"
                                        | "repeat-reason"
                                        | "no-reason"
                                        | "no-image"
                                        | "malformed"
                                ))
                            }),
                        "unexpected tool exit"
                    );
                    return Ok(());
                }
                if case == "cancel"
                    && !signaled
                    && requests.len() == 1
                    && fs::read_to_string(outputs.join("t001_c1.txt"))
                        .is_ok_and(|s| s.ends_with("\nalpha"))
                {
                    use nix::{
                        sys::signal::{Signal, kill},
                        unistd::Pid,
                    };
                    kill(Pid::from_raw(i32::try_from(process.id())?), Signal::SIGINT)?;
                    signaled = true;
                }
                if crash && restart == 0 && requests.len() == 1 {
                    let path = outputs.join(if case == "crash" {
                        "t001_c1.txt"
                    } else {
                        "t001_c2.txt"
                    });
                    if fs::read_to_string(path).is_ok_and(|s| s.ends_with("\nalpha")) {
                        if blocked {
                            // The second launch is externally visible but its result
                            // has not yet replaced the durable first prefix.
                            use wait_timeout::ChildExt;
                            let saved = root.join("saved-prefix");
                            fs::rename(&pending, &saved)?;
                            fs::create_dir(&pending)?;
                            let status = process
                                .wait_timeout(Duration::from_secs(8))?
                                .context("checkpoint failure timeout")?;
                            ensure!(status.code() == Some(1), "checkpoint failure hidden");
                            fs::remove_dir(&pending)?;
                            fs::rename(saved, &pending)?;
                            let journal = fs::read_to_string(task.join("log/journal.jsonl"))?
                                .lines()
                                .map(serde_json::from_str::<Value>)
                                .collect::<Result<Vec<_>, _>>()?;
                            let posted = journal.iter().filter(|e| e["type"] == "usage").count();
                            ensure!(
                                journal.iter().filter(|e| e["type"] == "tool_end").count() == 1
                                    && journal.last().is_some_and(
                                        |e| e["type"] == "result" && e["status"] == "error"
                                    ),
                                "unexpected tool checkpoint result"
                            );
                            failure_evidence.extend([u64::from(!status.success()), posted as u64]);
                        } else {
                            process.kill()?;
                            process.wait()?;
                        }
                        let state: Value = serde_json::from_slice(&fs::read(&pending)?)?;
                        let mut tail = state["tail"].clone();
                        ensure!(
                            normalize(&mut tail)?
                                == if case == "crash" {
                                    vec![7, 7]
                                } else {
                                    vec![1, 7]
                                },
                            "wrong reserved prefix"
                        );
                        billing = Some(
                            state["stamp"]["id"]
                                .as_str()
                                .context("missing pending identity")?
                                .to_owned(),
                        );
                        return Ok(());
                    }
                }
                let Some(mut req) = server.recv_timeout(Duration::from_millis(5))? else {
                    continue;
                };
                ensure!(
                    req.url() == "/responses"
                        && !req.headers().iter().any(|h| h.field.equiv("Authorization")),
                    "unexpected route or credentials"
                );
                let mut body: Value = serde_json::from_reader(req.as_reader())?;
                ensure!(
                    body["tools"][0]["name"] == "bash"
                        && body["tools"].as_array().is_some_and(|a| a.len() == 1),
                    "wrong tool exposure"
                );
                let cache = body["prompt_cache_key"]
                    .as_str()
                    .context("missing cache key")?;
                ensure!(
                    key.get_or_insert_with(|| cache.to_owned()) == cache,
                    "cache key changed"
                );
                body["prompt_cache_key"] = json!("SESSION");
                let path = task.canonicalize()?.join("transcript.json");
                let instructions = body["instructions"]
                    .as_str()
                    .context("missing instructions")?;
                ensure!(
                    instructions.contains(path.to_str().context("fixture path")?),
                    "wrong transcript binding"
                );
                body["instructions"] = json!(
                    instructions.replace(path.to_str().context("fixture path")?, "TRANSCRIPT")
                );
                let slots = normalize(&mut body["input"])?;
                let (status, reply) = if repair {
                    let n = requests.len();
                    if n > 0 {
                        ensure!(slots == [1], "lost or duplicate tool result on retry");
                        let input = body["input"].to_string();
                        ensure!(
                            input.contains("encrypted_content")
                                == (n == 1 && matches!(case, "reason" | "repeat-reason")),
                            "wrong reasoning revision"
                        );
                        ensure!(
                            input.contains("input_image")
                                == (n == 1
                                    && matches!(
                                        case,
                                        "rollback" | "strip" | "bad-input" | "rollback-limit"
                                    )),
                            "wrong image revision"
                        );
                    }
                    repair_reply(case, n, &path)?
                } else {
                    (200, response(case, requests.len())?)
                };
                delivered += usize::from(status == 200);
                requests.push(body);
                req.respond(
                    Response::from_string(reply.to_string())
                        .with_status_code(status)
                        .with_header(
                            Header::from_bytes("Content-Type", "application/json")
                                .map_err(|_| anyhow::anyhow!("fixture header"))?,
                        ),
                )?;
            }
        })();
        if capture.is_err() {
            let _ = process.kill();
            let _ = process.wait();
        }
        capture?;
    }
    let result: Value = serde_json::from_str(
        fs::read_to_string(log)?
            .lines()
            .last()
            .context("missing tool result")?,
    )?;
    let status = match result["status"].as_str() {
        Some("replied") if result["summary"] == "answer" => 0,
        Some("error") if result["summary"] == "Duplicate tool call ID" => 1,
        Some("error") if repair => 1,
        Some("stopped_refusal") if repair => 3,
        Some("stopped_max_turns") => 2,
        Some("interrupted") if result["summary"] == "Interrupted" => 4,
        _ => bail!("unexpected result {}", result["status"]),
    };
    if matches!(mode, Mode::Graph(_)) {
        if repair {
            let visits = result["graph"]["visits"]
                .as_array()
                .context("missing repair trace")?;
            let selected = |site: &str, outcome: &str| {
                visits
                    .iter()
                    .filter(|v| v["site"] == site && v["outcome"] == outcome)
                    .count()
            };
            ensure!(
                selected("progress", "ready") == selected("turn", "ready")
                    && selected("context", "ready") == requests.len(),
                "wrong repair loop boundary"
            );
            let expected = match case {
                "reason" | "repeat-reason" => ("reason", "repaired"),
                "no-reason" => ("reason", "unresolved"),
                "bad-input" => ("revert", "restored"),
                "refusal" => ("refusal", "recorded"),
                "malformed" => ("unusable", "recorded"),
                "no-image" => ("image", "rejected"),
                _ => ("image", "repaired"),
            };
            ensure!(
                selected(expected.0, expected.1) == 1,
                "missing graph repair operation"
            );
        }
        let sites = result["graph"]["visits"]
            .as_array()
            .context("missing graph trace")?
            .iter()
            .filter_map(|v| match v["site"].as_str() {
                Some("reserve" | "tools") => v["outcome"].as_str(),
                _ => None,
            })
            .collect::<Vec<_>>();
        ensure!(
            sites
                == if crash || case == "duplicate" {
                    vec![]
                } else {
                    vec!["durable", "completed"]
                },
            "graph did not use ordered reservation"
        );
    }
    ensure!(!pending.try_exists()?, "pending tail not merged");
    let meta: Value = serde_json::from_slice(&fs::read(task.join(".state/meta.json"))?)?;
    let mut history: Value = serde_json::from_slice(&fs::read(task.join("transcript.json"))?)?;
    let slots = normalize(&mut history["items"])?;
    let mut events = vec![];
    let mut recovered = 0;
    let mut counts = [0u64; 5];
    let mut ids = std::collections::HashSet::new();
    for line in fs::read_to_string(task.join("log/journal.jsonl"))?.lines() {
        let e: Value = serde_json::from_str(line)?;
        if let Some(i) = [
            "model_call",
            "reasoning_recovery",
            "transcript_revert",
            "image_recovery",
            "refusal",
        ]
        .iter()
        .position(|name| e["type"] == *name)
        {
            counts[i] += 1;
            events.push(json!([
                e["type"],
                e["count"],
                e["category"],
                e["discarded_blocks"]
            ]));
        }
        match e["type"].as_str() {
            Some("usage") => {
                ensure!(
                    ids.insert(
                        e["billing_id"]
                            .as_str()
                            .context("missing billing identity")?
                            .to_owned()
                    ),
                    "duplicate charge"
                );
                events.push(json!([
                    "usage",
                    e["input_tokens"],
                    e["cached_tokens"],
                    e["output_tokens"],
                    e["cost_known"]
                ]));
            }
            Some("recovery") => {
                recovered += 1;
                events.push(json!(["recovery"]));
            }
            Some("tool_start" | "tool_end") => events.push(json!([
                e["type"],
                e["call_id"],
                e["args"],
                e["exit_code"],
                e["killed"]
            ])),
            _ => {}
        }
    }
    ensure!(
        ids.len() == delivered && billing.is_none_or(|id| ids.contains(&id)),
        "lost or replayed receipt"
    );
    let mut paths = fs::read_dir(outputs)?
        .map(|e| e.map(|e| e.path()))
        .collect::<Result<Vec<_>, _>>()?;
    paths.sort();
    let logs = paths
        .iter()
        .map(fs::read_to_string)
        .collect::<Result<Vec<_>, _>>()?;
    if crash || case == "cancel" {
        ensure!(
            logs.last().is_some_and(|s| s.ends_with("\nalpha")),
            "missing interrupted effect"
        );
    }
    let mut row = vec![
        status,
        requests.len() as u64,
        meta["model_calls"].as_u64().context("calls")?,
        meta["tool_calls"].as_u64().context("tools")?,
        meta["bash_calls"].as_u64().context("bash")?,
        logs.len() as u64,
        recovered,
    ];
    if repair {
        ensure!(
            logs.len() == 1 && row[3..6] == [1, 1, 1],
            "wrong tool execution count"
        );
        row.truncate(3);
        row.extend(counts);
    }
    row.extend(slots);
    row.extend(failure_evidence);
    let result = json!([
        result["status"],
        result["summary"],
        meta["turn"],
        meta["cached_tokens"],
        meta["usage_complete"],
        meta["cost_known"],
        meta["cost_usd"]
    ]);
    Ok(Capture {
        requests,
        history,
        events,
        logs,
        result,
        row,
    })
}

pub(super) fn compare(
    bin: &Path,
    program: &Path,
    master: Option<&Path>,
    repair: bool,
) -> Result<Vec<Vec<u64>>> {
    let mut rows = vec![];
    for &case in if repair { &REPAIRS[..] } else { &CASES[..] } {
        let graph = run(bin, Mode::Graph(program), case)
            .with_context(|| format!("graph tool case {case}"))?;
        if case != "denied" {
            for (path, mode) in [(bin, Mode::Full), (bin, Mode::Default)]
                .into_iter()
                .chain(master.map(|m| (m, Mode::Default)))
            {
                let native =
                    run(path, mode, case).with_context(|| format!("native tool case {case}"))?;
                ensure!(native.requests == graph.requests, "wire mismatch in {case}");
                ensure!(
                    native.history == graph.history,
                    "transcript mismatch in {case}"
                );
                ensure!(
                    native.row == graph.row,
                    "tool counters in {case}: native {:?}, graph {:?}",
                    native.row,
                    graph.row
                );
                ensure!(
                    native.events == graph.events,
                    "journal order mismatch in {case}"
                );
                ensure!(native == graph, "tool event or result mismatch in {case}");
            }
        }
        rows.push(graph.row);
    }
    if repair {
        eprintln!("Full: 10 rejection, repair and settlement cases matched");
    } else {
        eprintln!("Full: 11 ordered tool cases matched; graph-only denial checked");
    }
    Ok(rows)
}
