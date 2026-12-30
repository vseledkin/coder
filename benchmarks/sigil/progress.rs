//! Compare progress reminders across loopback and native Full tool sessions.

// Rust guideline compliant 2026-08-12

use super::{
    Mode, response,
    tools::{call, launch, normalize},
};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    collections::HashSet,
    fs,
    path::Path,
    time::{Duration, Instant},
};
use tiny_http::{Header, Response, Server};

const NOTE: &str = "The user hasn't heard from you in a while";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Case {
    Visible,
    Disabled,
    Repair,
    Limit,
}

impl Case {
    fn turns(self) -> u32 {
        match self {
            Self::Visible => 12,
            Self::Disabled | Self::Repair => 6,
            Self::Limit => 5,
        }
    }

    fn tools(self) -> usize {
        if self == Self::Visible { 11 } else { 5 }
    }

    fn requests(self) -> usize {
        self.turns() as usize + usize::from(self == Self::Repair)
    }

    fn reply(self, request: usize) -> Result<(u16, Value)> {
        if self == Self::Repair && request == 6 {
            let code = "invalid_encrypted_content";
            return Ok((400, json!({"error":{"message":code,"code":code}})));
        }
        let mut data = response(&json!("answer"))?;
        if request <= self.tools() {
            let tool = call(&format!("tool-{request}"), "printf alpha");
            let update = match (self, request) {
                (Self::Visible, 4) => "\x1b[34m \x1b[0m",
                (Self::Visible, 6) => "\x1b[34mChecked the first batch.\x1b[0m",
                (Self::Visible, 9) => "\u{200b}\u{feff}",
                _ => "",
            };
            if !update.is_empty() {
                data["output"][0]["content"][0]["text"] = json!(update);
                data["output"].as_array_mut().context("message")?.push(tool);
            } else if self == Self::Repair && request == 5 {
                data["output"] = json!([{"type":"reasoning","encrypted_content":"fixture"},tool]);
            } else {
                data["output"] = json!([tool]);
            }
        }
        Ok((200, data))
    }
}

// Count notes from each actual input, including those carried through a resend.
fn history(items: &mut Value, completed: usize) -> Result<u64> {
    ensure!(
        normalize(items)? == vec![1; completed],
        "wrong tool results"
    );
    let items = items.as_array().context("missing history")?;
    let mut tools = 0usize;
    let mut notes = 0;
    for (i, item) in items.iter().enumerate() {
        if item["type"] == "function_call_output" {
            tools += 1;
            ensure!(item["call_id"] == format!("tool-{tools}"), "tool order");
        }
        let count = item.to_string().matches(NOTE).count();
        if count != 0 {
            ensure!(
                count == 1
                    && item["role"] == "developer"
                    && i > 0
                    && items[i - 1]["type"] == "function_call_output",
                "misplaced progress note"
            );
            notes += 1;
        }
    }
    Ok(notes)
}

fn check_request(
    body: &mut Value,
    task: &Path,
    key: &mut Option<String>,
    case: Case,
    request: usize,
) -> Result<u64> {
    ensure!(
        body["tools"][0]["name"] == "bash"
            && body["tools"].as_array().is_some_and(|a| a.len() == 1),
        "wrong tool exposure"
    );
    let cache = body["prompt_cache_key"].as_str().context("cache key")?;
    ensure!(
        key.get_or_insert_with(|| cache.to_owned()) == cache,
        "cache key changed"
    );
    body["prompt_cache_key"] = json!("SESSION");
    let path = task.canonicalize()?.join("transcript.json");
    let path = path.to_str().context("fixture path")?;
    let instructions = body["instructions"].as_str().context("instructions")?;
    let enabled = case != Case::Disabled;
    ensure!(
        instructions.contains(path)
            && instructions.matches("## Progress updates").count() == usize::from(enabled),
        "wrong progress instructions"
    );
    body["instructions"] = json!(instructions.replace(path, "TRANSCRIPT"));
    let notes = history(&mut body["input"], (request - 1).min(case.tools()))?;
    let expected = match case {
        Case::Visible => u64::from(request >= 6) + u64::from(request >= 12),
        Case::Repair => u64::from(request >= 6),
        Case::Disabled | Case::Limit => 0,
    };
    ensure!(notes == expected, "wrong note count on request {request}");
    Ok(notes)
}

#[derive(PartialEq)]
struct Capture {
    requests: Vec<Value>,
    transcript: Value,
    journal: Vec<Value>,
    logs: Vec<String>,
    result: Value,
    // Only the graph has visit evidence. Keep it separate from all common fields.
    counters: Vec<u64>,
}

fn visits(result: &Value, case: Case) -> Result<u64> {
    let trace = result["graph"]["visits"]
        .as_array()
        .context("graph trace")?;
    let mut boundary = trace.iter().filter_map(|v| {
        let site = v["site"].as_str()?;
        matches!(site, "turn" | "progress" | "context" | "reason")
            .then(|| (site, v["outcome"].as_str()))
    });
    for _ in 0..case.turns() {
        for site in ["turn", "progress", "context"] {
            ensure!(
                boundary.next() == Some((site, Some("ready"))),
                "expected {site}.ready"
            );
        }
    }
    if case == Case::Repair {
        ensure!(
            boundary.next() == Some(("reason", Some("repaired")))
                && boundary.next() == Some(("context", Some("ready"))),
            "reasoning resend must bypass progress"
        );
    }
    if case == Case::Limit {
        ensure!(
            boundary.next() == Some(("turn", Some("exhausted"))),
            "missing turn cap"
        );
    }
    ensure!(boundary.next().is_none(), "surplus progress or turn visit");
    Ok(trace
        .iter()
        .filter(|v| v["site"] == "progress" && v["outcome"] == "ready")
        .count() as u64)
}

fn run(bin: &Path, mode: Mode<'_>, case: Case) -> Result<(Capture, u64)> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let task = root.join("task");
    let server =
        Server::http("127.0.0.1:0").map_err(|_| anyhow::anyhow!("loopback unavailable"))?;
    let port = server.server_addr().to_ip().context("local server")?.port();
    let enabled = case != Case::Disabled;
    let graph = matches!(mode, Mode::Graph(_));
    let mut cmd = launch(bin, mode, root, port, case.turns(), "test");
    if graph {
        let policy = json!({"progress_updates":enabled});
        fs::write(root.join("policy.json"), policy.to_string())?;
        cmd.args(["--loopback-policy", "policy.json"]);
    } else {
        fs::create_dir(&task)?;
        let cfg = json!({
            "provider":"openai-responses", "api_base":format!("http://127.0.0.1:{port}"),
            "auth":"none", "model":"local", "workdir":".", "mid_turn_steering":false,
            "stream":false, "status_line":false, "max_turns":case.turns(),
            "progress_updates":enabled, "shell_environment_policy":{"inherit":"none"},
            "request_max_retries":0, "stream_max_retries":0, "unbounded_connection_retries":false
        });
        fs::write(task.join("config.json"), cfg.to_string())?;
    }
    let log = root.join("events");
    let mut requests: Vec<Value> = vec![];
    let mut notes = vec![];
    let mut key = None;
    let mut process = cmd.stdout(fs::File::create(&log)?).spawn()?;
    let start = Instant::now();
    let captured = (|| -> Result<()> {
        loop {
            ensure!(
                start.elapsed() < Duration::from_secs(20),
                "progress timeout"
            );
            if let Some(status) = process.try_wait()? {
                ensure!(status.success(), "unexpected progress exit: {status}");
                return Ok(());
            }
            let Some(mut req) = server.recv_timeout(Duration::from_millis(5))? else {
                continue;
            };
            let n = requests.len() + 1;
            ensure!(n <= case.requests(), "surplus request {n}");
            ensure!(
                req.url() == "/responses"
                    && !req.headers().iter().any(|h| h.field.equiv("Authorization")),
                "unexpected route or credentials"
            );
            let mut body: Value = serde_json::from_reader(req.as_reader())?;
            notes.push(check_request(&mut body, &task, &mut key, case, n)?);
            if case == Case::Repair && n == 7 {
                let mut rejected = requests[5].clone();
                let input = rejected["input"].as_array_mut().context("rejected input")?;
                let before = input.len();
                input.retain(|i| i["type"] != "reasoning" || i["encrypted_content"] != "fixture");
                ensure!(
                    before == input.len() + 1 && rejected == body,
                    "wrong resend"
                );
            }
            requests.push(body);
            let (status, reply) = case.reply(n)?;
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
    if captured.is_err() {
        let _ = process.kill();
        let _ = process.wait();
    }
    captured?;
    ensure!(
        requests.len() == case.requests(),
        "missing progress request"
    );
    let result: Value = serde_json::from_str(
        fs::read_to_string(log)?
            .lines()
            .last()
            .context("missing progress result")?,
    )?;
    let polls = if graph { visits(&result, case)? } else { 0 };
    let result = json!([result["status"], result["summary"]]);
    let expected = if case == Case::Limit {
        json!(["stopped_max_turns", "max_turns=5 reached"])
    } else {
        json!(["replied", "answer"])
    };
    ensure!(result == expected, "unexpected progress result");
    let capture = collect(&task, case, requests, notes, result)?;
    Ok((capture, polls))
}

fn collect(
    task: &Path,
    case: Case,
    requests: Vec<Value>,
    notes: Vec<u64>,
    result: Value,
) -> Result<Capture> {
    ensure!(
        !task.join(".state/pending.json").try_exists()?,
        "pending tail"
    );
    let mut transcript: Value = serde_json::from_slice(&fs::read(task.join("transcript.json"))?)?;
    let saved = history(&mut transcript["items"], case.tools())?;
    let mut journal = vec![];
    let mut reminders = vec![];
    let mut receipts = HashSet::new();
    let mut logs = vec![];
    for line in fs::read_to_string(task.join("log/journal.jsonl"))?.lines() {
        let mut e: Value = serde_json::from_str(line)?;
        match e["type"].as_str() {
            Some("progress_reminder") => {
                let count = e["count"].as_u64().context("reminder count")?;
                ensure!(count == 1, "reminder did not reset after visible text");
                reminders.push(count);
            }
            Some("usage") => {
                let id = e["billing_id"].as_str().context("billing ID")?;
                ensure!(receipts.insert(id.to_owned()), "duplicate receipt");
            }
            Some("tool_end") => {
                let turn = logs.len() + 1;
                let mut slot = json!([{"type":"function_call_output","output":e["result"]}]);
                ensure!(
                    e["call_id"] == format!("tool-{turn}")
                        && e["exit_code"] == 0
                        && e["killed"] == false
                        && normalize(&mut slot)? == [1],
                    "wrong completed tool {turn}"
                );
                e["result"] = slot[0]["output"].take();
                let relative = format!("log/outputs/t{turn:03}_c1.txt");
                let file = task.join(&relative);
                ensure!(e["output"] == json!(file.canonicalize()?), "wrong tool log");
                e["output"] = json!(relative);
                logs.push(fs::read_to_string(file)?);
            }
            _ => {}
        }
        // Compare the ordered journal without timestamps, local paths or run IDs.
        // Individual usage receipts carry the accounting, not the timed result summary.
        let fields = e.as_object_mut().context("journal event")?;
        for field in [
            "ts",
            "time",
            "latency_s",
            "duration_s",
            "path",
            "billing_id",
            "version",
            "usage",
        ] {
            fields.remove(field);
        }
        journal.push(e);
    }
    let meta: Value = serde_json::from_slice(&fs::read(task.join(".state/meta.json"))?)?;
    ensure!(
        receipts.len() == case.turns() as usize
            && meta["model_calls"] == receipts.len()
            && logs.len() == case.tools()
            && meta["tool_calls"] == logs.len()
            && meta["bash_calls"] == logs.len()
            && fs::read_dir(task.join("log/outputs"))?.count() == logs.len(),
        "wrong progress accounting"
    );
    ensure!(
        saved == reminders.len() as u64 && notes.last() == Some(&saved),
        "wire, saved and journal reminder counts differ"
    );
    let mut counters = vec![
        requests.len() as u64,
        receipts.len() as u64,
        logs.len() as u64,
        reminders.len() as u64,
    ];
    counters.extend(notes);
    counters.extend(reminders);
    Ok(Capture {
        requests,
        transcript,
        journal,
        logs,
        result,
        counters,
    })
}

/// Compare independent controls and return the four `Coder.sigilProgress` observations.
///
/// # Errors
/// Returns an error on fixture failure or divergent request, journal, or saved state.
pub(super) fn compare(bin: &Path, program: &Path, master: Option<&Path>) -> Result<Vec<Vec<u64>>> {
    let mut rows = vec![];
    for case in [Case::Visible, Case::Disabled, Case::Repair, Case::Limit] {
        let (graph, polls) = run(bin, Mode::Graph(program), case)
            .with_context(|| format!("graph progress {case:?}"))?;
        for (path, mode, label) in [(bin, Mode::Full, "Full"), (bin, Mode::Default, "default")]
            .into_iter()
            .chain(master.map(|m| (m, Mode::Default, "master")))
        {
            let (native, _) =
                run(path, mode, case).with_context(|| format!("{label} progress {case:?}"))?;
            ensure!(
                native.requests == graph.requests,
                "{label} progress wire mismatch in {case:?}"
            );
            ensure!(
                native.journal == graph.journal,
                "{label} progress journal mismatch in {case:?}"
            );
            ensure!(
                native == graph,
                "{label} progress state mismatch in {case:?}"
            );
        }
        let mut row = vec![polls];
        row.extend(graph.counters);
        rows.push(row);
    }
    eprintln!("Full: 4 progress reminder cases matched");
    Ok(rows)
}
