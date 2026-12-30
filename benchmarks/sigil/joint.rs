//! Compare live steering at a tool boundary and the next progress interval.

// Rust guideline compliant 2026-08-12

use super::{
    Mode, WAIT, command, complete, create, incoming, joint_capture, notes, response, send,
    session_dir, wait_result,
};
use crate::tools::call;
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{fs, io::Write, net::TcpListener, path::Path};
use wait_timeout::ChildExt;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Delivery {
    Acknowledged,
    Continued,
    Unacknowledged,
}

fn serve(
    server: &TcpListener,
    keys: Option<&mut fs::File>,
    tools: usize,
    delivery: Delivery,
) -> Result<Vec<Value>> {
    let mut requests = Vec::new();
    let mut keys = keys;
    for turn in 1..=tools + 1 {
        let (mut ws, request) = create(incoming(server)?)?;
        ensure!(
            request["tools"]
                .as_array()
                .is_some_and(|t| t.len() == 1 && t[0]["name"] == "bash"),
            "missing fixed tool"
        );
        requests.push(request);
        if turn == 1 {
            notes(&mut ws, keys.take())?;
            if delivery != Delivery::Unacknowledged {
                for kind in [
                    "response.steer.accepted",
                    "response.steer.failed",
                    "response.steer.accepted",
                ] {
                    send(&mut ws, json!({"type":kind}))?;
                }
            }
            // Acknowledgement alone does not commit a note. Only a continued
            // response consumes the two accepted positions before the tool.
            if delivery == Delivery::Continued {
                complete(&mut ws, "first reply")?;
                send(
                    &mut ws,
                    json!({"type":"response.created","response":{"id":"continued"}}),
                )?;
            }
        }
        if turn > tools {
            complete(&mut ws, "answer")?;
        } else {
            let mut data = response(&json!("answer"))?;
            data["output"] = json!([call(&format!("tool-{turn}"), "printf alpha")]);
            send(
                &mut ws,
                json!({"type":"response.completed","response":data}),
            )?;
        }
    }
    Ok(requests)
}

fn run(
    bin: &Path,
    mode: Mode<'_>,
    tools: usize,
    delivery: Delivery,
) -> Result<(Value, Vec<u64>, Option<u64>)> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let server = TcpListener::bind("127.0.0.1:0")?;
    server.set_nonblocking(true)?;
    let (mut cmd, mut keys) = command(bin, root, mode, server.local_addr()?.port(), false)?;
    let graph = matches!(mode, Mode::Graph(_));
    if graph {
        cmd.args(["--loopback-tools", "--loopback-turns"]);
    } else {
        let config = root.join("config.json");
        let mut settings: Value = serde_json::from_slice(&fs::read(&config)?)?;
        settings["progress_updates"] = json!(true);
        settings["shell_environment_policy"] = json!({"inherit":"none"});
        settings["status_line"] = json!(false);
        fs::write(config, serde_json::to_vec(&settings)?)?;
        cmd.env("PATH", "/bin")
            .args(["--allow-bash", "--max-turns"]);
    }
    let log = root.join("stdout");
    let mut process = cmd
        .arg((tools + 1).to_string())
        .stdout(fs::File::create(&log)?)
        .spawn()?;
    let captured = (|| -> Result<_> {
        if let Some(k) = keys.as_mut() {
            writeln!(k, "begin")?;
        }
        let requests = serve(&server, keys.as_mut(), tools, delivery)?;
        let dir = session_dir(root, graph)?;
        if let Some(k) = keys.as_mut() {
            wait_result(&dir, false)?;
            writeln!(k, "/quit")?;
        }
        ensure!(
            process
                .wait_timeout(WAIT)?
                .context("joint timeout")?
                .success(),
            "joint exit"
        );
        ensure!(
            server
                .accept()
                .is_err_and(|e| e.kind() == std::io::ErrorKind::WouldBlock),
            "extra request"
        );
        Ok((dir, requests))
    })();
    if captured.is_err() {
        let _ = process.kill();
        let _ = process.wait();
    }
    let (dir, requests) = captured?;
    let visits = if graph {
        let result: Value = serde_json::from_slice(&fs::read(log)?)?;
        let report = &result["graph"];
        ensure!(
            result["pending_notes"] == json!([])
                && report["exit"] == "success"
                && report["calls"] == requests.len()
                && report["output"]["answer"] == "answer",
            "joint graph result"
        );
        let trace = report["visits"].as_array().context("no joint visits")?;
        let count = |site: &str, outcome: &str| {
            trace
                .iter()
                .filter(|v| v["agent"] == "Coder" && v["site"] == site && v["outcome"] == outcome)
                .count()
        };
        for (site, outcome, n) in [
            ("drain", "ready", requests.len()),
            ("ask", "returned", requests.len()),
            ("reserve", "durable", tools),
            ("tools", "completed", tools),
            ("queue", "delivered", 0),
            ("queue", "done", 1),
        ] {
            ensure!(count(site, outcome) == n, "wrong {site}.{outcome} count");
        }
        Some(count("progress", "ready") as u64)
    } else {
        None
    };
    let (capture, row) =
        joint_capture::collect(&dir, requests, tools, delivery == Delivery::Continued)?;
    Ok((capture, row, visits))
}

pub(crate) fn compare(bin: &Path, program: &Path, master: Option<&Path>) -> Result<Vec<Vec<u64>>> {
    let mut rows = Vec::new();
    for (tools, delivery) in [
        (5, Delivery::Acknowledged),
        (6, Delivery::Acknowledged),
        (6, Delivery::Continued),
        (11, Delivery::Unacknowledged),
    ] {
        let (expected, counts, _) =
            run(bin, Mode::Full, tools, delivery).context("joint native Full")?;
        for (path, mode, label) in [
            (bin, Mode::Default, "default"),
            (bin, Mode::Graph(program), "graph"),
        ]
        .into_iter()
        .chain(master.map(|path| (path, Mode::Default, "master")))
        {
            let (capture, mut row, visits) = run(path, mode, tools, delivery)
                .with_context(|| format!("joint {label} {tools} {delivery:?}"))?;
            ensure!(
                capture == expected && row == counts,
                "joint mismatch: {label} {tools} {delivery:?}"
            );
            if let Some(visits) = visits {
                row.insert(0, visits);
                rows.push(row);
            }
        }
    }
    eprintln!(
        "Full: {} joint steering, tool and progress cases matched",
        rows.len()
    );
    Ok(rows)
}
