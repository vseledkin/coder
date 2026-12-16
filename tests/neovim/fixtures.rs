//! Local Responses API and the editor-supplied, paginated MCP counter.

use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    env,
    io::{self, BufRead, Write},
};
use tiny_http::{Header, Response, Server};

pub fn counter() -> Result<()> {
    let mut count = 0;
    for line in io::stdin().lock().lines() {
        let message: Value = serde_json::from_str(&line?)?;
        let Some(id) = message.get("id") else {
            continue;
        };
        let params = &message["params"];
        let result = match message["method"].as_str() {
            Some("initialize") => json!({"protocolVersion":"2025-06-18"}),
            Some("tools/list") if params.is_null() => {
                json!({"tools":[{"name":"info"}],"nextCursor":"page2"})
            }
            Some("tools/list") => {
                ensure!(params == &json!({"cursor":"page2"}), "invalid tools cursor");
                json!({"tools":[{"name":"increment"}]})
            }
            Some("tools/call") => {
                ensure!(params["name"] == "increment", "unexpected tool");
                count += params["arguments"]["delta"]
                    .as_i64()
                    .context("missing delta")?;
                let info = json!([
                    std::process::id(),
                    count,
                    env::current_dir()?,
                    env::var("TAG")?
                ]);
                json!({"content":[{"type":"text","text":info.to_string()}]})
            }
            other => bail!("unexpected MCP request {other:?}"),
        };
        writeln!(
            io::stdout(),
            "{}",
            json!({"jsonrpc":"2.0","id":id,"result":result})
        )?;
    }
    Ok(())
}

fn bash(id: &str, command: &str) -> Value {
    json!({"type":"function_call","id":format!("fc_{id}"),"name":"bash","call_id":id,
        "arguments":json!({"command":command}).to_string()})
}

fn say(text: &str) -> Value {
    json!({"type":"message","id":"msg1","role":"assistant","status":"completed",
        "content":[{"type":"output_text","text":text,"annotations":[]}]})
}

pub fn serve(server: &Server, mcp: &str) -> Result<Vec<Value>> {
    let script = [
        bash(
            "edit",
            &format!("printf 'written by agent\\n' > note.txt && {mcp}"),
        ),
        say("Saved note."),
        bash(
            "slow",
            "printf ready-to-stop; sleep 20; touch should-not-exist",
        ),
        say("Resumed."),
    ];
    let mut inputs = Vec::new();
    for mut req in server.incoming_requests() {
        let request: Value = serde_json::from_reader(req.as_reader())?;
        let i = inputs.len();
        let item = script.get(i).context("unexpected extra provider request")?;
        let response = json!({
            "id":format!("resp{i}"), "status":"completed", "model":"fake",
            "output":[{"type":"reasoning", "id":format!("rs{i}"), "summary":[],
                       "encrypted_content":format!("enc{i}")}, item],
            "usage":{"input_tokens":1000+i,"input_tokens_details":{"cached_tokens":900},
                     "output_tokens":50,"output_tokens_details":{"reasoning_tokens":20}},
        });
        let (mime, body) = if request["stream"] == true {
            ("text/event-stream", stream(response))
        } else {
            ("application/json", response.to_string())
        };
        inputs.push(request["input"].clone());
        req.respond(
            Response::from_string(body)
                .with_header(Header::from_bytes("Content-Type", mime).expect("static MIME type")),
        )?;
    }
    Ok(inputs)
}

// Match the reference model: the client must assemble streamed items because
// the final response does not repeat the output.
fn stream(mut response: Value) -> String {
    let mut events = vec![json!({"type":"response.created",
        "response":{"id":response["id"],"status":"in_progress","output":[]}})];
    for (index, item) in response["output"]
        .as_array()
        .expect("scripted output")
        .iter()
        .enumerate()
    {
        let mut pending = item.clone();
        pending["status"] = json!("in_progress");
        events
            .push(json!({"type":"response.output_item.added","output_index":index,"item":pending}));
        if let Some(text) = item["content"][0]["text"].as_str() {
            events.push(
                json!({"type":"response.output_text.delta","output_index":index,"delta":text}),
            );
        }
        events.push(json!({"type":"response.output_item.done","output_index":index,"item":item}));
    }
    response["output"] = json!([]);
    events.push(json!({"type":"response.completed","response":response}));
    events
        .iter()
        .map(|e| {
            format!(
                "event: {}\ndata: {e}\n\n",
                e["type"].as_str().expect("scripted event type")
            )
        })
        .collect()
}
