//! Run the Neovim ACP parity scenario without loading the user's configuration.

mod editor;
mod fixtures;
mod setup;

use anyhow::{Context, Result, bail, ensure};
use editor::Editor;
use libtest_mimic::{Arguments, Trial};
use serde_json::{Value, json};
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    thread,
    time::{Duration, Instant},
};
use tiny_http::Server;

fn main() -> Result<()> {
    if env::args().nth(1).as_deref() == Some("--counter") {
        return fixtures::counter();
    }
    let args = Arguments::from_args();
    let cache = setup::cache();
    let cold = !cache.try_exists()?;
    let trial = Trial::test("neovim::codecompanion_acp", move || {
        parity(&cache, cold).map_err(|err| format!("{err:#}").into())
    })
    .with_ignored_flag(cold);
    if cold && !args.list && !args.is_filtered_out(&trial) && args.is_ignored(&trial) {
        eprintln!("Prepare Neovim once with: cargo test --test neovim -- --include-ignored");
    }
    libtest_mimic::run(&args, vec![trial]).exit_if_failed();
    Ok(())
}

fn parity(cache: &Path, cold: bool) -> Result<()> {
    if cold {
        setup::install(cache)?;
    }
    let nvim = env::var_os("NVIM_BIN").map_or_else(|| cache.join("editor/bin/nvim"), PathBuf::from);
    ensure!(nvim.is_absolute(), "NVIM_BIN must be absolute");
    let work = tempfile::Builder::new()
        .prefix("coder-nvim-")
        .tempdir_in("/tmp")?;
    let root = work.path().canonicalize()?;
    let coder = env::var_os("CODER_BIN")
        .map_or_else(|| PathBuf::from(env!("CARGO_BIN_EXE_coder")), PathBuf::from)
        .canonicalize()
        .context("locating Coder")?;
    run(
        &root,
        cache,
        &nvim,
        "coder",
        vec![coder.to_str().context("non-UTF8 binary path")?],
        None,
    )?;
    if env::var("CODER_NEOVIM_REFERENCE").as_deref() == Ok("1") {
        let src = setup::reference(&root)?;
        let python = root.join("venv/bin/python");
        run(
            &root,
            cache,
            &nvim,
            "freehand",
            vec![
                python.to_str().context("non-UTF8 Python path")?,
                "-m",
                "freehand",
            ],
            Some(&src),
        )?;
    }
    Ok(())
}

fn run(
    root: &Path,
    cache: &Path,
    nvim: &Path,
    name: &str,
    mut cli: Vec<&str>,
    source: Option<&Path>,
) -> Result<()> {
    let home = root.join(name);
    let state = home.join("state");
    let project = home.join("project");
    fs::create_dir_all(&project)?;
    fs::create_dir(&state)?;
    let server = Server::http("127.0.0.1:0").map_err(anyhow::Error::from_boxed)?;
    let config = json!({
        "model":"local", "auth":"none", "session_titles":"off",
        "api_base":format!("http://{}",server.server_addr()),
    });
    fs::write(state.join("config.json"), config.to_string())?;
    let mut command = Command::new(nvim);
    command
        .current_dir(&project)
        .env_clear()
        .env("HOME", &home)
        .env("TMPDIR", &home)
        .env("CODER_HOME", &state)
        .env("FREEHAND_HOME", &state)
        .env("PATH", "/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin");
    let mcp = shlex::try_join(cli.iter().copied().chain([
        "mcp",
        "call",
        "counter",
        "increment",
        r#"{"delta":7}"#,
    ]))?;
    cli.push("acp");
    if let Some(src) = source {
        command
            .env("PYTHONPATH", src)
            .env("PYTHONDONTWRITEBYTECODE", "1");
    } else {
        cli.push("--allow-bash");
    }
    let inputs = thread::scope(|scope| -> Result<_> {
        let model = scope.spawn(|| fixtures::serve(&server, &mcp));
        let result = scenario(command, cache, &cli, &project, &state);
        server.unblock();
        let inputs = model.join().expect("model worker panicked")?;
        result.with_context(|| format!("{name} scenario after {} model requests", inputs.len()))?;
        Ok(inputs)
    })?;
    ensure!(
        inputs.len() == 4,
        "expected four model requests, got {}",
        inputs.len()
    );
    ensure!(
        inputs[1].to_string().contains("from-neovim"),
        "missing editor MCP result"
    );
    ensure!(
        inputs[3].to_string().contains("Saved note."),
        "missing history after reconnect"
    );
    ensure!(
        !project.join("should-not-exist").try_exists()?,
        "cancelled command ran to completion"
    );
    eprintln!(
        "Neovim ACP passed ({name}): new, edit, MCP, live command, cancel, reconnect, replay, continue"
    );
    Ok(())
}

fn scenario(
    command: Command,
    root: &Path,
    cli: &[&str],
    project: &Path,
    state: &Path,
) -> Result<()> {
    let mut editor = Editor::launch(command)?;
    let config = json!({
        "name":"fixture", "formatted_name":"Fixture", "type":"acp", "commands":{"default":cli},
        "defaults":{
            "timeout":7000,
            "mcpServers":[{
                "name":"counter", "command":env::current_exe()?, "args":["--counter"],
                "env":[{"name":"TAG","value":"from-neovim"}],
            }],
        },
        "parameters":{
            "protocolVersion":1, "clientCapabilities":{},
            "clientInfo":{"name":"CodeCompanion.nvim","version":"fixture"},
        },
        "roles":{"llm":"assistant","user":"user"}, "opts":{}, "env":{},
    });
    // Only Neovim can instantiate the plugin's Lua objects and callbacks. All
    // arguments, including paths and prompt text, travel as MessagePack data.
    editor.lua(r#"
        local cfg, plenary, plugin = ...
        vim.opt.runtimepath:prepend(plenary)
        vim.opt.runtimepath:prepend(plugin)
        require('codecompanion').setup({})
        cfg.handlers = { request = { build_messages = require('codecompanion.adapters.acp.helpers').build_messages } }
        adapter = require('codecompanion.adapters.acp').new(cfg)
    "#,json!([config,root.join("plenary"),root.join("codecompanion")]))?;
    connect(&mut editor)?;
    let session = editor.lua(
        "return conn:ensure_session() and conn.session_id",
        json!([]),
    )?;
    let sid = session.as_str().context("no editor session ID")?;
    ensure!(
        Path::new(sid).file_name().is_some_and(|n| n == sid),
        "invalid session ID"
    );
    let edit = prompt(&mut editor, "Write the note and use the counter.", false)?;
    ensure!(
        edit.text == "Saved note." && edit.starts == 1 && edit.status == "completed",
        "unexpected edit: {edit:?}"
    );
    ensure!(
        fs::read_to_string(project.join("note.txt"))? == "written by agent\n",
        "missing edit"
    );
    prompt(&mut editor, "Start a command I can stop.", true)?;
    let meta: Value = serde_json::from_slice(&fs::read(
        state.join("sessions").join(sid).join(".state/meta.json"),
    )?)?;
    ensure!(
        meta["status"] == "idle" && meta.get("finish_summary") == Some(&Value::Null),
        "session did not return to idle"
    );
    disconnect(&mut editor)?;
    connect(&mut editor)?;
    let replay = editor.lua(r#"
        local updates = {}
        local ok = conn:load_session(..., { on_session_update = function(u) table.insert(updates, u) end })
        return ok and updates
    "#,json!([sid]))?;
    ensure!(
        replay.to_string().contains("Saved note."),
        "missing replayed text"
    );
    ensure!(
        prompt(&mut editor, "Continue.", false)?.text == "Resumed.",
        "continuation failed"
    );
    disconnect(&mut editor)?;
    editor.quit()
}

fn connect(editor: &mut Editor) -> Result<()> {
    let ready = editor.lua(
        r#"
        conn = require('codecompanion.acp').new({adapter=adapter})
        return conn:connect_and_authenticate() and conn:can_load_session()
    "#,
        json!([]),
    )?;
    ensure!(
        ready == true,
        "ACP handshake failed or loadSession not advertised"
    );
    Ok(())
}

fn disconnect(editor: &mut Editor) -> Result<()> {
    editor.lua("conn:disconnect()", json!([]))?;
    editor.wait_for("return conn:is_connected()", json!(false))
}

#[derive(Debug, Default)]
struct Turn {
    text: String,
    starts: usize,
    status: Value,
}

fn prompt(editor: &mut Editor, text: &str, interrupt: bool) -> Result<Turn> {
    // Channel 1 is the --embed stdio channel. Forward raw plugin events to Rust.
    editor.lua(
        r#"
        turn = conn:session_prompt({{role='user', content=..., _meta={}}})
        for _, event in ipairs({'message_chunk','tool_call','tool_update','error','complete'}) do
            turn['on_'..event](turn, function(data) vim.rpcnotify(1, event, data) end)
        end
        handle = turn:send()
    "#,
        json!([text]),
    )?;
    let until = Instant::now() + Duration::from_secs(9);
    let mut result = Turn::default();
    loop {
        let event = editor
            .event(until)
            .with_context(|| format!("waiting for {text}: {result:?}"))?;
        let value = &event[2][0];
        match event[1].as_str() {
            Some("message_chunk") => result
                .text
                .push_str(value.as_str().context("invalid chunk")?),
            Some("tool_call") => {
                ensure!(value["toolCallId"].is_string(), "missing call ID");
                result.starts += 1;
            }
            Some("tool_update") => {
                result.status = value["status"].clone();
                if interrupt
                    && value["content"].as_array().is_some_and(|parts| {
                        parts
                            .iter()
                            .any(|p| p["content"]["text"] == "ready-to-stop")
                    })
                {
                    editor.lua("handle.cancel()", json!([]))?;
                    // CodeCompanion clears its active prompt on cancel, so check
                    // the agent's actual response rather than a local callback.
                    editor.wait_for(
                        "local r=conn.pending_responses[turn._request_id]; return r and r[1] and r[1].stopReason",
                        json!("cancelled"),
                    )?;
                    return Ok(result);
                }
            }
            Some("complete") => {
                ensure!(
                    !interrupt && value == "end_turn",
                    "unexpected completion: {value}"
                );
                return Ok(result);
            }
            _ => bail!("unexpected editor event: {event}"),
        }
    }
}
