//! Execute one opt-in Bash call and return bounded, combined output.

// Rust guideline compliant 2026-08-12

use std::io::{Read, Seek};
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use crate::control::Control;
use anyhow::{Result, ensure};
use nix::{
    sys::signal::{Signal, killpg},
    unistd::Pid,
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::os::unix::fs::FileExt;
use wait_timeout::ChildExt;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Args {
    command: String,
    description: Option<String>,
    timeout_s: Option<u64>,
}

pub fn spec() -> Value {
    json!({"type":"function","name":"bash","description":"Run Bash in the task directory. Returns combined output and exit status. Default timeout 120 seconds. The editable transcript is $CODER_SESSION/transcript.json. Treat external/ as read-only.",
        "strict":false,"parameters":{"type":"object","properties":{"command":{"type":"string"},"description":{"type":"string","description":"Describe the action in 5–10 words in the person's language, using active voice. Do not echo the command or pipes. State destructive effects clearly, e.g. Discard all local changes."},"timeout_s":{"type":"integer"}},
        "required":["command","description"],"additionalProperties":false}})
}

pub fn call(
    name: &str,
    arguments: &str,
    session: Option<&Path>,
    control: &Control,
    log: Option<&Path>,
) -> String {
    let Some(path) = session.filter(|_| name == "bash") else {
        return "Tool unavailable. Nothing was run.".into();
    };
    match serde_json::from_str::<Args>(arguments) {
        Ok(args) => {
            let output = execute(args, path, control, log).unwrap_or_else(|e| format!("bash: {e}"));
            crate::terminal::tool_end(&output);
            output
        }
        Err(_) => {
            "bash: expected a command string and optional integer timeout_s. Nothing was run."
                .into()
        }
    }
}

fn execute(args: Args, session: &Path, control: &Control, log: Option<&Path>) -> Result<String> {
    let seconds = args.timeout_s.unwrap_or(control.bash_timeout);
    ensure!(
        (1..=86400).contains(&seconds),
        "timeout_s must be between 1 and 86400"
    );
    ensure!(!args.command.trim().is_empty(), "empty command");
    control.check()?;
    let cwd = match &control.acp {
        Some(s) => s.cwd.clone(),
        None => std::env::current_dir()?,
    };
    if control.check_dir.is_none() {
        if let Err(error) = crate::hooks::run(
            session,
            &cwd,
            "pre_bash",
            json!({"command":args.command}),
            Some(control),
        ) {
            let message = format!("blocked by hook: {error}");
            ui_eprintln!("{}", crate::terminal::clean(&message));
            anyhow::bail!(message);
        }
        control.check()?;
    }
    let path = log.map(Path::to_owned).unwrap_or_else(|| {
        session
            .join("log/outputs")
            .join(format!("{}.txt", uuid::Uuid::new_v4()))
    });
    let mut file = std::fs::OpenOptions::new()
        .read(true)
        .write(true)
        .create_new(true)
        .open(&path)?;
    let start = Instant::now();
    if crate::terminal::enabled() {
        if let Some(desc) = args.description.as_deref().filter(|s| !s.trim().is_empty()) {
            ui_eprintln!(
                "{}",
                crate::terminal::clean(&desc.split_whitespace().collect::<Vec<_>>().join(" "))
                    .chars()
                    .take(160)
                    .collect::<String>()
            );
        }
        crate::terminal::tool(&args.command);
    } else {
        ui_eprintln!("$ {}", args.command);
    }
    let home = session
        .parent()
        .and_then(Path::parent)
        .ok_or_else(|| anyhow::anyhow!("Invalid session path"))?;
    let mut command = Command::new("bash");
    if let Some(work) = &control.check_dir {
        ensure!(
            args.command == crate::maintenance::CHECK_COMMAND,
            "Only the connectivity check command is allowed"
        );
        command
            .current_dir(work)
            .env_clear()
            .env("PATH", "/usr/bin:/bin");
    } else {
        crate::hooks::environment(&mut command, &control.shell_policy)?;
        command.current_dir(&cwd);
    }
    let mut child = command
        .env("CODER_SESSION", session)
        .env("CODER_HOME", home)
        .env("FREEHAND_SESSION", session)
        .env("FREEHAND_HOME", home)
        .args([
            if control.check_dir.is_some() {
                "-c"
            } else {
                "-lc"
            },
            &args.command,
        ])
        .stdin(Stdio::null())
        .stdout(file.try_clone()?)
        .stderr(file.try_clone()?)
        .process_group(0)
        .spawn()?;
    let mut offset = 0;
    let status = loop {
        let status = child.wait_timeout(Duration::from_millis(40))?;
        if (control.interactive || control.acp.is_some()) && offset < 40_000 {
            let mut buf = [0; 8192];
            while offset < 40_000 {
                let Ok(n) = file.read_at(&mut buf, offset) else {
                    break;
                };
                if n == 0 {
                    break;
                }
                if let Some(s) = &control.acp {
                    s.progress(&String::from_utf8_lossy(&buf[..n]));
                } else {
                    ui_eprint!("{}", String::from_utf8_lossy(&buf[..n]));
                }
                offset += n as u64;
            }
        }
        if status.is_some() {
            break status;
        }
        if control.check().is_err() || start.elapsed() >= Duration::from_secs(seconds) {
            break None;
        }
    };
    let tail = if let Some(status) = status {
        format!(
            "[exit {}, {:.1}s]",
            status.code().unwrap_or(-1),
            start.elapsed().as_secs_f32()
        )
    } else {
        let _ = killpg(Pid::from_raw(i32::try_from(child.id())?), Signal::SIGKILL);
        let _ = child.kill();
        child.wait()?;
        format!("[killed after {seconds}s timeout]")
    };
    if control.check_dir.is_none() {
        let _ = crate::hooks::run(
            session,
            &cwd,
            "post_bash",
            json!({"command":args.command,"exit_code":status.and_then(|s|s.code()).unwrap_or(-1),"duration_s":start.elapsed().as_secs_f64()}),
            Some(control),
        );
    }
    control.check()?;
    // Keep the beginning and end of long command output, including compiler diagnostics.
    const LIMIT: u64 = 40_000;
    let len = file.metadata()?.len();
    file.rewind()?;
    let mut bytes = Vec::new();
    if len > LIMIT {
        file.by_ref().take(LIMIT / 2).read_to_end(&mut bytes)?;
        bytes.extend_from_slice(format!("\n[full output: {}]\n", path.display()).as_bytes());
        file.seek(std::io::SeekFrom::Start(len - LIMIT / 2))?;
    }
    file.take(LIMIT).read_to_end(&mut bytes)?;
    let text = String::from_utf8_lossy(&bytes);
    if control.interactive && !crate::terminal::enabled() {
        ui_eprintln!("{tail}");
    }
    if control.check_dir.is_some()
        && text.trim_end() == "freehand-check\nok"
        && tail.starts_with("[exit 0,")
    {
        control.check_tool.set(true);
    }
    Ok(if text.trim().is_empty() {
        tail
    } else {
        format!("{}\n{tail}", text.trim_end_matches('\n'))
    })
}
