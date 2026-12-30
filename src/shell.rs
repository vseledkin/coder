//! Execute one opt-in Bash call and return bounded, combined output.

// Rust guideline compliant 2026-08-12

mod policy;

use std::os::unix::process::{CommandExt, ExitStatusExt};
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
// Extra model-supplied fields never change the invocation's permissions.
struct Args {
    command: String,
    #[serde(default)]
    description: Value,
    #[serde(default)]
    timeout_s: Value,
}

/// Separate execution facts from the bounded text shown to the model.
#[derive(Debug, Default)]
pub(crate) struct Outcome {
    pub text: String,
    pub exit_code: Option<i32>,
    pub killed: bool,
    pub chars: usize,
    pub duration: Duration,
}

impl Outcome {
    pub(crate) fn skipped(text: String) -> Self {
        Self {
            text,
            ..Self::default()
        }
    }
}

pub(crate) fn timeout(raw: &Value, default: u64) -> Result<u64> {
    let seconds = match raw {
        Value::Null => default,
        Value::Number(number) => number.as_f64().unwrap_or_default() as u64,
        Value::String(value) => value
            .trim()
            .parse::<f64>()
            .ok()
            .filter(|n| n.is_finite())
            .ok_or_else(|| {
                anyhow::anyhow!("timeout_s must be a number of seconds. Nothing was run.")
            })? as u64,
        _ => anyhow::bail!("timeout_s must be a number of seconds. Nothing was run."),
    };
    ensure!(
        (1..=86400).contains(&seconds),
        "timeout_s must be between 1 and 86400 seconds. Nothing was run."
    );
    Ok(seconds)
}

// Resolve in the caller's PATH before applying the child environment policy.
// Search the entire PATH for Bash before considering any sh.
pub(crate) fn executable(name: &str) -> Option<std::path::PathBuf> {
    let path = std::env::var_os("PATH").unwrap_or_else(|| "/bin:/usr/bin".into());
    if path.is_empty() {
        return None;
    }
    std::env::split_paths(&path).find_map(|dir| {
        let file = dir.join(name);
        (file.is_file() && nix::unistd::access(&file, nix::unistd::AccessFlags::X_OK).is_ok())
            .then(|| std::path::absolute(file).ok())
            .flatten()
    })
}

struct Interpreter {
    path: std::path::PathBuf,
    name: &'static str,
    args: &'static [&'static str],
}

fn interpreter(filtered: bool) -> Option<Interpreter> {
    // Login profiles can restore filtered variables. Portable sh has no
    // --noprofile flag, so use a non-login shell for filtered invocations.
    if let Some(path) = executable("bash") {
        Some(Interpreter {
            path,
            name: "bash",
            args: if filtered {
                &["--noprofile", "-lc"]
            } else {
                &["-lc"]
            },
        })
    } else {
        Some(Interpreter {
            path: executable("sh")?,
            name: "sh",
            args: if filtered { &["-c"] } else { &["-lc"] },
        })
    }
}

pub(crate) fn description(policy: &Value) -> String {
    interpreter(!policy.is_null()).map_or_else(
        || "neither bash nor sh is available".into(),
        |shell| format!("commands run in {} {}", shell.name, shell.args.join(" ")),
    )
}

pub fn spec() -> Value {
    let name = match interpreter(false) {
        Some(shell) if shell.name == "sh" => "POSIX sh",
        _ => "Bash",
    };
    json!({"type":"function","name":"bash","description":format!("Run {name} in the task directory. Returns combined output and exit status. Default timeout 120 seconds. The editable transcript is $CODER_SESSION/transcript.json."),
        "strict":false,"parameters":{"type":"object","properties":{"command":{"type":"string"},"description":{"type":"string","description":"Describe the action in 5–10 words in the person's language, using active voice. Do not echo the command or pipes. State destructive effects clearly, e.g. Discard all local changes."},"timeout_s":{"type":"integer"}},
        "required":["command","description"],"additionalProperties":false}})
}

/// Run an explicit ! or !! command. Only a completed, shared command
/// produces context. The result is prose and can never be executed as input.
pub(crate) fn manual(line: &str, session: Option<&Path>, control: &Control) -> Option<String> {
    if !policy::may_run(control.allow_bash, session.is_some()) {
        ui_eprintln!("Start with --allow-bash or use /tools in full-screen chat.");
        return None;
    }
    let raw = line.strip_prefix('!')?;
    let private = raw.starts_with('!');
    let command = raw.strip_prefix('!').unwrap_or(raw).trim();
    if command.is_empty() {
        return None;
    }
    let outcome = call(
        "bash",
        &json!({"command":command}).to_string(),
        session,
        control,
        None,
    );
    let Some(code) = outcome.exit_code else {
        if !control.cancelled.load(std::sync::atomic::Ordering::Relaxed) {
            ui_eprintln!("{}", crate::terminal::clean(&outcome.text));
        }
        return None;
    };
    if !policy::may_share(private, outcome.killed, control.check().is_err()) {
        return None;
    }
    let output = outcome
        .text
        .rsplit_once('\n')
        .map_or("", |(body, _)| body.trim_end());
    Some(format!(
        "I ran this command myself:\n$ {command}\n{output}\n[exit {code}]"
    ))
}

pub(crate) fn call(
    name: &str,
    arguments: &str,
    session: Option<&Path>,
    control: &Control,
    log: Option<&Path>,
) -> Outcome {
    dispatch(name, arguments, session, control, log, false)
}

/// Fixed local fixture operations only. Never run provider text, load a
/// profile, inherit a startup file or look up a program in the task PATH.
pub(crate) fn fixture(
    name: &str,
    arguments: &str,
    session: Option<&Path>,
    control: &Control,
    log: Option<&Path>,
) -> Outcome {
    dispatch(name, arguments, session, control, log, true)
}

fn dispatch(
    name: &str,
    arguments: &str,
    session: Option<&Path>,
    control: &Control,
    log: Option<&Path>,
    fixture: bool,
) -> Outcome {
    let Some(path) = session else {
        return Outcome::skipped("Tool unavailable. Nothing was run.".into());
    };
    if name != "bash" {
        return Outcome::skipped(format!("unknown tool {name}"));
    }
    match serde_json::from_str::<Args>(arguments) {
        Ok(args) => {
            let output = execute(args, path, control, log, fixture)
                .unwrap_or_else(|e| Outcome::skipped(format!("bash: {e}")));
            crate::terminal::tool_end(
                if control.cancelled.load(std::sync::atomic::Ordering::Relaxed) {
                    "[stopped]"
                } else {
                    &output.text
                },
            );
            output
        }
        Err(e) if e.is_syntax() || e.is_eof() => {
            Outcome::skipped("bash: arguments are not valid JSON. Nothing was run.".into())
        }
        Err(_) => Outcome::skipped(
            "bash: expected an object with a command string. Nothing was run.".into(),
        ),
    }
}

fn execute(
    args: Args,
    session: &Path,
    control: &Control,
    log: Option<&Path>,
    fixture: bool,
) -> Result<Outcome> {
    let raw = if args.timeout_s.is_null() {
        &control.bash_timeout
    } else {
        &args.timeout_s
    };
    let seconds = timeout(raw, 120)?;
    ensure!(!args.command.trim().is_empty(), "empty command");
    control.check()?;
    // Prepare the environment before a hook can run, a log can be created,
    // or the terminal can suggest that the command actually started.
    let source = if fixture {
        match args.command.as_str() {
            "printf alpha" => "printf alpha",
            "printf beta" => "printf beta",
            "exit 7" => "exit 7",
            // The bounded delay lets the driver stop the worker after its
            // first observable effect but before it checkpoints the result.
            "printf alpha; exec /bin/sleep 1" => "printf alpha; exec /bin/sleep 1",
            _ => anyhow::bail!("Not a permitted loopback fixture operation. Nothing was run."),
        }
    } else {
        args.command.as_str()
    };
    let mut command = if fixture || control.check_dir.is_some() {
        let mut command = Command::new("/bin/sh");
        command.arg("-c");
        command
    } else {
        let shell = interpreter(!control.shell_policy.is_null()).ok_or_else(|| {
            anyhow::anyhow!("Neither bash nor sh is available on PATH. Nothing was run.")
        })?;
        let mut command = Command::new(shell.path);
        crate::hooks::environment(&mut command, &control.shell_policy)?;
        command.args(shell.args);
        command
    };
    let cwd = match (&control.acp, &control.task) {
        _ if fixture => session.to_owned(),
        (Some(s), _) => s.cwd.clone(),
        (_, Some(task)) => {
            std::fs::create_dir_all(&task.workdir)
                .map_err(|e| anyhow::anyhow!("the tool call failed ({e})"))?;
            task.workdir.clone()
        }
        _ => std::env::current_dir()?,
    };
    // Check before hooks and file creation, not just before spawning.
    let workspace = control
        .session_program
        .as_ref()
        .filter(|p| !fixture && (log.is_some() || p.terminal_bound()));
    if let Some(program) = workspace {
        program.check_launch(control, session, &cwd)?;
    }
    if !fixture && control.check_dir.is_none() {
        if let Err(error) = crate::hooks::run(
            session,
            &cwd,
            "pre_bash",
            json!({"command":args.command}),
            Some(control),
        ) {
            let message = format!("blocked by hook: {error}");
            // Manual commands report the returned refusal themselves.
            if log.is_some() {
                ui_eprintln!("{}", crate::terminal::clean(&message));
            }
            anyhow::bail!(message);
        }
        control.check()?;
    }
    let mut file = if let Some(path) = log {
        std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .open(path)?
    } else {
        // Manual commands, including private !! commands, have no tool log.
        tempfile::tempfile()?
    };
    let header = format!("$ {}\n", args.command);
    std::io::Write::write_all(&mut file, header.as_bytes())?;
    let output_start = header.len() as u64;
    let start = Instant::now();
    if crate::terminal::enabled() {
        crate::terminal::tool(
            &args.command,
            args.description.as_str().unwrap_or_default(),
            log.is_none(),
            (!args.timeout_s.is_null()).then_some(seconds),
        );
    } else {
        ui_eprintln!(" ├─ $ {}", crate::terminal::clean(&args.command));
    }
    let home = control
        .task
        .as_ref()
        .map(|t| t.home.as_path())
        .or_else(|| session.parent().and_then(Path::parent))
        .ok_or_else(|| anyhow::anyhow!("Invalid session path"))?;
    if fixture {
        command.current_dir(session).env_clear();
    } else if let Some(work) = &control.check_dir {
        ensure!(
            args.command == crate::maintenance::CHECK_COMMAND,
            "Only the connectivity check command is allowed"
        );
        command
            .current_dir(work)
            .env_clear()
            .env("PATH", "/usr/bin:/bin");
    } else {
        crate::git::isolate_linked(&mut command, &cwd);
        command.current_dir(&cwd);
    }
    // A hook or an earlier command in the same response may have moved
    // the workspace. Recheck both model launches and terminal commands.
    if let Some(program) = workspace {
        program.check_launch(control, session, &cwd)?;
        control.check()?;
    }
    let mut child = command
        .env("CODER_SESSION", session)
        .env("CODER_HOME", home)
        .env("FREEHAND_SESSION", session)
        .arg(source)
        .stdin(Stdio::null())
        .stdout(file.try_clone()?)
        .stderr(file.try_clone()?)
        .process_group(0)
        .spawn()?;
    let mut offset = 0;
    let status = loop {
        let status = child.wait_timeout(Duration::from_millis(40))?;
        if crate::terminal::enabled() && status.is_none() {
            let size = file.metadata()?.len().saturating_sub(output_start);
            if size != offset {
                offset = size;
                if let Ok(preview) = live_preview(&file, output_start, size) {
                    crate::terminal::tool_progress(&preview);
                }
            }
        } else if !crate::terminal::enabled()
            && (control.interactive || control.acp.is_some())
            && offset < 40_000
        {
            let mut buf = [0; 8192];
            while offset < 40_000 {
                let Ok(n) = file.read_at(&mut buf, output_start + offset) else {
                    break;
                };
                if n == 0 {
                    break;
                }
                if let Some(s) = &control.acp {
                    s.progress(&String::from_utf8_lossy(&buf[..n]));
                } else {
                    ui_eprint!(
                        "{}",
                        crate::terminal::clean(&String::from_utf8_lossy(&buf[..n]))
                    );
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
    let killed = status.is_none();
    let status = if let Some(status) = status {
        status
    } else {
        let _ = killpg(Pid::from_raw(i32::try_from(child.id())?), Signal::SIGKILL);
        let _ = child.kill();
        child.wait()?
    };
    let duration = start.elapsed();
    let code = status
        .code()
        .unwrap_or_else(|| -status.signal().unwrap_or(1));
    let tail = if killed {
        format!("[killed after {seconds}s timeout]")
    } else {
        format!("[exit {code}, {:.1}s]", duration.as_secs_f64())
    };
    if !fixture && control.check_dir.is_none() {
        let _ = crate::hooks::run(
            session,
            &cwd,
            "post_bash",
            json!({"command":args.command,"exit_code":code,"duration_s":duration.as_secs_f64()}),
            Some(control),
        );
    }
    control.check()?;
    let (text, chars) = shown_output(file, log, output_start, control.output_chars)?;
    if control.interactive && !crate::terminal::enabled() {
        ui_eprintln!("{tail}");
    }
    if control.check_dir.is_some()
        && text.trim_end() == "freehand-check\nok"
        && tail.starts_with("[exit 0,")
    {
        control.check_tool.set(true);
    }
    let text = if text.trim().is_empty() {
        tail
    } else {
        format!("{}\n{tail}", text.trim_end_matches('\n'))
    };
    Ok(Outcome {
        text,
        chars,
        duration,
        exit_code: Some(code),
        killed,
    })
}

/// Read a bounded preview without moving the writer's file offset. Reading a
/// fresh tail keeps the activity line current even beyond the display budget.
fn live_preview(file: &std::fs::File, start: u64, len: u64) -> std::io::Result<String> {
    const HALF: u64 = 64 * 1024;
    let mut body = vec![0; len.min(HALF * 2) as usize];
    if len <= HALF * 2 {
        file.read_exact_at(&mut body, start)?;
        return Ok(String::from_utf8_lossy(&body).into_owned());
    }
    let (head, tail) = body.split_at_mut(HALF as usize);
    file.read_exact_at(head, start)?;
    file.read_exact_at(tail, start + len - HALF)?;
    Ok(format!(
        "{}\n… {} bytes omitted from preview …\n{}",
        String::from_utf8_lossy(head),
        len - 2 * HALF,
        String::from_utf8_lossy(tail)
    ))
}

/// Bound reads of large logs before truncating by Unicode character count.
fn shown_output(
    file: std::fs::File,
    path: Option<&Path>,
    start: u64,
    limit: usize,
) -> Result<(String, usize)> {
    const MAX_BYTES: u64 = 4_000_000;
    let len = file.metadata()?.len().saturating_sub(start);
    let location = path.map_or_else(String::new, |p| format!("; full output: {}", p.display()));
    // A background writer may still share the descriptor. Read this fixed
    // snapshot without moving its write position.
    let mut bytes = vec![0; len.min(MAX_BYTES) as usize];
    if len > MAX_BYTES {
        let (head, tail) = bytes.split_at_mut((MAX_BYTES / 2) as usize);
        file.read_exact_at(head, start)?;
        file.read_exact_at(tail, start + len - MAX_BYTES / 2)?;
        let omitted = format!("\n…[{} bytes omitted here{location}]…\n", len - MAX_BYTES);
        bytes.splice(
            (MAX_BYTES / 2) as usize..(MAX_BYTES / 2) as usize,
            omitted.bytes(),
        );
    } else {
        file.read_exact_at(&mut bytes, start)?;
    }
    let text = String::from_utf8_lossy(&bytes);
    let count = text.chars().count();
    if limit == 0 || count <= limit {
        return Ok((text.into_owned(), count));
    }
    let head = limit / 2;
    let start = text.char_indices().nth(head).map_or(text.len(), |(i, _)| i);
    let tail = limit - head;
    let end = text
        .char_indices()
        .rev()
        .nth(tail - 1)
        .map_or(0, |(i, _)| i);
    Ok((
        format!(
            "{}\n…[{} chars truncated{location}]…\n{}",
            &text[..start],
            count - limit,
            &text[end..]
        ),
        count,
    ))
}
