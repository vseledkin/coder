//! Run user-configured lifecycle hooks and filter the environment of Bash tools.

// Rust guideline compliant 2026-08-12

use crate::{auth::Store, config, control::Control, session::Session};
use anyhow::{Context, Result, bail, ensure};
use glob::Pattern;
use serde_json::{Value, json};
use std::{
    env,
    fs::File,
    io::{Read, Seek, Write},
    os::unix::process::{CommandExt, ExitStatusExt},
    path::Path,
    process::{Command, Stdio},
    time::{Duration, Instant},
};
use wait_timeout::ChildExt;

const CORE: &[&str] = &[
    "HOME",
    "LANG",
    "LC_ALL",
    "LC_CTYPE",
    "LOGNAME",
    "PATH",
    "SHELL",
    "TERM",
    "TMPDIR",
    "USER",
    "TZ",
    "FREEHAND_HOME",
    "FREEHAND_SESSION",
    "CODER_HOME",
    "CODER_SESSION",
];

pub(crate) fn environment(command: &mut Command, policy: &Value) -> Result<()> {
    if policy.is_null() {
        return Ok(());
    }
    ensure!(
        policy.is_object(),
        "Expected an object for shell_environment_policy"
    );
    // A misspelled type must not quietly restore full inheritance.
    ensure!(
        policy["inherit"].is_null() || policy["inherit"].is_string(),
        "Expected a string for shell_environment_policy.inherit"
    );
    ensure!(
        policy["ignore_default_excludes"].is_null()
            || policy["ignore_default_excludes"].is_boolean(),
        "Expected a boolean for shell_environment_policy.ignore_default_excludes"
    );
    ensure!(
        policy["set"].is_null() || policy["set"].is_object(),
        "Expected an object for shell_environment_policy.set"
    );
    let inherit = policy["inherit"]
        .as_str()
        .unwrap_or("all")
        .to_ascii_lowercase();
    ensure!(
        matches!(inherit.as_str(), "all" | "core" | "none"),
        "Unknown shell environment inheritance"
    );
    let patterns = |name: &str| -> Result<Vec<Pattern>> {
        if policy[name].is_null() {
            return Ok(vec![]);
        }
        policy[name]
            .as_array()
            .context("Expected environment pattern list")?
            .iter()
            .map(|v| {
                let mut pattern = v
                    .as_str()
                    .context("Expected environment pattern")?
                    .to_uppercase();
                // Environment names use fnmatch wildcards. A run of stars
                // has no recursive directory meaning, even inside a name.
                let mut star = false;
                pattern.retain(|c| {
                    let repeat = star && c == '*';
                    star = c == '*';
                    !repeat
                });
                Ok(Pattern::new(&pattern)?)
            })
            .collect()
    };
    let exclude = patterns("exclude")?;
    let only = patterns("include_only")?;
    command.env_clear();
    for (name, value) in env::vars_os() {
        // Noninteractive Bash reads BASH_ENV even with --noprofile. The
        // startup file could reintroduce values removed by this policy.
        if name == "BASH_ENV" {
            continue;
        }
        let key = name.to_string_lossy();
        if inherit == "none" || (inherit == "core" && !CORE.contains(&key.as_ref())) {
            continue;
        }
        let upper = key.to_uppercase();
        if (policy["ignore_default_excludes"] == false
            && ["KEY", "TOKEN", "SECRET"].iter().any(|s| upper.contains(s)))
            || exclude.iter().any(|p| p.matches(&upper))
            || (!only.is_empty() && !only.iter().any(|p| p.matches(&upper)))
        {
            continue;
        }
        command.env(name, value);
    }
    if let Some(set) = policy["set"].as_object() {
        for (key, value) in set {
            let text = match value {
                Value::Null => continue,
                Value::String(s) => s.clone(),
                // Preserve Freehand's str(bool) for imported configurations.
                Value::Bool(true) => "True".into(),
                Value::Bool(false) => "False".into(),
                other => other.to_string(),
            };
            // execve encodes each pair as NAME=VALUE. Reject ambiguous
            // keys without printing names or values in tool output.
            ensure!(
                !key.is_empty() && !key.contains(['=', '\0']) && !text.contains('\0'),
                "Invalid variable in shell_environment_policy.set"
            );
            command.env(key, text);
        }
    }
    Ok(())
}

fn reason(mut file: File) -> Result<String> {
    file.rewind()?;
    let mut bytes = vec![];
    file.take(65536).read_to_end(&mut bytes)?;
    Ok(String::from_utf8_lossy(&bytes)
        .trim()
        .chars()
        .take(1000)
        .collect())
}

fn invoke(spec: &Value, cwd: &Path, event: &Value, control: Option<&Control>) -> Result<()> {
    let Some(cmd) = spec
        .as_str()
        .or_else(|| spec["command"].as_str())
        .filter(|s| !s.trim().is_empty())
    else {
        bail!("Invalid hook command")
    };
    let seconds = spec["timeout_s"]
        .as_f64()
        .or_else(|| spec["timeout_s"].as_str()?.trim().parse().ok())
        .filter(|n| n.is_finite())
        .unwrap_or(15.)
        .clamp(1., 120.);
    // File-backed streams avoid hanging on inherited pipes or a hook that ignores stdin.
    let mut input = tempfile::tempfile()?;
    writeln!(input, "{event}")?;
    input.rewind()?;
    let out = tempfile::tempfile()?;
    let err = tempfile::tempfile()?;
    let mut shell = Command::new("/bin/sh");
    crate::git::isolate_linked(&mut shell, cwd);
    let mut child = shell
        .args(["-c", cmd])
        .current_dir(cwd)
        .stdin(Stdio::from(input))
        .stdout(out.try_clone()?)
        .stderr(err.try_clone()?)
        .process_group(0)
        .spawn()?;
    let start = Instant::now();
    let timeout = Duration::from_secs_f64(seconds);
    loop {
        let remaining = timeout.saturating_sub(start.elapsed());
        if let Some(status) = child.wait_timeout(remaining.min(Duration::from_millis(40)))? {
            if status.success() {
                return Ok(());
            }
            for file in [err, out] {
                let message = reason(file)?;
                if !message.is_empty() {
                    bail!("{message}");
                }
            }
            let code = status
                .code()
                .unwrap_or_else(|| -status.signal().unwrap_or(1));
            bail!("hook exited with status {code}");
        }
        if start.elapsed() >= timeout || control.is_some_and(|c| c.check().is_err()) {
            let _ = nix::sys::signal::killpg(
                nix::unistd::Pid::from_raw(child.id() as i32),
                nix::sys::signal::Signal::SIGKILL,
            );
            let _ = child.kill();
            child.wait()?;
            if let Some(c) = control {
                c.check()?;
            }
            bail!("hook timed out after {seconds}s");
        }
    }
}

pub(crate) fn run(
    dir: &Path,
    cwd: &Path,
    name: &str,
    mut event: Value,
    control: Option<&Control>,
) -> Result<()> {
    let home = control
        .and_then(|c| c.task.as_ref().map(|t| t.home.as_path()))
        .or_else(|| dir.parent().and_then(Path::parent))
        .context("Missing session home")?;
    // Never take executable hooks from project files or editable session metadata.
    let settings = config::settings(&Store(home.into()))?;
    let Some(spec) = settings["hooks"].get(name).filter(|v| !v.is_null()) else {
        return Ok(());
    };
    event["event"] = json!(name);
    event["session"] = json!(dir.file_name().and_then(|s| s.to_str()));
    event["cwd"] = json!(cwd);
    if name == "post_bash"
        && let Some(seconds) = event["duration_s"].as_f64()
    {
        event["duration_s"] = json!((seconds * 1000.).round_ties_even() / 1000.);
    }
    let specs = spec
        .as_array()
        .map(Vec::as_slice)
        .unwrap_or_else(|| std::slice::from_ref(spec));
    for item in specs {
        let result = invoke(item, cwd, &event, control);
        if name == "pre_bash" {
            result?;
        }
    }
    Ok(())
}

pub(crate) fn start(s: &Session) {
    let _ = run(&s.dir.0, &s.record.cwd, "on_session_start", json!({}), None);
}
pub(crate) fn finish(s: &Session, status: &str, start: Instant) {
    let elapsed = (start.elapsed().as_secs_f64() * 10.).round_ties_even() / 10.;
    let _ = run(
        &s.dir.0,
        &s.record.cwd,
        "post_turn",
        json!({"status":status,"elapsed_s":elapsed}),
        None,
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn core_none_and_include_only_apply_before_overrides() {
        for policy in [
            json!({"inherit":"none","set":{"CUSTOM":"1"}}),
            json!({"inherit":"core","include_only":["path"],"exclude":["HOME"],"set":{"CUSTOM":"1"}}),
        ] {
            let mut cmd = Command::new("/usr/bin/env");
            environment(&mut cmd, &policy).unwrap();
            let out = String::from_utf8(cmd.output().unwrap().stdout).unwrap();
            assert!(out.lines().any(|s| s == "CUSTOM=1"));
            assert!(
                out.lines()
                    .all(|s| s.starts_with("PATH=") || s == "CUSTOM=1")
            );
            assert_eq!(
                out.lines().any(|s| s.starts_with("PATH=")),
                policy["inherit"] == "core"
            );
        }
    }
    #[test]
    fn blocking_hook_with_large_stdin_times_out() {
        let temp = tempfile::tempdir().unwrap();
        let event = json!({"command":"x".repeat(200_000)});
        let start = Instant::now();
        let err = invoke(
            &json!({"command":"sleep 30","timeout_s":1}),
            temp.path(),
            &event,
            None,
        )
        .unwrap_err();
        assert!(err.to_string().contains("timed out"));
        assert!(start.elapsed() < Duration::from_secs(5));
    }
}
