//! Notify the user once when an interactive turn takes at least thirty seconds.

// Rust guideline compliant 2026-08-12

use super::Screen;
use std::io::{self, Write};

#[derive(Debug, PartialEq)]
enum Notification {
    Quiet,
    Bell,
    System,
}

fn mode(elapsed: u64, setting: Option<&str>, mac: bool) -> Notification {
    if elapsed < 30 || setting == Some("off") {
        Notification::Quiet
    } else if setting == Some("system") && mac {
        Notification::System
    } else {
        Notification::Bell
    }
}

impl Screen {
    pub(super) fn notify(&self, elapsed: u64, status: &str) {
        if elapsed < 30 {
            return;
        }
        let Some(source) = &self.status.source else {
            return;
        };
        let settings =
            crate::config::settings(&crate::auth::Store(source.home.clone())).unwrap_or_default();
        match mode(
            elapsed,
            settings["notify"].as_str(),
            cfg!(target_os = "macos"),
        ) {
            Notification::Quiet => (),
            Notification::Bell => {
                let mut stdout = io::stdout().lock();
                let _ = stdout.write_all(b"\x07").and_then(|()| stdout.flush());
            }
            Notification::System => {
                let message = match status {
                    "done" | "replied" => "Turn finished".to_owned(),
                    other => format!("Turn ended ({other})"),
                };
                std::thread::spawn(move || system_message(&message));
            }
        }
    }
}

fn system_message(message: &str) {
    use std::{
        process::{Command, Stdio},
        time::Duration,
    };
    use wait_timeout::ChildExt;
    // Treat the message as data even if a new status contains punctuation.
    if let Ok(mut child) = Command::new("/usr/bin/osascript")
        .args([
            "-e",
            "on run argv\n display notification (item 1 of argv) with title \"Coder\"\nend run",
            message,
        ])
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        && !matches!(child.wait_timeout(Duration::from_secs(5)), Ok(Some(_)))
    {
        let _ = child.kill();
        let _ = child.wait();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn long_turns_notify_unless_disabled_and_use_the_bell_outside_macos() {
        for setting in [None, Some("bell"), Some("system"), Some("off")] {
            assert_eq!(mode(29, setting, true), Notification::Quiet);
        }
        assert_eq!(mode(30, None, true), Notification::Bell);
        assert_eq!(mode(30, Some("system"), true), Notification::System);
        assert_eq!(mode(30, Some("system"), false), Notification::Bell);
        assert_eq!(mode(3600, Some("off"), true), Notification::Quiet);
    }
}
