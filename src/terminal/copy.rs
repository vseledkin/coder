//! Copy earlier Markdown replies and choose a fenced block without blocking the input loop.

// Rust guideline compliant 2026-08-12

use super::{Entry, Screen, dialog::Dialog, theme::fit};
use anyhow::{Context, Result, ensure};
use base64::{Engine, engine::general_purpose::STANDARD};
use pulldown_cmark::{CodeBlockKind, Event, Parser, Tag, TagEnd};
use std::{
    env,
    io::{self, Write},
    process::{Command, Stdio},
    sync::mpsc,
    time::Duration,
};
use wait_timeout::ChildExt;

struct Block {
    language: String,
    code: String,
}

fn blocks(markdown: &str) -> Vec<Block> {
    let mut found = Vec::new();
    let mut current = None;
    for event in Parser::new(markdown) {
        match event {
            Event::Start(Tag::CodeBlock(CodeBlockKind::Fenced(info))) => {
                current = Some(Block {
                    language: if info.is_empty() {
                        "text".into()
                    } else {
                        info.into_string()
                    },
                    code: String::new(),
                });
            }
            Event::Text(text) => {
                if let Some(block) = &mut current {
                    block.code.push_str(&text);
                }
            }
            Event::End(TagEnd::CodeBlock) => {
                if let Some(mut block) = current.take() {
                    block.code.truncate(block.code.trim_end_matches('\n').len());
                    found.push(block);
                }
            }
            _ => (),
        }
    }
    found
}

pub(super) struct Pending {
    choice: mpsc::Receiver<Option<String>>,
    blocks: Vec<Block>,
    from: String,
}

impl Screen {
    pub(super) fn copy(&mut self, args: &str) -> Result<()> {
        let mut args = args.split_whitespace().peekable();
        let code = args.next_if_eq(&"code").is_some();
        let usage = "Use /copy, /copy N or /copy code [N].";
        let n = args
            .next()
            .unwrap_or("1")
            .parse::<usize>()
            .ok()
            .context(usage)?;
        ensure!(args.next().is_none(), usage);
        let mut replies = self
            .log
            .entries
            .iter()
            .rev()
            .filter_map(|entry| match entry {
                Entry::Reply(text) if !text.trim().is_empty() => Some(text),
                _ => None,
            });
        let count = replies.clone().count();
        ensure!(count > 0, "No reply to copy yet.");
        if !(1..=count).contains(&n) {
            ensure!(count != 1, "There is 1 reply to copy from.");
            anyhow::bail!("There are {count} replies to copy from.");
        }
        let reply = replies.nth(n - 1).context("No matching reply")?;
        let which = if n == 1 {
            "last reply".into()
        } else {
            format!("reply {n} from the end")
        };
        if !code {
            let note = copied(reply, &which)?;
            self.log.push(Entry::Note(note, true));
            return Ok(());
        }
        let blocks = blocks(reply);
        ensure!(!blocks.is_empty(), "No code block in the model's {which}.");
        let from = format!("code block from the {which}");
        if let [block] = &blocks[..] {
            self.log
                .push(Entry::Note(copied(&block.code, &from)?, true));
            return Ok(());
        }
        let choices = blocks
            .iter()
            .enumerate()
            .map(|(i, block)| {
                let line = fit(block.code.trim().lines().next().unwrap_or_default(), 70);
                let lines = block.code.lines().count().max(1);
                (
                    i.to_string(),
                    format!(
                        "{line}   {} · {lines} {}",
                        block.language,
                        if lines == 1 { "line" } else { "lines" }
                    ),
                )
            })
            .collect();
        let (dialog, choice) = Dialog::local_picker(
            "Copy which code block?",
            &format!("From the model's {which}"),
            choices,
        );
        self.copy_picker = Some(Pending {
            choice,
            blocks,
            from,
        });
        self.dialog = Some(dialog);
        Ok(())
    }

    pub(super) fn finish_copy(&mut self) {
        if let Some(pending) = self.copy_picker.take()
            && let Ok(Some(selected)) = pending.choice.try_recv()
            && let Ok(i) = selected.parse::<usize>()
            && let Some(block) = pending.blocks.get(i)
        {
            let text = copied(&block.code, &pending.from).unwrap_or_else(|e| e.to_string());
            self.log.push(Entry::Note(text, true));
        }
    }

    pub(super) fn clipboard(text: &str) -> io::Result<()> {
        if env::var_os("SSH_CONNECTION").is_none() && native_copy(text).is_ok() {
            return Ok(());
        }
        // Only explicit copy actions may write OSC 52. Encode the payload so
        // neither reply content nor selected command output can terminate it.
        let mut terminal = io::stdout().lock();
        write!(
            terminal,
            "\x1b]52;c;{}\x07",
            STANDARD.encode(text.as_bytes())
        )?;
        terminal.flush()
    }
}

fn copied(text: &str, which: &str) -> Result<String> {
    Screen::clipboard(text)?;
    Ok(format!(
        "Copied the model's {which} ({} characters).",
        crate::history::grouped(text.chars().count() as u64)
    ))
}

fn native_copy(text: &str) -> Result<()> {
    let mut command = if cfg!(target_os = "macos") {
        Command::new("/usr/bin/pbcopy")
    } else if env::var_os("WAYLAND_DISPLAY").is_some() {
        Command::new("wl-copy")
    } else {
        let mut cmd = Command::new("xclip");
        cmd.args(["-selection", "clipboard"]);
        cmd
    };
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()?;
    let mut stdin = child.stdin.take().context("Missing clipboard input")?;
    std::thread::scope(|scope| {
        let written = scope.spawn(move || stdin.write_all(text.as_bytes()));
        let result = child.wait_timeout(Duration::from_secs(2));
        if !matches!(result, Ok(Some(_))) {
            let _ = child.kill();
            let _ = child.wait();
        }
        ensure!(
            result?.is_some_and(|status| status.success()),
            "Clipboard unavailable"
        );
        written.join().ok().context("Clipboard writer stopped")??;
        Ok(())
    })
}
