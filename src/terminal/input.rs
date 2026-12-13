//! Handle terminal editing, history, completions and local UI commands.

// Rust guideline compliant 2026-08-12

use super::{Entry, Screen, clean};
use crossterm::{
    cursor::{Hide, Show},
    event::{
        DisableBracketedPaste, DisableMouseCapture, EnableBracketedPaste, KeyCode as K, KeyEvent,
        KeyModifiers as M,
    },
    execute,
    style::ResetColor,
    terminal::{self, EnterAlternateScreen, LeaveAlternateScreen},
};
use serde_json::Value;
use std::{
    env, fs,
    io::{self, Write},
    process::{Command, Stdio},
    sync::{
        atomic::{AtomicBool, Ordering},
        mpsc,
    },
    time::{Duration, Instant},
};
use unicode_segmentation::UnicodeSegmentation;

pub(super) const COMMANDS: &[(&str, &str)] = &[
    (
        "diff",
        "file changes since your last message (/diff all: since the first; /diff PATH: one file)",
    ),
    (
        "undo",
        "put the files back as they were before your last message",
    ),
    (
        "copy",
        "copy the model's last reply (/copy 2: the one before it; /copy code: a code block in it)",
    ),
    (
        "fork",
        "copy this conversation into a new session and go on there (also /branch)",
    ),
    ("context", "open the model's editable transcript in $EDITOR"),
    (
        "thinking",
        "show the model's reasoning summaries (full) or leave them out",
    ),
    (
        "export",
        "save this session as a web page (or Markdown: /export notes.md)",
    ),
    ("new", "start a new session in this directory"),
    ("resume", "switch to an earlier session by ID"),
    ("rename", "give this session a title"),
    (
        "status",
        "model, credentials, context and cost of this session",
    ),
    ("quit", "leave (Ctrl-D also works)"),
    ("model", "switch the model"),
    ("effort", "reasoning effort"),
    ("usage", "this session's tokens and cost"),
    (
        "login",
        "sign in with ChatGPT, or save an OpenAI or Anthropic API key",
    ),
    ("logout", "remove the ChatGPT sign-in or a saved API key"),
    ("mcp", "your MCP servers and their tools"),
    ("skills", "the skills a new session here is told about"),
    ("theme", "dark or light colours, or auto (the terminal's)"),
    ("vim", "vim keys in the input, or back to the usual ones"),
    (
        "mouse",
        "turn mouse capture off (the terminal selects) or back on (wheel scrolls, drag copies)",
    ),
    ("help", "commands and keys"),
    ("init", "create or improve AGENTS.md"),
    ("review", "review uncommitted changes"),
];

// Keep additional CLI commands searchable by name.
const EXTRA: &[(&str, &str)] = &[
    ("sessions", "list conversations"),
    ("compact", "summarize older context"),
    ("rewind", "return to an earlier message"),
    ("git", "inspect status or diff"),
    ("worktree", "list linked worktrees"),
];

fn files() -> Vec<String> {
    let list = Command::new("git")
        .args([
            "-c",
            "core.fsmonitor=false",
            "ls-files",
            "-z",
            "--cached",
            "--others",
            "--exclude-standard",
            "--",
            ".",
        ])
        .output();
    if let Ok(out) = list
        && out.status.success()
    {
        return String::from_utf8_lossy(&out.stdout)
            .split_terminator('\0')
            .filter(|s| !s.chars().any(char::is_control))
            .take(50000)
            .map(String::from)
            .collect();
    }
    fs::read_dir(".")
        .into_iter()
        .flatten()
        .flatten()
        .filter_map(|e| e.file_name().into_string().ok())
        .filter(|s| !s.chars().any(char::is_control))
        .collect()
}

impl Screen {
    fn local(&mut self, text: &str) -> bool {
        let (cmd, arg) = text.split_once(' ').unwrap_or((text, ""));
        let result = match cmd {
            "/copy" => self.copy(arg).unwrap_or_else(|e| e.to_string()),
            _ => return false,
        };
        self.log.push(Entry::Note(result, true));
        true
    }
    fn copy(&self, arg: &str) -> anyhow::Result<String> {
        use anyhow::Context;
        let n = if arg.is_empty() || arg == "code" {
            1
        } else {
            arg.parse::<usize>()?
        };
        let reply = self
            .log
            .entries
            .iter()
            .rev()
            .filter_map(|e| {
                if let Entry::Reply(s) = e {
                    Some(s.as_str())
                } else {
                    None
                }
            })
            .nth(n.checked_sub(1).context("Reply numbers start at 1")?)
            .context("No matching reply")?;
        let value = if arg == "code" {
            reply
                .split("```")
                .nth(1)
                .and_then(|s| s.split_once('\n'))
                .context("No fenced code block")?
                .1
                .trim_end()
        } else {
            reply
        };
        Self::clipboard(value)
    }
    pub(super) fn clipboard(value: &str) -> anyhow::Result<String> {
        use anyhow::{Context, ensure};
        let mut cmd = if cfg!(target_os = "macos") {
            Command::new("/usr/bin/pbcopy")
        } else if env::var_os("WAYLAND_DISPLAY").is_some() {
            Command::new("wl-copy")
        } else {
            let mut c = Command::new("xclip");
            c.args(["-selection", "clipboard"]);
            c
        };
        let mut proc = cmd
            .stdin(Stdio::piped())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()?;
        proc.stdin
            .take()
            .context("Missing clipboard input")?
            .write_all(value.as_bytes())?;
        ensure!(proc.wait()?.success(), "Clipboard unavailable");
        Ok("Copied to clipboard".into())
    }
    pub(super) fn set_input(&mut self, s: String) {
        self.cursor = s.len();
        self.input = s;
        self.selected = 0;
    }
    pub(super) fn insert(&mut self, s: &str) {
        self.input.insert_str(self.cursor, s);
        self.cursor += s.len();
        self.selected = 0;
    }
    pub(super) fn choices(&mut self) -> Vec<String> {
        if self.menu_closed {
            return vec![];
        }
        let q = &self.input[..self.cursor];
        if self.history_search {
            return self
                .history
                .iter()
                .rev()
                .filter(|s| s.contains(q))
                .take(40)
                .cloned()
                .collect();
        }
        if self.search {
            return vec![];
        }
        if let Some(prefix) = q.strip_prefix("/resume ") {
            return self
                .sessions
                .iter()
                .filter(|(id, title)| {
                    id.starts_with(prefix) || title.to_lowercase().contains(&prefix.to_lowercase())
                })
                .map(|(id, _)| format!("/resume {id}"))
                .collect();
        }
        if let Some((command, prefix)) = q.split_once(' ') {
            let options: &[&str] = match command {
                "/theme" => &["auto", "light", "dark"],
                "/thinking" => &["titles", "full", "off"],
                "/login" | "/logout" => &["chatgpt", "openai", "anthropic"],
                _ => &[],
            };
            if !options.is_empty() {
                return options
                    .iter()
                    .filter(|name| name.starts_with(prefix))
                    .map(|name| format!("{command} {name}"))
                    .collect();
            }
        }
        if let Some(prefix) = q.strip_prefix("/model ") {
            let models: Value =
                serde_json::from_str(include_str!("../models.json")).unwrap_or_default();
            return models
                .as_object()
                .into_iter()
                .flat_map(|m| m.keys())
                .filter(|m| m.contains(prefix))
                .map(|m| format!("/model {m}"))
                .collect();
        }
        if let Some(prefix) = q.strip_prefix("/effort ") {
            return ["none", "low", "medium", "high", "xhigh", "max"]
                .iter()
                .filter(|s| s.starts_with(prefix))
                .map(|m| format!("/effort {m}"))
                .collect();
        }
        if let Some(prefix) = q.strip_prefix('/')
            && !prefix.contains(' ')
        {
            return COMMANDS
                .iter()
                .chain(EXTRA.iter().filter(|_| !prefix.is_empty()))
                .map(|(s, _)| *s)
                .chain(self.commands.iter().map(String::as_str))
                .filter(|s| s.starts_with(prefix))
                .map(|s| format!("/{s}"))
                .collect();
        }
        if let Some(word) = q.split_whitespace().last().filter(|w| q.ends_with(w))
            && let Some(part) = word.strip_prefix('@')
        {
            return self
                .files
                .get_or_insert_with(files)
                .iter()
                .filter(|s| s.contains(part))
                .take(50)
                .map(|s| format!("@{s}"))
                .collect();
        }
        vec![]
    }
    pub(super) fn accept(&mut self, value: &str) {
        if value.starts_with('@') && !self.history_search {
            let at = self.input[..self.cursor].rfind('@').unwrap_or(self.cursor);
            let quoted;
            let value = if value.contains(' ') {
                quoted = format!("@\"{}\"", &value[1..]);
                &quoted
            } else {
                value
            };
            self.input.replace_range(at..self.cursor, value);
            self.cursor = at + value.len();
            self.insert(" ");
        } else {
            self.set_input(value.to_owned());
        }
        self.history_search = false;
    }
    pub(super) fn history(&mut self, previous: bool) {
        let n = self.history.len();
        if self.index.is_none() {
            self.draft = self.input.clone();
        }
        let index = self.index.unwrap_or(n);
        let next = if previous {
            index.saturating_sub(1)
        } else {
            (index + 1).min(n)
        };
        self.index = (next < n).then_some(next);
        self.set_input(self.history.get(next).unwrap_or(&self.draft).clone());
    }
    fn editor(&mut self) -> io::Result<()> {
        let mut file = tempfile::Builder::new().suffix(".md").tempfile()?;
        file.write_all(self.input.as_bytes())?;
        self.external_editor(file.path())?;
        self.set_input(clean(fs::read_to_string(file.path())?.trim_end()));
        Ok(())
    }
    pub(super) fn external_editor(&mut self, path: &std::path::Path) -> io::Result<()> {
        let program = env::var("VISUAL")
            .or_else(|_| env::var("EDITOR"))
            .unwrap_or_else(|_| "vi".into());
        self.run_external(
            Command::new("sh")
                .args(["-c", r#"exec $CODER_EDITOR "$1""#, "coder"])
                .arg(path)
                .env("CODER_EDITOR", program),
        )
    }
    pub(super) fn run_external(&mut self, command: &mut Command) -> io::Result<()> {
        execute!(
            io::stdout(),
            ResetColor,
            Show,
            DisableMouseCapture,
            DisableBracketedPaste,
            LeaveAlternateScreen
        )?;
        terminal::disable_raw_mode()?;
        let status = command.status();
        terminal::enable_raw_mode()?;
        execute!(
            io::stdout(),
            EnterAlternateScreen,
            EnableBracketedPaste,
            Hide
        )?;
        self.clear = true;
        if !status?.success() {
            return Err(io::Error::other("Command did not complete successfully"));
        }
        Ok(())
    }
    pub(super) fn key(
        &mut self,
        k: KeyEvent,
        tx: &mpsc::Sender<String>,
        cancel: &AtomicBool,
    ) -> bool {
        let ctrl = k.modifiers.contains(M::CONTROL);
        let alt = k.modifiers.contains(M::ALT);
        let prev = self.input[..self.cursor]
            .grapheme_indices(true)
            .next_back()
            .map_or(0, |(i, _)| i);
        let next = self.cursor
            + self.input[self.cursor..]
                .graphemes(true)
                .next()
                .map_or(0, str::len);
        if self.help {
            match k.code {
                K::Esc | K::Char('?') => {
                    self.help = false;
                    return true;
                }
                K::Up => {
                    self.help_page = self.help_page.saturating_sub(1);
                    return true;
                }
                K::Down => {
                    self.help_page += 1;
                    return true;
                }
                _ => self.help = false,
            }
        }
        if self.search {
            match k.code {
                K::Esc | K::Char('c') if k.code == K::Esc || ctrl => {
                    self.search = false;
                    let draft = std::mem::take(&mut self.draft);
                    self.set_input(draft);
                    self.scroll = 0;
                    return true;
                }
                K::Enter | K::Up => {
                    self.match_at += 1;
                    return true;
                }
                K::Down => {
                    self.match_at = self.match_at.saturating_sub(1);
                    return true;
                }
                _ => self.match_at = 0,
            }
        }
        if self.vim && !ctrl && !alt {
            if !self.normal && k.code == K::Esc {
                self.normal = true;
                self.cursor = prev;
                self.menu_closed = true;
                return true;
            }
            if self.normal && matches!(k.code, K::Char(_)) {
                match k.code {
                    K::Char('i') => self.normal = false,
                    K::Char('a') => {
                        self.cursor = next;
                        self.normal = false;
                    }
                    K::Char('I') => {
                        self.cursor = 0;
                        self.normal = false;
                    }
                    K::Char('A') => {
                        self.cursor = self.input.len();
                        self.normal = false;
                    }
                    K::Char('h') => self.cursor = prev,
                    K::Char('l') => self.cursor = next,
                    K::Char('0') => self.cursor = 0,
                    K::Char('$') => {
                        self.cursor = self
                            .input
                            .grapheme_indices(true)
                            .next_back()
                            .map_or(0, |(i, _)| i)
                    }
                    K::Char('x') => {
                        self.input.drain(self.cursor..next);
                    }
                    K::Char('D') => self.input.truncate(self.cursor),
                    K::Char('k' | 'j') => self.history(k.code == K::Char('k')),
                    K::Char('w') => {
                        let tail = &self.input[self.cursor..];
                        self.cursor += tail
                            .find(char::is_whitespace)
                            .map_or(tail.len(), |i| tail.len() - tail[i..].trim_start().len());
                    }
                    K::Char('b') => {
                        self.cursor = self.input[..self.cursor]
                            .trim_end()
                            .split_word_bound_indices()
                            .next_back()
                            .map_or(0, |(i, _)| i);
                    }
                    _ => {}
                }
                return true;
            }
        }
        if self.menu_closed && !matches!(k.code, K::Enter | K::Tab) {
            self.menu_closed = false;
        }
        match k.code {
            K::Char('?') if self.input.is_empty() && !self.search => {
                self.help = true;
                self.help_page = 0;
            }
            K::Char('d') if ctrl && self.input.is_empty() => {
                cancel.store(true, Ordering::Relaxed);
                let _ = tx.send("/quit".into());
            }
            K::Char('c') if ctrl => {
                if self.busy.is_some() {
                    cancel.store(true, Ordering::Relaxed);
                }
                self.set_input(String::new());
                self.history_search = false;
                self.search = false;
            }
            K::Esc => {
                if self.busy.is_some() {
                    cancel.store(true, Ordering::Relaxed);
                } else if self.input.is_empty()
                    && self
                        .last_escape
                        .is_some_and(|t| t.elapsed() < Duration::from_millis(500))
                {
                    let _ = tx.send("/rewind".into());
                    self.last_escape = None;
                } else {
                    self.last_escape = Some(Instant::now());
                    self.set_input(String::new());
                    self.scroll = 0;
                    self.search = false;
                    self.history_search = false;
                }
            }
            K::Char('v') if ctrl => match crate::images::clipboard() {
                Ok(file) => {
                    self.insert(&format!("@\"{}\" ", file.path().display()));
                    self.images.push(file);
                }
                Err(e) => self.log.push(Entry::Note(e.to_string(), true)),
            },
            K::Char('g') if ctrl => {
                if let Err(e) = self.editor() {
                    self.log.push(Entry::Note(e.to_string(), true));
                }
            }
            K::Char('r') if ctrl => {
                self.history_search = !self.history_search;
                self.selected = 0;
                self.search = false;
            }
            K::Char('f') if ctrl => {
                if !self.search {
                    self.draft = self.input.clone();
                }
                self.search = true;
                self.match_at = 0;
                self.history_search = false;
                self.set_input(String::new());
            }
            K::Char('l') if ctrl => {
                self.clear = true;
                self.scroll = 0;
            }
            K::Char('o') if ctrl => self.expanded = !self.expanded,
            K::Char('p') if alt => self.set_input("/model ".into()),
            K::Char('a') if ctrl => self.cursor = 0,
            K::Char('e') if ctrl => self.cursor = self.input.len(),
            K::Char('u') if ctrl => {
                self.input.drain(..self.cursor);
                self.cursor = 0;
            }
            K::Char('w') if ctrl => {
                let start = self.input[..self.cursor]
                    .trim_end()
                    .split_word_bound_indices()
                    .next_back()
                    .map_or(0, |(i, _)| i);
                self.input.drain(start..self.cursor);
                self.cursor = start;
            }
            K::Char('j') if ctrl => self.insert("\n"),
            K::Enter if alt || k.modifiers.intersects(M::SHIFT | M::CONTROL) => self.insert("\n"),
            K::Enter | K::Tab => {
                let choices = self.choices();
                if let Some(value) = choices.get(self.selected) {
                    let fill_only =
                        k.code == K::Tab || self.history_search || value.starts_with('@');
                    self.accept(value);
                    self.menu_closed = true;
                    if fill_only {
                        return true;
                    }
                    if matches!(
                        value.as_str(),
                        "/rename"
                            | "/model"
                            | "/theme"
                            | "/effort"
                            | "/thinking"
                            | "/login"
                            | "/logout"
                    ) {
                        self.insert(" ");
                        self.menu_closed = false;
                        return true;
                    }
                }
                if k.code == K::Enter && self.input[..self.cursor].ends_with('\\') {
                    self.input.replace_range(self.cursor - 1..self.cursor, "\n");
                    return true;
                }
                if k.code == K::Enter && !self.input.trim().is_empty() {
                    let text = std::mem::take(&mut self.input);
                    self.index = None;
                    self.selected = 0;
                    self.cursor = 0;
                    self.scroll = 0;
                    self.history.push(text.clone());
                    self.menu_closed = false;
                    if self.local(&text) {
                        return true;
                    }
                    if self.busy.is_some() {
                        self.queued.push(text.clone());
                    } else if text.starts_with(['/', '!']) {
                        self.log.push(Entry::Note(format!(" › {text}"), false));
                    } else {
                        self.log.push(Entry::User(text.clone()));
                    }
                    return tx.send(text).is_ok();
                }
            }
            K::Char(c) if !ctrl && !alt => self.insert(&c.to_string()),
            K::Left => self.cursor = prev,
            K::Right => self.cursor = next,
            K::Home => self.cursor = 0,
            K::End => self.cursor = self.input.len(),
            K::Backspace => {
                self.input.drain(prev..self.cursor);
                self.cursor = prev;
                self.selected = 0;
            }
            K::Delete => {
                self.input.drain(self.cursor..next);
                self.selected = 0;
            }
            K::Up | K::Down => {
                let n = self.choices().len();
                if n == 0 || alt {
                    self.history(k.code == K::Up);
                } else {
                    self.selected = (self.selected + if k.code == K::Up { n - 1 } else { 1 }) % n;
                }
            }
            K::PageUp => self.scroll = self.scroll.saturating_add(self.height.max(1)),
            K::PageDown => self.scroll = self.scroll.saturating_sub(self.height.max(1)),
            _ => {}
        }
        true
    }
}
