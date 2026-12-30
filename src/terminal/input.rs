//! Handle terminal editing, history, completions and local UI commands.

// Rust guideline compliant 2026-08-12

use super::{Entry, Prompt, Screen, clean, paste};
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
use std::{
    borrow::Cow,
    io,
    process::Command,
    sync::{
        atomic::{AtomicBool, Ordering},
        mpsc,
    },
    time::{Duration, Instant},
};
use unicode_segmentation::GraphemeCursor;

/// Byte range of a possible unbracketed drop in this edit. A burst means
/// that at least two consecutive characters arrived in one terminal read.
pub(super) struct DropPath {
    start: usize,
    end: usize,
    burst: bool,
}

pub(super) const COMMANDS: &[(&str, &str)] = &[
    (
        "diff",
        "file changes since your last message (/diff all: since the first; /diff PATH: one file)",
    ),
    ("undo", "preview and undo the last recorded file changes"),
    (
        "copy",
        "copy a reply with /copy [N] or choose a code block with /copy code [N]",
    ),
    (
        "fork",
        "copy this conversation into a new session and go on there (also /branch)",
    ),
    ("context", "open the model's editable transcript in $EDITOR"),
    (
        "thinking",
        "show reasoning titles, full summaries, or turn them off",
    ),
    (
        "export",
        "save this session as a web page (or Markdown: /export notes.md)",
    ),
    ("compact", "summarize older context"),
    ("new", "start a new session in this directory"),
    (
        "resume",
        "switch sessions (Ctrl+A all folders, Ctrl+R rename, Ctrl+D trash)",
    ),
    ("rename", "give this session a title"),
    (
        "status",
        "model, credentials, context and cost of this session",
    ),
    ("sessions", "list conversations"),
    (
        "goal",
        "pursue an objective · /goal [edit|pause|resume|clear]",
    ),
    ("coderscope", "watch this Sigil chat live or open Sessions"),
    ("rewind", "return to an earlier message"),
    ("quit", "leave (Ctrl-D also works)"),
    ("git", "inspect status or diff"),
    ("worktree", "list linked worktrees"),
    ("model", "choose a model across connections"),
    (
        "model-info",
        "current model limits, pricing, capabilities and sources",
    ),
    ("effort", "reasoning effort"),
    ("usage", "this session's tokens and cost"),
    ("provider", "switch this conversation to a saved connection"),
    ("login", "choose a provider and sign in or save an API key"),
    ("logout", "choose a saved credential to remove"),
    ("tools", "enable or disable Bash for this chat"),
    ("mcp", "your MCP servers and their tools"),
    ("skills", "the skills a new session here is told about"),
    (
        "voice",
        "local dictation · double Space to talk/stop · triple Space to mute/unmute",
    ),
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

pub(crate) fn reserved(name: &str) -> bool {
    matches!(name, "exit" | "clear" | "branch")
        || COMMANDS
            .iter()
            .any(|(key, _)| *key == name && !matches!(name, "init" | "review"))
}

// Keep a directory completion open while the user picks its next component.
// A literal @ in a path does not start another mention.
fn file_query(input: &str) -> Option<(usize, Cow<'_, str>)> {
    let mut end = 0;
    for (at, _) in input.match_indices('@') {
        if at < end || (at != 0 && !input[..at].ends_with(char::is_whitespace)) {
            continue;
        }
        let part = &input[at + 1..];
        if let Some(quote @ ('"' | '\'')) = part.chars().next() {
            let tail = &part[1..];
            // Mirror images::quoted_path. A quoted name can itself contain
            // space-@ or an escaped double quote, even in a folder prefix.
            if let Some((i, _)) = tail
                .match_indices(quote)
                .find(|(i, _)| quote != '"' || !tail[..*i].ends_with('\\'))
            {
                end = at + 2 + i + 1;
                continue;
            }
            let query = if quote == '"' && tail.contains("\\\"") {
                Cow::Owned(tail.replace("\\\"", "\""))
            } else {
                Cow::Borrowed(tail)
            };
            return Some((at, query));
        }
        if !part.contains(char::is_whitespace) {
            return Some((at, Cow::Borrowed(part)));
        }
        if !part
            .char_indices()
            .any(|(i, c)| c.is_whitespace() && !(c == ' ' && part[..i].ends_with('\\')))
        {
            return Some((at, Cow::Owned(part.replace("\\ ", " "))));
        }
    }
    None
}

impl Screen {
    pub(super) fn command_hint(&self, line: &str) -> String {
        let cmd = line.split_whitespace().next().unwrap_or_default();
        let name = cmd.trim_start_matches('/');
        // Compare names only. A suggestion must never replace the typed command.
        let best = COMMANDS
            .iter()
            .map(|(key, _)| *key)
            .chain(self.commands.keys().map(String::as_str))
            .filter(|s| s.len().abs_diff(name.len()) <= 3)
            .map(|s| (s, strsim::normalized_damerau_levenshtein(name, s)))
            .filter(|(_, score)| *score >= 0.6)
            .max_by(|a, b| a.1.total_cmp(&b.1));
        let hint = best.map_or_else(String::new, |(s, _)| format!(" Did you mean /{s}?"));
        format!("Unknown command {cmd}.{hint} See /help. A leading space sends it as text.")
    }

    pub(super) fn pasted_message(&self) -> bool {
        self.prompt().is_none() && paste::literal(&self.input, &self.pastes)
    }

    pub(super) fn shell_mode(&self) -> bool {
        self.input.starts_with('!') && !self.pasted_message()
    }

    pub(super) fn command_draft(&self) -> bool {
        // Custom commands, skills, /init and /review send a message.
        // Their arguments can carry screenshots just like ordinary prose.
        if let Some((name, _)) = self
            .input
            .strip_prefix('/')
            .and_then(|s| s.split_once(char::is_whitespace))
            && (matches!(name, "init" | "review") || self.commands.contains_key(name))
        {
            return false;
        }
        self.input.trim_start().starts_with(['!', '/']) && !self.pasted_message()
    }

    /// Only text follow-ups enter the agent's inbox. A command which modifies
    /// the conversation needs an explicit submission after the turn finishes.
    fn prepare_submission(&self) -> anyhow::Result<Option<String>> {
        use anyhow::{Context, bail};
        let literal = self.pasted_message();
        if self.status.antigravity.is_some() {
            if self.busy.is_some() && !matches!(self.input.as_str(), "/quit" | "/exit") {
                bail!("Wait for Antigravity to finish or press Esc to cancel");
            }
            if !self.drops.is_empty() || self.input.starts_with('!') {
                bail!(
                    "Antigravity accepts text only here, not attachments or local shell commands"
                );
            }
            return Ok(literal.then(|| self.input.clone()));
        }
        if !self.drops.outputs.is_empty()
            && self.drops.output_markers(&self.input).next().is_some()
            && (self.busy.is_some()
                || !literal
                    && (self.input.starts_with('!') || crate::console::is_command(&self.input)))
        {
            bail!("Send command output in a regular message once the turn finishes");
        }
        let mut expanded = literal.then(|| self.input.clone());
        if self.busy.is_none() || self.shell_mode() {
            return Ok(expanded);
        }
        if !literal && crate::console::is_command(&self.input) {
            let cmd = self.input.split_whitespace().next().unwrap_or_default();
            if crate::console::live_command(cmd)
                || matches!(cmd, "/copy" | "/quit" | "/exit" | "/voice")
            {
                return Ok(None);
            }
            if reserved(&cmd[1..]) {
                bail!("Run this command once the turn finishes · Esc stops it");
            }
            let source = self.status.source.as_ref().context("No active session")?;
            let store = crate::auth::Store(source.home.clone());
            let permitted = self
                .status
                .live
                .as_ref()
                .is_some_and(|s| s.project_instructions);
            let project = crate::project::Project::permitted(&store, permitted)?;
            expanded = crate::skills::expand(&store, project.as_ref(), self.input.trim_end())?;
            if expanded.is_none() {
                bail!("{}", self.command_hint(&self.input));
            }
        }
        // The same draft selects attachments at idle submission. A path
        // that only occurs in a command template is just prompt text.
        let prompt = self.input.as_str();
        if crate::images::references(prompt).next().is_some()
            || crate::images::markers(prompt).any(|m| self.drops.images.contains_key(m.as_str()))
            || crate::images::mentioned(prompt).next().is_some()
        {
            bail!("Send images once the turn finishes · Esc stops it");
        }
        Ok(expanded)
    }

    fn local(&mut self, text: &str) -> bool {
        // A stray space left by the dictation trigger must never turn the
        // stop command into a message. Keep the literal escape for other commands.
        if text.split_whitespace().eq(["/voice", "off"]) {
            self.voice_command("off");
            return true;
        }
        let (cmd, arg) = text.split_once(char::is_whitespace).unwrap_or((text, ""));
        if cmd == "/voice" {
            self.voice_command(arg.trim());
            return true;
        }
        if self.busy.is_some() && crate::console::live_command(cmd) {
            self.run_live(cmd, arg.trim());
            return true;
        }
        if cmd != "/copy" {
            return false;
        }
        if let Err(error) = self.copy(arg) {
            self.notice(error.to_string(), true);
        }
        true
    }
    pub(super) fn set_input(&mut self, s: String) {
        self.voice_detach();
        self.model_menu.pending = None;
        self.edits = Default::default();
        self.vi.pending = Default::default();
        self.column = None;
        self.cursor = s.len();
        self.input = s;
        self.selected = 0;
    }
    fn recall_input(&mut self, text: String, index: Option<usize>) {
        // After a restart the journal contains the original text, without
        // the transient fold. Rebuild it before interpreting the prefix.
        self.set_input(text);
        if index.is_some_and(|i| i < self.stored_inputs)
            && self.input.starts_with(['!', '/'])
            && paste::large(&self.input)
            && !self.input.starts_with("!!")
            && !paste::literal(&self.input, &self.pastes)
        {
            self.register_paste(0..self.input.len());
        } else if let Some(index) = index {
            self.restore_marks(index);
        }
    }

    // An edit can join the text on either side of it into a single glyph.
    // Keep the cursor after that glyph, even when it extends into the suffix.
    pub(super) fn align_cursor(&mut self) {
        if self.cursor == 0 || self.cursor == self.input.len() {
            return;
        }
        let mut at = GraphemeCursor::new(self.cursor, self.input.len(), true);
        if at.is_boundary(&self.input, 0) == Ok(false)
            && let Ok(Some(end)) = at.next_boundary(&self.input, 0)
        {
            self.cursor = end;
        }
    }

    pub(super) fn insert(&mut self, s: &str) {
        self.column = None;
        self.replace_text(self.cursor..self.cursor, s);
        self.cursor += s.len();
        self.align_cursor();
        self.selected = 0;
    }
    fn paste_image(&mut self, text: &str) -> bool {
        if self.prompt().is_none()
            && !self.command_draft()
            && let Some(paths) = crate::images::pasted_paths(text)
        {
            self.insert_images(paths);
            return true;
        }
        false
    }

    fn insert_images(&mut self, paths: Vec<String>) {
        self.checkpoint(false);
        for path in paths {
            let bytes = match crate::images::read(
                std::path::Path::new(&path),
                self.status.image_limit.unwrap_or(crate::images::LIMIT),
            ) {
                Ok(bytes) if crate::images::format(&bytes).is_some() => bytes,
                _ => {
                    self.notice(
                        format!("Could not attach {path} (invalid or too large)"),
                        true,
                    );
                    continue;
                }
            };
            self.drops.images.insert(path.clone(), bytes);
            let left = &self.input[..self.cursor];
            let boundary = |s: &str| s.is_empty() || s.ends_with(char::is_whitespace);
            let prefix = if left.strip_suffix('@').is_some_and(boundary) {
                ""
            } else if boundary(left) {
                "@"
            } else {
                " @"
            };
            let suffix = if self.input[self.cursor..].starts_with(char::is_whitespace) {
                ""
            } else {
                " "
            };
            let quoted = crate::images::quoted_path(&path);
            self.insert(&format!("{prefix}{quoted}{suffix}"));
        }
    }

    pub(super) fn paste(&mut self, text: &str) {
        self.voice.manual_input();
        self.commit_space_preview();
        self.edits.last_cut = None;
        if self.prompt().is_some() {
            self.checkpoint(false);
            self.insert(&clean(
                &text.replace("\r\n", "\n").replace(['\n', '\r'], " "),
            ));
            self.match_at = 0;
            self.moving = false;
        } else if !self.paste_image(text) {
            self.checkpoint(false);
            let text = clean(&text.replace("\r\n", "\n").replace('\r', "\n"));
            let start = self.cursor;
            self.insert(&text);
            if paste::large(&text) {
                self.register_paste(start..start + text.len());
            }
        }
    }

    // A terminal without bracketed paste can split a Finder drop at any
    // byte. Keep the text editable until a space or Enter ends the name.
    // In particular, a read ending in ".png" may continue with ".bak".
    pub(super) fn capture_drop(&mut self, key: KeyEvent, first_in_batch: bool) -> bool {
        let pending = self.edits.drop_path.take();
        if self.normal
            || self.help
            || self.prompt().is_some()
            || self.session_picker.active
            || key.modifiers.intersects(M::CONTROL | M::ALT)
        {
            return false;
        }
        let left = &self.input[..self.cursor];
        let mut run = pending.filter(|p| {
            self.edits.typing && p.end == self.cursor && left.is_char_boundary(p.start)
        });
        if matches!(key.code, K::Char('/' | '\'' | '"'))
            && crate::images::starts_drop(left)
            && !self.command_draft()
        {
            run = Some(DropPath {
                start: self.cursor,
                end: self.cursor,
                burst: false,
            });
        }
        let Some(mut path) = run else { return false };
        if path.end - path.start > 2 * nix::libc::PATH_MAX as usize {
            return false;
        }
        let raw = &left[path.start..];
        if matches!(key.code, K::Char(' ') | K::Enter)
            && path.burst
            && raw.trim_start_matches(['"', '\'']).starts_with('/')
            && let Some(file) = crate::images::pasted_path(raw)
        {
            self.replace_text(path.start..self.cursor, "");
            self.cursor = path.start;
            self.insert_images(vec![file]);
            // The inserted reference includes its separator. Dispatch Enter.
            return key.code == K::Char(' ');
        }
        if let K::Char(c) = key.code {
            path.burst |= !first_in_batch && path.end > path.start;
            path.end += c.len_utf8();
            self.edits.drop_path = Some(path);
        }
        false
    }

    pub(super) fn picking_model(&self) -> bool {
        !self.menu_closed
            && self.input[..self.cursor].starts_with("/model ")
            && !matches!(self.prompt(), Some(Prompt::History | Prompt::Find))
            && self.session_picker.edit.is_none()
            && !self.pasted_message()
    }

    pub(super) fn choices(&mut self) -> Vec<String> {
        if self.menu_closed {
            return vec![];
        }
        let q = &self.input[..self.cursor];
        if self.session_picker.edit.is_some() {
            return vec![];
        }
        if self.prompt() == Some(Prompt::History) {
            let mut seen = std::collections::HashSet::new();
            let query = q.to_lowercase();
            return self
                .history
                .iter()
                .rev()
                .filter(|s| seen.insert(s.as_str()) && s.to_lowercase().contains(&query))
                .take(40)
                .cloned()
                .collect();
        }
        if self.prompt() == Some(Prompt::Find) || self.pasted_message() {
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
                // The bare argument slot has an inline hint, not a selected action.
                "/voice" if !prefix.is_empty() => super::voice::OPTIONS,
                "/login" | "/logout" => {
                    let services = crate::config::SERVICES
                        .as_object()
                        .into_iter()
                        .flat_map(|m| m.iter())
                        .filter(|(_, v)| command == "/login" || v["api_key_env"].is_string())
                        .map(|(id, _)| id.as_str());
                    return ["chatgpt", "copilot", "codex", "antigravity"]
                        .into_iter()
                        .chain(services)
                        .chain((command == "/login").then_some("gateway"))
                        .filter(|name| name.starts_with(prefix))
                        .map(|name| format!("{command} {name}"))
                        .collect();
                }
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
            return self.model_menu.choices(
                self.status.source.as_deref_mut(),
                &mut self.models,
                prefix,
                &mut self.selected,
            );
        }
        if let Some(prefix) = q.strip_prefix("/effort ") {
            let offered = &self.status.efforts.levels;
            return offered
                .iter()
                .map(|level| crate::catalog::effort_label(level, offered))
                .filter(|s| s.starts_with(prefix))
                .map(|m| format!("/effort {m}"))
                .collect();
        }
        if let Some(prefix) = q.strip_prefix('/')
            && !prefix.contains(char::is_whitespace)
        {
            if matches!(prefix, "exit" | "clear" | "branch") {
                return vec![];
            }
            let mut names: Vec<_> = COMMANDS
                .iter()
                .map(|(s, _)| *s)
                .chain(
                    self.commands
                        .keys()
                        .map(String::as_str)
                        .filter(|key| !matches!(*key, "init" | "review")),
                )
                .filter(|s| {
                    self.status.antigravity.is_none()
                        || matches!(
                            *s,
                            "model"
                                | "model-info"
                                | "coderscope"
                                | "status"
                                | "help"
                                | "quit"
                                | "copy"
                                | "voice"
                                | "new"
                                | "login"
                                | "logout"
                                | "usage"
                                | "compact"
                        )
                })
                .filter(|s| s.contains(prefix))
                .collect();
            names.sort_by_key(|name| (*name != prefix, !name.starts_with(prefix)));
            return names.into_iter().map(|s| format!("/{s}")).collect();
        }
        if let Some((_, part)) = file_query(q) {
            if self
                .files_loaded
                .is_none_or(|at| at.elapsed() > Duration::from_secs(15))
            {
                self.files = Some(super::picker::files(std::path::Path::new(".")));
                self.files_loaded = Some(Instant::now());
            }
            return super::picker::matches(self.files.as_deref().unwrap_or_default(), &part);
        }
        vec![]
    }
    pub(super) fn accept(&mut self, value: &str) {
        if self.prompt() == Some(Prompt::History) {
            self.close_prompt();
            if !self.input.trim().is_empty() && (self.input != value || !self.drops.is_empty()) {
                self.clear_draft();
            }
            self.drops = Default::default();
            self.draft = Default::default();
            let index = self.history.iter().rposition(|row| row == value);
            self.recall_input(value.into(), index);
            self.index = None;
        } else if let Some(path) = value.strip_prefix('@') {
            self.checkpoint(false);
            let at = file_query(&self.input[..self.cursor]).map_or(self.cursor, |(at, _)| at);
            let quoted;
            let value = if value.contains(char::is_whitespace) || value.contains(['"', '\'', '\\'])
            {
                quoted = format!("@{}", crate::images::quoted_path(path));
                if value.ends_with('/') {
                    &quoted[..quoted.len() - 1]
                } else {
                    &quoted
                }
            } else {
                value
            };
            self.replace_text(at..self.cursor, value);
            self.cursor = at + value.len();
            self.selected = 0;
            if !value.ends_with('/') && !self.input[self.cursor..].starts_with(char::is_whitespace)
            {
                self.insert(" ");
            }
        } else if self.cursor < self.input.len() && self.prompt().is_none() {
            self.checkpoint(false);
            let tail = &self.input[self.cursor..];
            let end = self.cursor + tail.find(char::is_whitespace).unwrap_or(tail.len());
            self.replace_text(0..end, value);
            self.cursor = value.len();
            self.selected = 0;
        } else {
            self.set_input(value.to_owned());
        }
    }
    pub(super) fn history(&mut self, previous: bool) {
        let n = self.history.len();
        let index = self.index.unwrap_or(n);
        if (previous && index == 0) || (!previous && index == n) {
            return;
        }
        self.voice_detach();
        let next = if previous {
            index.saturating_sub(1)
        } else {
            (index + 1).min(n)
        };
        // An identical path or placeholder in another row does not give
        // that row access to the bytes captured for this draft.
        if self.index.is_none() {
            self.draft.text = std::mem::take(&mut self.input);
            self.draft.marks = std::mem::take(&mut self.edits.marks);
            self.draft.drops = std::mem::take(&mut self.drops);
        } else if let Some((at, drops)) = &mut self.cleared_drops
            && *at == index
        {
            *drops = std::mem::take(&mut self.drops);
            crate::images::retain_referenced(drops, &self.history[index]);
        } else {
            self.drops = Default::default();
        }
        self.index = (next < n).then_some(next);
        if next == n {
            let draft = std::mem::take(&mut self.draft);
            self.drops = draft.drops;
            self.set_input(draft.text);
            self.edits.marks = draft.marks;
            return;
        }
        if let Some((at, drops)) = &mut self.cleared_drops
            && *at == next
        {
            self.drops = std::mem::take(drops);
        }
        self.recall_input(self.history[next].clone(), Some(next));
    }
    pub(super) fn run_external(&mut self, command: &mut Command) -> io::Result<()> {
        use wait_timeout::ChildExt;
        let exit_signal = self.exit_signal.clone();
        self.with_shell_terminal(|| {
            let mut child = command.spawn()?;
            loop {
                if let Some(status) = child.wait_timeout(Duration::from_millis(50))? {
                    return if status.success() {
                        Ok(())
                    } else {
                        Err(io::Error::other("Command did not complete successfully"))
                    };
                }
                // The editor owns stdin here, so the usual key reader cannot
                // observe a PTY disconnect. Check without consuming input.
                if exit_signal.load(Ordering::Relaxed) != 0 || super::hung_up(io::stdin()) {
                    let _ = child.kill();
                    child.wait()?;
                    return Err(io::ErrorKind::Interrupted.into());
                }
            }
        })
    }

    fn with_shell_terminal(&mut self, run: impl FnOnce() -> io::Result<()>) -> io::Result<()> {
        let auto = self.appearance.auto;
        self.appearance.configure(false);
        execute!(
            io::stdout(),
            ResetColor,
            Show,
            DisableMouseCapture,
            DisableBracketedPaste,
            LeaveAlternateScreen
        )?;
        terminal::disable_raw_mode()?;
        // An editor can exit with echo or canonical input disabled. Restore
        // the shell state before crossterm captures its next baseline.
        let result = (|| {
            use nix::sys::termios::{SetArg, tcgetattr, tcsetattr};
            let stdin = io::stdin();
            let original = tcgetattr(&stdin)?;
            let result = run();
            tcsetattr(&stdin, SetArg::TCSANOW, &original)?;
            result
        })();
        terminal::enable_raw_mode()?;
        execute!(
            io::stdout(),
            EnterAlternateScreen,
            EnableBracketedPaste,
            Hide
        )?;
        self.appearance.configure(auto);
        self.clear = true;
        result
    }
    pub(super) fn confirming_escape(&self) -> bool {
        self.last_escape
            .is_some_and(|start| start.elapsed() < Duration::from_secs(1))
    }
    pub(super) fn confirming_ctrl_c(&self) -> bool {
        self.input.is_empty()
            && self
                .ctrl_c
                .is_some_and(|start| start.elapsed() < Duration::from_millis(1500))
    }
    pub(super) fn confirming_quit(&self) -> bool {
        self.quit_warning
            .is_some_and(|start| start.elapsed() < Duration::from_secs(3))
    }
    pub(super) fn key(
        &mut self,
        k: KeyEvent,
        tx: &mpsc::Sender<super::Input>,
        cancel: &AtomicBool,
    ) -> bool {
        self.voice.manual_input();
        let keep_running = self.key_with_clipboard(k, tx, cancel, crate::images::clipboard);
        self.align_cursor();
        keep_running
    }

    pub(super) fn key_with_clipboard(
        &mut self,
        k: KeyEvent,
        tx: &mpsc::Sender<super::Input>,
        cancel: &AtomicBool,
        clipboard: fn(u64) -> anyhow::Result<Vec<u8>>,
    ) -> bool {
        self.flash = None;
        if k.code != K::Enter {
            self.model_menu.pending = None;
        }
        if k.code != K::Esc {
            self.last_escape = None;
        }
        let ctrl = k.modifiers.contains(M::CONTROL);
        let alt = k.modifiers.contains(M::ALT);
        if !ctrl || k.code != K::Char('c') {
            self.ctrl_c = None;
        }
        let ctrl_x = std::mem::take(&mut self.ctrl_x);
        let last_cut = self.edits.last_cut.take();
        let jump = alt || ctrl && matches!(k.code, K::Up | K::Down);
        let mut k = k;
        if ctrl {
            if k.code == K::Char('x') {
                self.ctrl_x = true;
                self.edits.typing = false;
                return true;
            }
            k.code = match k.code {
                K::Char('p') => K::Up,
                K::Char('n') => K::Down,
                K::Char('e') if ctrl_x => K::Char('g'),
                K::Char('u') if ctrl_x => K::Char('_'),
                code => code,
            };
        }
        let typing = matches!(k.code, K::Char(_)) && !ctrl && !alt && !self.normal;
        if !typing {
            self.edits.typing = false;
        }
        if !matches!(k.code, K::Up | K::Down)
            && !(self.normal && matches!(k.code, K::Char('j' | 'k')))
        {
            self.column = None;
        }
        if ctrl && k.code == K::Char('z') {
            use nix::sys::signal::{Signal, raise};
            if let Err(error) =
                self.with_shell_terminal(|| raise(Signal::SIGTSTP).map_err(Into::into))
            {
                self.notice(error.to_string(), true);
            }
            return true;
        }
        if self.session_key(k, tx) {
            return true;
        }
        let prev = self.before(self.cursor);
        let next = self.after(self.cursor);
        if self.help {
            match k.code {
                K::Esc | K::Char('?') => {
                    self.help = false;
                    return true;
                }
                K::Char('l') if ctrl => {
                    self.clear = true;
                    return true;
                }
                K::Up | K::PageUp => {
                    self.help_page = self.help_page.saturating_sub(1);
                    return true;
                }
                K::Down | K::PageDown => {
                    self.help_page += 1;
                    return true;
                }
                _ => self.help = false,
            }
        }
        if self.prompt().is_some() && (k.code == K::Esc || ctrl && k.code == K::Char('c')) {
            self.close_prompt();
            return true;
        }
        if self.prompt() == Some(Prompt::Find) {
            let older = matches!(k.code, K::Enter | K::Up)
                || ctrl && k.code == K::Char('f')
                || self.moving && k.code == K::Char('n');
            if older || k.code == K::Down || self.moving && k.code == K::Char('N') {
                self.moving = true;
                let count = self.matches.max(1);
                self.match_at = (self.match_at + if older { 1 } else { count - 1 }) % count;
                return true;
            }
            self.match_at = 0;
            self.moving = false;
        }
        if k.code == K::Char('_') && (ctrl || alt) {
            self.undo(alt);
            return true;
        }
        if self.vim
            && alt
            && !ctrl
            && self.prompt().is_none()
            && !self.normal
            && let K::Char(key) = k.code
            && !matches!(key, 'p' | 'P' | 'd' | '_')
        {
            // Fast Esc followed by a Vim command can arrive in one read as Alt+key.
            self.normal = true;
            self.cursor = prev.max(self.line_at(self.cursor).start);
            self.menu_closed = true;
            self.vi_key(key);
            return true;
        }
        if self.vim && !ctrl && !alt && self.prompt().is_none() {
            if !self.normal && k.code == K::Esc {
                self.normal = true;
                self.cursor = prev.max(self.line_at(self.cursor).start);
                self.menu_closed = true;
                return true;
            }
            if self.normal
                && let K::Char(key) = k.code
            {
                self.vi_key(key);
                return true;
            }
        }
        self.vi.pending = Default::default();
        if self.menu_closed && !matches!(k.code, K::Enter | K::Tab | K::Esc) {
            self.menu_closed = false;
        }
        if typing
            || matches!(k.code, K::Backspace | K::Delete)
            || ctrl && matches!(k.code, K::Char('u' | 'w' | 'k' | 'd' | 'y' | 'j'))
            || alt && k.code == K::Char('d')
            || k.code == K::Enter
                && (alt
                    || ctrl
                    || k.modifiers.contains(M::SHIFT)
                    || self.input[..self.cursor].ends_with('\\'))
        {
            self.checkpoint(typing);
        }
        match k.code {
            K::Char('?') if self.input.is_empty() && self.prompt().is_none() => {
                self.help = true;
                self.help_page = 0;
            }
            K::Char('d') if ctrl && self.input.is_empty() => {
                if self.prompt().is_some() {
                    self.close_prompt();
                    return true;
                }
                if self.busy.is_some() && !self.confirming_quit() {
                    self.quit_warning = Some(Instant::now());
                    return true;
                }
                cancel.store(true, Ordering::Relaxed);
                let _ = tx.send("/quit".to_owned().into());
            }
            K::Char('c') if ctrl => {
                if self.busy.is_some() {
                    cancel.store(true, Ordering::Relaxed);
                    return true;
                }
                if !self.input.is_empty() {
                    self.clear_draft();
                    self.flash = Some((Instant::now(), "  Cleared · ↑ brings it back".into()));
                } else if self.confirming_ctrl_c() {
                    let _ = tx.send("/quit".to_owned().into());
                } else {
                    self.ctrl_c = Some(Instant::now());
                }
            }
            K::Esc => {
                self.suggestion = None;
                if !self.choices().is_empty() {
                    self.menu_closed = true;
                } else if self.busy.is_some() {
                    cancel.store(true, Ordering::Relaxed);
                } else if self.confirming_escape() {
                    self.last_escape = None;
                    if self.input.is_empty() {
                        let _ = tx.send("/rewind".to_owned().into());
                    } else {
                        self.clear_draft();
                        self.flash = Some((Instant::now(), "  Cleared · ↑ brings it back".into()));
                    }
                } else {
                    self.scroll = 0;
                    self.last_escape = Some(Instant::now());
                }
            }
            K::Char('v') if ctrl => {
                if self.prompt().is_some() || self.command_draft() {
                    self.notice("Paste an image into a chat message.".into(), true);
                } else {
                    match clipboard(self.status.image_limit.unwrap_or(crate::images::LIMIT)) {
                        Ok(bytes) => self.paste_clipboard(bytes),
                        Err(e) => self.notice(e.to_string(), true),
                    }
                }
            }
            K::Char('g') if ctrl => {
                if let Err(e) = self.editor() {
                    self.notice(e.to_string(), true);
                }
            }
            K::Char('r') if ctrl => {
                if self.prompt() == Some(Prompt::History) {
                    self.close_prompt();
                } else {
                    self.open_prompt(Prompt::History);
                }
            }
            K::Char('f') if ctrl => self.open_prompt(Prompt::Find),
            K::Char('l') if ctrl => {
                self.clear = true;
                self.scroll = 0;
            }
            K::Char('o') if ctrl => {
                self.expanded = !self.expanded;
                self.cursor = self.edge(self.cursor, true);
            }
            K::Char('p' | 'P') if alt => {
                if self.busy.is_some() {
                    self.flash = Some((
                        Instant::now(),
                        "  Alt-P switches the model once this turn finishes · Esc stops it".into(),
                    ));
                } else {
                    self.open_prompt(Prompt::Model);
                }
            }
            K::Char('a') if ctrl => self.cursor = self.line_at(self.cursor).start,
            K::Char('e') if ctrl => self.cursor = self.line_at(self.cursor).end,
            K::Char('u') if ctrl => {
                let start = self.line_at(self.cursor).start;
                self.vi.linewise = false;
                self.killed = self.cut_text(start..self.cursor);
                self.cursor = start;
            }
            K::Char('b') if ctrl => self.cursor = prev,
            K::Char('t') if ctrl && !self.normal => self.transpose(prev, next),
            K::Char('b') | K::Left if alt || ctrl => {
                self.cursor = self.word_motion('b', None, 1);
            }
            K::Char('f') | K::Right if alt || ctrl => {
                self.cursor = self.forward_word();
            }
            K::Char('w') if ctrl => {
                let start = self.word_motion('B', None, 1);
                self.cut_word(start, k.code, last_cut);
            }
            K::Backspace if alt || ctrl => {
                let start = self.word_motion('b', None, 1);
                self.cut_word(start, k.code, last_cut);
            }
            K::Char('y') if ctrl => self.yank_text(),
            K::Char('d') if ctrl => {
                self.vi.linewise = false;
                self.killed = self.cut_text(self.cursor..next);
            }
            K::Char('k') if ctrl => {
                let end = self.line_at(self.cursor).end;
                self.vi.linewise = false;
                self.killed =
                    self.cut_text(self.cursor..if end == self.cursor { next } else { end });
            }
            K::Char('d') | K::Delete if alt || ctrl => {
                let end = self.forward_word();
                self.cut_word(end, k.code, last_cut);
            }
            K::Char('j') if ctrl => self.insert("\n"),
            K::Enter if alt || k.modifiers.intersects(M::SHIFT | M::CONTROL) => self.insert("\n"),
            K::Tab
                if self.input.is_empty()
                    && self.prompt().is_none()
                    && self.suggestion.is_some()
                    && self.busy.is_none() =>
            {
                let text = self.suggestion.take().unwrap_or_default();
                self.set_input(text);
                self.menu_closed = true;
            }
            K::Enter | K::Tab => {
                let mut model_choice = self
                    .model_menu
                    .pending
                    .take()
                    .filter(|choice| self.input == format!("/model {}", choice.model()));
                let picking = self.picking_model();
                let displayed = picking
                    .then(|| self.model_menu.choice(self.selected))
                    .flatten();
                let choices = self.choices();
                if let Some(shown) = displayed
                    && !self.model_menu.same_target(self.selected, &shown)
                {
                    // Never reinterpret a stale selection as a manual ID on the current provider.
                    self.flash =
                        Some((Instant::now(), "  Model list changed. Select again.".into()));
                    return true;
                }
                let mut selected = choices.get(self.selected);
                if picking && let Some(row) = self.model_menu.choice(self.selected) {
                    // Selecting in the picker is explicit. A raw /model NAME must
                    // never silently change provider because of a substring match.
                    if !row.current(self.status.antigravity.as_deref())
                        && self.prompt() != Some(Prompt::Model)
                        && !self.model_menu.navigated
                        && k.code != K::Tab
                        && self.input != "/model "
                    {
                        selected = None;
                    } else {
                        model_choice = Some(row);
                    }
                }
                if let Some(value) = selected {
                    let fill_only = k.code == K::Tab
                        || self.prompt() == Some(Prompt::History)
                        || value.starts_with('@')
                        // Inspect a substring match or a mid-line edit before
                        // running it. For example /it also matches /quit.
                        || self.prompt().is_none() && (self.cursor < self.input.len()
                            || (value.starts_with('/') && !value.contains(' ')
                                && !value.starts_with(&self.input)));
                    self.accept(value);
                    self.menu_closed = !value.ends_with('/');
                    if fill_only {
                        self.model_menu.pending = model_choice;
                        return true;
                    }
                    if matches!(value.as_str(), "/theme" | "/thinking") {
                        self.set_input(String::new());
                        self.open_prompt(Prompt::Setting);
                        self.set_input(format!("{value} "));
                        return true;
                    }
                    if value == "/model" && self.busy.is_none() {
                        self.set_input(String::new());
                        self.open_prompt(Prompt::Model);
                        return true;
                    }
                    if matches!(value.as_str(), "/rename" | "/model" | "/effort") {
                        self.insert(" ");
                        self.menu_closed = false;
                        return true;
                    }
                }
                if self.prompt() == Some(Prompt::Setting) && k.code == K::Enter {
                    let setting = self.input.clone();
                    self.close_prompt();
                    if !setting.starts_with("/theme ") && !setting.starts_with("/thinking ") {
                        return true;
                    }
                    self.set_input(setting);
                } else if self.prompt().is_some() {
                    if self.prompt() == Some(Prompt::Model)
                        && k.code == K::Enter
                        && self.input.starts_with("/model ")
                        && !self.input[7..].trim().is_empty()
                    {
                        let command = self.input.clone();
                        self.close_prompt();
                        return tx
                            .send(super::Input {
                                model_choice,
                                ..command.into()
                            })
                            .is_ok();
                    }
                    return true;
                }
                if k.code == K::Enter && self.input[..self.cursor].ends_with('\\') {
                    self.replace_text(self.cursor - 1..self.cursor, "\n");
                    return true;
                }
                if k.code == K::Enter && !self.input.trim().is_empty() {
                    let expanded = match self.prepare_submission() {
                        Ok(value) => value,
                        Err(error) => {
                            self.flash = Some((Instant::now(), clean(&format!("  {error}"))));
                            self.menu_closed = true;
                            return true;
                        }
                    };
                    let text = std::mem::take(&mut self.input);
                    self.draft = Default::default();
                    self.index = None;
                    self.selected = 0;
                    self.cursor = 0;
                    self.scroll = 0;
                    self.session_picker.active = false;
                    self.menu_closed = false;
                    let mut drops = std::mem::take(&mut self.drops);
                    crate::images::retain_referenced(&mut drops, &text);
                    let recall = drops.recall(&text);
                    if !recall.trim().is_empty() {
                        if recall == text {
                            self.remember_marks();
                        }
                        self.history.push(recall);
                    }
                    let marks = std::mem::take(&mut self.edits.marks);
                    self.edits = Default::default();
                    let local = expanded.is_none();
                    // Mutations go through the lock-owning driver, never the
                    // screen snapshot or the queue of provider-facing messages.
                    if local && let Some(verb) = crate::goal::StopVerb::parse(&text) {
                        let goal = self.status.live.as_ref().and_then(|s| s.goal.as_ref());
                        // A status drain can race the last frame. Neither
                        // retarget the stop nor downgrade it to an idle draft.
                        if !self.composer_visible
                            || goal.and_then(crate::goal::Goal::active_run)
                                != self.painted_run.as_ref()
                        {
                            self.notice(
                                "Goal changed. Check /goal before submitting again.".into(),
                                true,
                            );
                            return true;
                        }
                        if let Some(request) = goal.and_then(|g| g.stop_request(verb)) {
                            request.cancel_if_running(self.busy.map(|_| cancel));
                            return tx
                                .send(super::Input {
                                    text,
                                    origin: super::Origin::GoalStop(request),
                                    ..Default::default()
                                })
                                .is_ok();
                        }
                    }
                    if local && self.local(&text) {
                        return true;
                    }
                    if local && self.busy.is_some() && matches!(text.trim_end(), "/quit" | "/exit")
                    {
                        cancel.store(true, Ordering::Relaxed);
                        return tx.send("/quit".to_owned().into()).is_ok();
                    }
                    if self.busy.is_some() {
                        if local && text.starts_with('!') {
                            self.start_manual(text);
                            return true;
                        }
                        self.queued.lines().push_back(super::Input {
                            text,
                            drops,
                            marks,
                            expanded,
                            model_choice: None,
                            origin: super::Origin::Queued,
                            goal_complete: None,
                        });
                        return true;
                    } else if local && (text.starts_with('!') || crate::console::is_command(&text))
                    {
                        self.notice(format!(" › {text}"), false);
                    } else {
                        self.log.push(Entry::User(text.clone()));
                    }
                    // Keep pasted credentials out of the next chat draft while
                    // the main loop prepares the first account question.
                    self.waiting_for_question = local
                        && matches!(
                            text.split(char::is_whitespace).next(),
                            Some("/login" | "/logout")
                        );
                    return tx
                        .send(super::Input {
                            text,
                            drops,
                            marks,
                            expanded,
                            model_choice,
                            origin: super::Origin::Draft,
                            goal_complete: self.painted_complete.clone(),
                        })
                        .is_ok();
                }
            }
            K::Char(c) if !ctrl && !alt => self.insert(&c.to_string()),
            K::Left => self.cursor = prev,
            K::Right => self.cursor = next,
            K::Home if ctrl => self.cursor = 0,
            K::Home => self.cursor = self.line_at(self.cursor).start,
            K::End if self.scroll > 0 => self.scroll = 0,
            K::End if ctrl => self.cursor = self.input.len(),
            K::End => self.cursor = self.line_at(self.cursor).end,
            K::Up | K::Down if jump => self.jump = Some(k.code == K::Down),
            K::Backspace => {
                self.replace_text(prev..self.cursor, "");
                self.cursor = prev;
                self.selected = 0;
            }
            K::Delete => {
                self.replace_text(self.cursor..next, "");
                self.selected = 0;
            }
            K::Up
                if self.busy.is_some()
                    && self.input.is_empty()
                    && self.prompt().is_none()
                    && !alt =>
            {
                let withdrawn = self.queued.withdraw();
                if let Some(input) = withdrawn {
                    self.drops = input.drops;
                    self.set_input(input.text);
                    self.edits.marks = input.marks;
                } else {
                    self.history(true)
                }
            }
            K::Up | K::Down => {
                let n = self.choices().len();
                if n == 0 || alt {
                    self.vertical(k.code == K::Up);
                } else {
                    self.model_menu.navigated = self.picking_model();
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
