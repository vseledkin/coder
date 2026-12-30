//! Drive the full-screen CLI and reconstruct incremental updates on a virtual screen.

// Rust guideline compliant 2026-08-12

use super::*;
use nix::pty::{Winsize, openpty};
use nix::sys::termios::{LocalFlags, tcgetattr};
use std::{io::Read, os::unix::process::CommandExt, sync::mpsc, time::Instant};
use wait_timeout::ChildExt;

pub(super) struct Terminal {
    child: Child,
    keys: fs::File,
    output: mpsc::Receiver<Vec<u8>>,
    raw: Vec<u8>,
    screen: vt100::Parser,
    changed: bool,
    slave: Option<fs::File>,
    flags: LocalFlags,
}

impl Terminal {
    pub(super) fn open(f: &Fixture, args: &[&str]) -> Self {
        Self::sized(f, args, 22, 98)
    }

    pub(super) fn sized(f: &Fixture, args: &[&str], rows: u16, cols: u16) -> Self {
        Self::in_folder(f, args, rows, cols, f.home.path())
    }

    fn in_folder(f: &Fixture, args: &[&str], rows: u16, cols: u16, cwd: &std::path::Path) -> Self {
        Self::run(f.cmd(args).current_dir(cwd), rows, cols)
    }

    fn launch(
        command: &mut Command,
        rows: u16,
        cols: u16,
    ) -> (Child, fs::File, fs::File, LocalFlags) {
        use nix::fcntl::{FcntlArg, FdFlag, fcntl};
        let pty = openpty(
            Some(&Winsize {
                ws_row: rows,
                ws_col: cols,
                ws_xpixel: 0,
                ws_ypixel: 0,
            }),
            None,
        )
        .unwrap();
        let slave = fs::File::from(pty.slave);
        let keys = fs::File::from(pty.master);
        // The child must not keep its own master alive after a hangup.
        for fd in [&keys, &slave] {
            fcntl(fd, FcntlArg::F_SETFD(FdFlag::FD_CLOEXEC)).unwrap();
        }
        let flags = tcgetattr(&slave).unwrap().local_flags;
        let child = command
            .process_group(0)
            .env("TERM", "xterm-256color")
            .stdin(slave.try_clone().unwrap())
            .stdout(slave.try_clone().unwrap())
            .stderr(slave.try_clone().unwrap())
            .spawn()
            .unwrap();
        (child, keys, slave, flags)
    }

    pub(super) fn run(command: &mut Command, rows: u16, cols: u16) -> Self {
        let (child, keys, slave, flags) = Self::launch(command, rows, cols);
        let mut reader = keys.try_clone().unwrap();
        let (tx, output) = mpsc::channel();
        std::thread::spawn(move || {
            let mut buf = [0; 4096];
            while let Ok(n) = reader.read(&mut buf) {
                if n == 0 || tx.send(buf[..n].to_vec()).is_err() {
                    break;
                }
            }
        });
        Self {
            child,
            keys,
            output,
            raw: Vec::new(),
            screen: vt100::Parser::new(rows, cols, 0),
            changed: false,
            slave: Some(slave),
            flags,
        }
    }

    pub(super) fn send(&mut self, keys: &str) {
        self.changed = false;
        self.keys.write_all(keys.as_bytes()).unwrap();
    }

    pub(super) fn visible(&self) -> String {
        self.screen.screen().contents()
    }

    // Wait for a fresh, complete screen predicate. In particular the busy
    // picker probe must observe both old and new outcomes before retrying;
    // waiting only for the new notice would mask the actual peer request.
    pub(super) fn wait_reclaim_frame(&mut self, ready: impl Fn(&str) -> bool) -> String {
        let deadline = Instant::now() + Duration::from_secs(6);
        loop {
            let view = self.visible();
            if self.changed && ready(&view) {
                return view;
            }
            let left = deadline.saturating_duration_since(Instant::now());
            assert!(!left.is_zero(), "reclaim frame timeout");
            let chunk = self
                .output
                .recv_timeout(left)
                .expect("missing reclaim frame");
            self.screen.process(&chunk);
            self.raw.extend(chunk);
            self.changed = true;
        }
    }

    /// Report only state flags, never the screen, paths, or draft text.
    pub(super) fn missing_drop(&mut self, case: usize) -> ! {
        // A rejection can flash and disappear while the server waits.
        let mut rejected = false;
        let mut attachment_error = false;
        let mut locked = false;
        let mut retry = false;
        let screen = loop {
            let screen = self.visible();
            rejected |= screen.contains("Send images once the turn finishes");
            attachment_error |= screen.contains("Cannot attach")
                || screen.contains("Could not attach")
                || screen.contains("Expected a PNG");
            locked |= screen.contains("Session already in use");
            retry |= screen.contains("retrying in");
            let Ok(chunk) = self.output.try_recv() else {
                break screen;
            };
            self.screen.process(&chunk);
        };
        let exited = self.child.try_wait().unwrap().is_some();
        let busy = screen.contains("enter queues a message") || screen.contains("esc to interrupt");
        let idle = screen.contains("? for shortcuts");
        let empty = screen.contains("Ask anything");
        panic!(
            "missing request for Finder case {case}: exited={exited} busy={busy} idle={idle} empty={empty} \
             rejected={rejected} attachment_error={attachment_error} locked={locked} retry={retry}"
        );
    }

    /// Resolve a login choice from the displayed menu before sending credentials.
    pub(super) fn focus_login(&mut self, label: &str) {
        self.wait(label);
        let menu = self.visible();
        let steps = menu
            .lines()
            .skip_while(|line| !line.contains("❯ "))
            .position(|line| line.trim_end().ends_with(label))
            .expect("login choice below the initial selection");
        if steps > 0 {
            self.send(&"\x1b[B".repeat(steps));
        }
        self.wait(&format!("❯ {label}"));
    }

    #[track_caller]
    pub(super) fn wait(&mut self, needle: &str) {
        self.wait_for(needle, "");
    }

    #[track_caller]
    pub(super) fn wait_for(&mut self, needle: &str, absent: &str) {
        let start = Instant::now();
        loop {
            let visible = self.visible();
            if self.changed
                && visible.contains(needle)
                && (absent.is_empty() || !visible.contains(absent))
            {
                return;
            }
            let left = Duration::from_secs(6).saturating_sub(start.elapsed());
            let chunk = self.output.recv_timeout(left).unwrap_or_else(|_| {
                panic!("missing {needle} or still showing {absent} in {visible}")
            });
            self.screen.process(&chunk);
            self.raw.extend(chunk);
            self.changed = true;
        }
    }

    pub(super) fn finish(mut self) -> String {
        self.send("/quit\r");
        let (status, raw) = self.wait_exit();
        assert!(status.success(), "{status}");
        raw
    }

    pub(super) fn wait_exit(mut self) -> (std::process::ExitStatus, String) {
        let status = self
            .child
            .wait_timeout(Duration::from_secs(5))
            .unwrap()
            .expect("terminal did not exit");
        let slave = self.slave.take().unwrap();
        assert_eq!(self.flags, tcgetattr(&slave).unwrap().local_flags);
        drop(slave);
        for chunk in &self.output {
            self.raw.extend(chunk);
        }
        (status, String::from_utf8_lossy(&self.raw).into_owned())
    }
}

impl Drop for Terminal {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

#[test]
fn terminal_uses_stdout_geometry_after_resize() {
    use rustix::termios::{tcgetwinsize, tcsetwinsize};

    let f = Fixture::new();
    let mut t = Terminal::open(&f, &["--api-base", &f.base]);
    let mut observations = Vec::new();
    for (rows, cols) in [(22, 98), (26, 110)] {
        let mut window = tcgetwinsize(&t.keys).unwrap();
        if (window.ws_row, window.ws_col) != (rows, cols) {
            window.ws_row = rows;
            window.ws_col = cols;
            t.screen.screen_mut().set_size(rows, cols);
            tcsetwinsize(&t.keys, window).unwrap();
        }
        t.wait(&"─".repeat(usize::from(cols)));
        t.wait("shortcuts");
        let lines: Vec<_> = t.screen.screen().rows(0, cols).collect();
        let footer = lines.iter().position(|s| s.contains("shortcuts")).unwrap() + 1;
        let width = lines.iter().map(|s| s.matches('─').count()).max().unwrap();
        assert_eq!((footer, width), (usize::from(rows), usize::from(cols)));
        observations.push(vec![rows.into(), cols.into(), footer as u64, width as u64]);
    }
    t.finish();
    super::design::observe("ptyGeometry.json", &observations);
}

// A normal Terminal owns a second master descriptor on its output reader.
// Hangup tests read synchronously so dropping the master really closes it.
fn read_until(master: &mut fs::File, prompt: &str) {
    use nix::poll::{PollFd, PollFlags, poll};
    use std::os::fd::AsFd;
    let mut output = Vec::new();
    let until = Instant::now() + Duration::from_secs(5);
    while !String::from_utf8_lossy(&output).contains(prompt) {
        assert!(Instant::now() < until, "missing {prompt}");
        let ready = poll(
            &mut [PollFd::new(master.as_fd(), PollFlags::POLLIN)],
            100u16,
        )
        .unwrap();
        if ready > 0 {
            let mut buf = [0; 4096];
            let n = master.read(&mut buf).unwrap();
            assert_ne!(n, 0);
            output.extend_from_slice(&buf[..n]);
        }
    }
}

fn hang_up(master: fs::File, mut child: Child) {
    drop(master);
    let status = child.wait_timeout(Duration::from_secs(5)).unwrap();
    if status.is_none() {
        use nix::{
            sys::signal::{Signal, killpg},
            unistd::Pid,
        };
        let _ = killpg(Pid::from_raw(child.id() as i32), Signal::SIGKILL);
        child.wait().unwrap();
    }
    assert!(status.is_some_and(|s| s.success()), "{status:?}");
}

#[test]
fn terminal_hangup_reaps_the_editor_before_the_first_request() {
    use nix::{errno::Errno, sys::signal::kill, unistd::Pid};
    let f = Fixture::new();
    let (child, mut master, _, _) = Terminal::launch(
        f.cmd(&["--api-base", &f.base]).env(
            "VISUAL",
            "/bin/sh -c 'echo $$ > editor-pid; echo editor-ready; exec sleep 12'",
        ),
        22,
        98,
    );
    read_until(&mut master, "Ask anything");
    master.write_all(b"draft\x07").unwrap();
    read_until(&mut master, "editor-ready");
    let pid = fs::read_to_string(f.home.path().join("editor-pid")).unwrap();
    hang_up(master, child);
    assert_eq!(
        kill(Pid::from_raw(pid.trim().parse().unwrap()), None),
        Err(Errno::ESRCH)
    );
    assert!(f.server.try_recv().unwrap().is_none());
}

#[test]
fn terminal_hangup_cancels_the_first_request_and_leaves_a_resumable_session() {
    for plain in [false, true] {
        let f = Fixture::new();
        let mut command = f.cmd(&["--api-base", &f.base]);
        if plain {
            command.arg("--plain");
        }
        let (child, mut master, _, _) = Terminal::launch(&mut command, 22, 98);
        read_until(&mut master, if plain { "coder> " } else { "Ask anything" });
        master.write_all(b"hey\r").unwrap();
        let held = f.request("/responses");
        hang_up(master, child);
        drop(held);
        let saved = super::runtime::session(&f);
        let journal = fs::read_to_string(saved.join("log/journal.jsonl")).unwrap();
        assert!(journal.contains(r#""status":"interrupted""#), "{journal}");
        let meta: Value =
            serde_json::from_slice(&fs::read(saved.join(".state/meta.json")).unwrap()).unwrap();
        assert_eq!(meta["status"], "idle");
        let resumed = f.cmd(&["-c", "-p", "follow up"]).spawn().unwrap();
        let mut req = f.request("/responses");
        assert!(body(&mut req)["input"].to_string().contains("follow up"));
        reply(req, 200, text("resumed successfully"));
        assert!(success(resumed).contains("resumed successfully"));
        assert_eq!(super::runtime::session(&f), saved);
        assert!(f.server.try_recv().unwrap().is_none());
    }
}

#[test]
fn ordinary_eof_finishes_the_submitted_prompt_in_plain_mode() {
    for tty in [false, true] {
        let f = Fixture::new();
        let mut command = f.cmd(&["--plain", "--api-base", &f.base]);
        let mut terminal = if tty {
            let pty = openpty(None, None).unwrap();
            command.stdin(pty.slave);
            Some(fs::File::from(pty.master))
        } else {
            command.stdin(Stdio::piped());
            None
        };
        let mut child = command.spawn().unwrap();
        if let Some(keys) = terminal.as_mut() {
            keys.write_all(b"hey\n\x04").unwrap();
        } else {
            writeln!(child.stdin.take().unwrap(), "hey").unwrap();
        }
        reply(f.request("/responses"), 200, text("normal completion"));
        assert!(success(child).contains("normal completion"));
    }
}

#[test]
fn closed_pipes_exit_cleanly_but_a_full_output_stream_reports_failure() {
    use nix::{
        fcntl::{FcntlArg, OFlag, fcntl},
        unistd::pipe,
    };
    let f = Fixture::new();
    let (reader, writer) = pipe().unwrap();
    drop(reader);
    let closed = f
        .cmd(&["sessions", "list"])
        .stdout(writer)
        .output()
        .unwrap();
    assert!(
        closed.status.success() && closed.stderr.is_empty(),
        "{closed:?}"
    );

    // Keep the reader open but fill a nonblocking pipe. This is a real
    // write failure even on systems without a /dev/full device.
    let (_reader, writer) = pipe().unwrap();
    fcntl(&writer, FcntlArg::F_SETFL(OFlag::O_NONBLOCK)).unwrap();
    let mut writer = fs::File::from(writer);
    loop {
        if let Err(error) = writer.write_all(&[b'x'; 4096]) {
            assert_eq!(error.kind(), std::io::ErrorKind::WouldBlock);
            break;
        }
    }
    let full = f
        .cmd(&["sessions", "list"])
        .stdout(writer)
        .output()
        .unwrap();
    assert_eq!(full.status.code(), Some(1), "{full:?}");
    assert!(String::from_utf8_lossy(&full.stderr).contains("Could not write output"));
}

#[test]
fn interrupted_reply_appears_once_on_screen_and_in_the_next_request() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        r#"{"session_titles":"off"}"#,
    )
    .unwrap();
    let mut t = Terminal::open(&f, &["--api-base", &f.base]);
    t.wait("gpt-6.3-astra");
    t.send("say hello\r");
    let mut first = f.request("/responses");
    let original = body(&mut first);
    let mut stream = first.into_writer();
    let delta = json!({"type":"response.output_text.delta","delta":"Hello there.\n\n"});
    let chunk = format!("data: {delta}\n\n");
    write!(
        stream,
        "HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nTransfer-Encoding: chunked\r\n\r\n{:x}\r\n{chunk}\r\n",
        chunk.len()
    )
    .unwrap();
    stream.flush().unwrap();
    // End the stream without response.completed after the paragraph is visible.
    t.wait("Hello there.");
    stream.write_all(b"0\r\n\r\n").unwrap();
    stream.flush().unwrap();
    drop(stream);

    let mut retry = f.request("/responses");
    assert_eq!(body(&mut retry)["input"], original["input"]);
    reply(retry, 200, text("Hello there.\n\nSecond paragraph."));
    t.wait("Second paragraph.");
    assert_eq!(
        t.screen.screen().contents().matches("Hello there.").count(),
        1
    );
    t.send("continue\r");
    let mut next = f.request("/responses");
    let input = body(&mut next)["input"].to_string();
    assert_eq!(input.matches("Hello there.").count(), 1);
    assert!(input.contains("Second paragraph."));
    reply(next, 200, text("Finished."));
    t.wait("Finished.");
    t.finish();
}

#[test]
fn completion_attaches_the_chosen_file_from_a_quoted_folder() {
    let f = Fixture::new();
    let root = f.home.path().join("work");
    let folder = "Joe's \"photos\" @home";
    fs::create_dir_all(root.join(folder)).unwrap();
    fs::write(
        f.home.path().join("config.json"),
        r#"{"session_titles":"off"}"#,
    )
    .unwrap();
    let bytes = b"\x89PNG\r\n\x1a\nchosen";
    fs::write(root.join(folder).join("test image.png"), bytes).unwrap();
    fs::write(root.join("image.png"), b"\x89PNG\r\n\x1a\nother").unwrap();
    fs::write(root.join("Joe.png"), b"\x89PNG\r\n\x1a\nignored").unwrap();
    fs::write(root.join(".gitignore"), "Joe.png\n").unwrap();
    super::runtime::git(&root, &["init", "-q"]);
    let unrelated = f.home.path().join("other");
    fs::create_dir(&unrelated).unwrap();
    super::runtime::git(&unrelated, &["init", "-q"]);
    let mut t = Terminal::run(
        f.cmd(&["--api-base", &f.base])
            .current_dir(&root)
            .env("GIT_DIR", unrelated.join(".git")),
        26,
        112,
    );
    t.wait("Ask anything");
    t.send("review @Joe\t\tplease\r");
    let mut req = f.request("/responses");
    let request = body(&mut req);
    reply(req, 200, text("image received"));
    t.wait("image received");
    t.wait("shortcuts");
    t.finish();
    let parts = &request["input"][0]["content"];
    assert_eq!(
        parts[0]["text"],
        r#"review @"Joe's \"photos\" @home/test image.png" please"#
    );
    assert_eq!(parts.as_array().unwrap().len(), 2);
    let encoded = base64::engine::general_purpose::STANDARD.encode(bytes);
    assert_eq!(
        parts[1]["image_url"],
        format!("data:image/png;base64,{encoded}")
    );
}

#[test]
fn terminal_output_rejects_control_sequences_from_replies_and_tools() {
    let f = Fixture::new();
    let answer = "OK\x1b]52;c;VEVTVA==\x1b\\END\x1b[2J.";
    let t = Terminal::open(&f, &["-p", "show", "--api-base", &f.base]);
    reply(f.request("/responses"), 200, text(answer));
    let (status, raw) = t.wait_exit();
    assert!(status.success());
    assert!(raw.contains("OKEND."));
    assert!(!raw.contains("\x1b]52;") && !raw.contains("\x1b[2J"));

    let pipe = f.task(&[]);
    reply(f.request("/responses"), 200, text(answer));
    assert_eq!(success(pipe), format!("{answer}\n"));

    let t = Terminal::open(&f, &["-p", "show", "--json", "--api-base", &f.base]);
    let message = format!("{answer}\x7f\u{9b}2J");
    reply(f.request("/responses"), 200, text(&message));
    let (status, raw) = t.wait_exit();
    assert!(status.success());
    assert!(!raw.contains(['\x1b', '\x7f', '\u{9b}']));
    let events: Vec<Value> = raw
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    assert_eq!(events.last().unwrap()["summary"], message);

    fs::write(
        f.home.path().join("config.json"),
        json!({
            "api_base": f.base,
            "session_titles":"off",
            "projects":{(f.home.path().canonicalize().unwrap().to_str().unwrap()):"trusted"}
        })
        .to_string(),
    )
    .unwrap();
    let mut t = Terminal::open(&f, &["--allow-bash"]);
    t.wait("Ask anything");
    t.send("show\r");
    reply(
        f.request("/responses"),
        200,
        bash(r"printf 'tool-start\033]52;c;VEVTVA==\007tool-end\n'"),
    );
    reply(f.request("/responses"), 200, text(answer));
    t.wait("OKEND.");
    let raw = t.finish();
    assert!(!raw.contains("\x1b]52;"));
}

#[test]
fn help_and_slash_menu_expose_every_builtin_and_search_steps_through_hits() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        r#"{"session_titles":"off"}"#,
    )
    .unwrap();
    let mut t = Terminal::sized(&f, &["--api-base", &f.base], 44, 100);
    t.wait("Ask anything");
    t.send("/workt");
    t.wait("list linked worktrees");
    t.send("\x03/help\r");
    t.wait("Keyboard shortcuts");
    t.wait("show shortcuts");
    assert!(
        t.visible()
            .lines()
            .any(|line| line.contains("ctrl+t") && line.contains("swap characters"))
    );
    for cmd in ["/sessions", "/compact", "/rewind", "/git", "/worktree"] {
        t.send(&format!("\x06{cmd}"));
        t.wait("1 of 1");
        t.send("\x03");
        t.wait_for("Ask anything", "1 of 1");
    }
    t.send("repeat a word\r");
    reply(f.request("/responses"), 200, text("duplex DUPLEX duplex"));
    t.wait("duplex DUPLEX duplex");
    t.send("my draft\x06duplex");
    t.wait("3 of 3");
    for (key, expected) in [("\r", "2 of 3"), ("n", "1 of 3"), ("N", "2 of 3")] {
        t.send(key);
        t.wait(expected);
    }
    t.send("\x03");
    t.wait("my draft");
    t.send("\x15");
    t.wait("Ask anything");
    t.finish();
}

fn response_stream(f: &Fixture) -> Box<dyn Write + Send> {
    let mut req = f.request("/responses");
    body(&mut req);
    let mut stream = req.into_writer();
    write!(
        stream,
        "HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nTransfer-Encoding: chunked\r\n\r\n"
    )
    .unwrap();
    stream
}

fn send_event(stream: &mut dyn Write, event: Value) {
    let chunk = format!("data: {event}\n\n");
    write!(stream, "{:x}\r\n{chunk}\r\n", chunk.len()).unwrap();
    stream.flush().unwrap();
}

#[test]
fn mouse_scroll_holds_the_same_line_while_the_agent_writes() {
    let f = Fixture::new();
    let mut t = Terminal::open(&f, &["--api-base", &f.base]);
    t.wait("Ask anything");
    t.send("list lines\r");
    let mut stream = response_stream(&f);
    let first = (1..=40)
        .map(|i| format!("row-{i:02}"))
        .collect::<Vec<_>>()
        .join("  \n");
    let delta = |s: &str| json!({"type":"response.output_text.delta", "delta":s});
    send_event(&mut stream, delta(&first));
    t.wait("row-40");
    t.send("\x1b[<64;2;2M");
    t.wait_for("row-37", "row-38");
    let top = t.visible().lines().next().unwrap().to_owned();
    assert!(top.contains("row-"));

    let more = "  \nrow-41  \nrow-42  \nrow-43  \nrow-44";
    send_event(&mut stream, delta(more));
    send_event(
        &mut stream,
        json!({"type":"response.completed", "response":text(&(first + more))}),
    );
    stream.write_all(b"0\r\n\r\n").unwrap();
    stream.flush().unwrap();
    drop(stream);
    t.wait_for("shortcuts", "esc to interrupt");
    assert_eq!(t.visible().lines().next(), Some(top.as_str()));
    t.send("\x1b[F");
    t.wait("row-44");
    t.finish();
}

#[test]
fn thinking_redraws_clear_and_restore_the_cursor_inside_one_frame() {
    let f = Fixture::new();
    let mut t = Terminal::open(&f, &["--api-base", &f.base]);
    t.wait("Ask anything");
    t.send("start\r");
    let mut stream = response_stream(&f);
    let mut send = |event| send_event(&mut stream, event);
    let thought = |delta| json!({"type":"response.reasoning_summary_text.delta", "delta":delta});
    t.wait("Thinking…");
    send(thought("**Reading files**"));
    t.wait("Reading files…");
    send(thought("\n\nBody text"));
    send(json!({"type":"response.reasoning_summary_part.done"}));
    send(json!({"type":"response.reasoning_summary_part.added"}));
    send(thought("**Checking"));
    // A draft edit forces a frame before the second heading is complete.
    t.send("draft");
    t.wait("› draft");
    assert!(t.visible().contains("Reading files…"));
    send(thought(" tests**"));
    t.wait("Checking tests…");
    t.send("\x0c\x15");
    t.wait("Write to the model");
    t.send("\x1b");
    t.wait("Interrupted");
    drop(stream);
    let raw = t.finish();
    assert!(!raw.contains("Body text"));
    let mut clears = 0;
    for part in raw.split("\x1b[?2026l") {
        let (outside, frame) = part.split_once("\x1b[?2026h").unwrap_or((part, ""));
        assert!(!outside.contains("\x1b[2J"), "clear outside a frame");
        if frame.contains("\x1b[2J") {
            clears += 1;
            assert!(frame.contains("Coder") && frame.ends_with('H'));
        }
    }
    assert_eq!(clears, 2, "startup and Ctrl+L");
}

#[test]
fn mouse_copy_includes_wide_glyphs_and_only_the_clicked_path() {
    use base64::engine::general_purpose::STANDARD;
    use unicode_width::UnicodeWidthStr;

    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        r#"{"session_titles":"off","mouse":true}"#,
    )
    .unwrap();
    // A remote terminal writes OSC 52 to the test PTY instead of the host clipboard.
    let mut t = Terminal::run(
        f.cmd(&["--api-base", &f.base])
            .env("SSH_CONNECTION", "fixture"),
        24,
        98,
    );
    t.wait("Ask anything");
    t.send("list files\r");
    let path = "中文/cafe\u{301}.rs";
    reply(
        f.request("/responses"),
        200,
        text(&format!("See ({path}), please.")),
    );
    t.wait("please.");
    let visible = t.visible();
    let (y, prefix) = visible
        .lines()
        .enumerate()
        .find_map(|(y, line)| Some((y + 1, line.split_once("中文")?.0)))
        .unwrap();
    let x = prefix.width() + 1;
    let down = |x| format!("\x1b[<0;{x};{y}M");
    let up = |x| format!("\x1b[<0;{x};{y}m");
    // Double click the trailing cell of 中. Then drag backwards over both
    // glyphs, and finally move on release without a separate motion event.
    t.send(&format!("{}{}", down(x + 1), up(x + 1)).repeat(2));
    t.send(&format!(
        "{}\x1b[<32;{};{y}M{}",
        down(x + 3),
        x + 1,
        up(x + 1)
    ));
    t.send(&format!("{}{}", down(x), up(x + 2)));
    let raw = t.finish();
    for part in raw.split("\x1b[?2026l") {
        let outside = part.split("\x1b[?2026h").next().unwrap();
        assert!(!outside.contains("\x1b[7m"), "unsynchronized selection");
    }
    let copies = raw
        .split("\x1b]52;c;")
        .skip(1)
        .map(|s| {
            String::from_utf8(STANDARD.decode(s.split_once('\x07').unwrap().0).unwrap()).unwrap()
        })
        .collect::<Vec<_>>();
    assert_eq!(copies, [path, "中文", "中文"]);
}

#[test]
fn composer_keeps_the_cursor_on_a_grapheme_boundary_after_paste() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        r#"{"session_titles":"off"}"#,
    )
    .unwrap();
    let mut t = Terminal::open(&f, &["--api-base", &f.base]);
    t.wait("Ask anything");
    // Paste a prefix that joins the first glyph into a single emoji. One
    // Backspace should remove the whole emoji, keeping the suffix intact.
    t.send("\x1b[200~💻 suffix\x1b[201~\x01\x1b[200~👩‍\x1b[201~\x7fkeep");
    // Removing a newline can join the two halves in the same way.
    t.send("\x1b[200~👩‍\n💻\x1b[201~\x01\x7f\x7f\r");
    let mut request = f.request("/responses");
    assert_eq!(
        body(&mut request)["input"][0]["content"][0]["text"],
        "keep suffix"
    );
    reply(request, 200, text("Received."));
    t.wait("Received.");
    t.finish();
}

#[test]
fn default_theme_is_dark_unless_overridden() {
    let mut rows = Vec::new();
    for theme in [None, Some("dark"), Some("light"), Some("auto")] {
        let f = Fixture::new();
        if let Some(name) = theme {
            fs::write(
                f.home.path().join("config.json"),
                json!({"theme": name}).to_string(),
            )
            .unwrap();
        }
        let mut term = Terminal::run(
            f.cmd(&["--api-base", &f.base]).env("COLORFGBG", "0;15"),
            24,
            96,
        );
        term.wait("Ask anything");
        let raw = term.finish();
        let dark = raw.contains("38;2;156;156;161");
        let light = raw.contains("38;2;102;102;107");
        let query = raw.contains("\x1b]11;?");
        assert_eq!(dark, matches!(theme, None | Some("dark")), "{theme:?}");
        assert_eq!(light, !dark);
        assert_eq!(query, theme == Some("auto"));
        assert_eq!(raw.contains("\x1b[?2031$p"), query);
        rows.push(vec![dark.into(), light.into(), query.into()]);
    }
    super::design::observe("terminalThemes.json", &rows);
}

#[test]
fn auto_theme_keeps_the_active_palette_until_a_report() {
    let f = Fixture::new();
    fs::write(f.home.path().join("config.json"), r#"{"theme":"light"}"#).unwrap();
    let mut t = Terminal::open(&f, &["--api-base", &f.base]);
    t.wait("Ask anything");
    t.send("/theme auto\r");
    t.wait("theme · auto");
    t.send("\x0cdraft");
    t.wait("draft");
    let initial = String::from_utf8_lossy(&t.raw);
    assert!(initial.contains("\x1b]11;?\x1b\\"));
    assert!(initial.contains("38;2;102;102;107"));
    assert!(!initial.contains("38;2;156;156;161"));
    let start = t.raw.len();
    t.send("\x1b[?997;1n remains");
    t.wait("draft remains");
    assert!(String::from_utf8_lossy(&t.raw[start..]).contains("38;2;156;156;161"));
    t.send("\x15");
    t.wait("Ask anything");
    t.finish();
    assert!(f.server.try_recv().unwrap().is_none());
}

#[test]
fn auto_theme_uses_the_actual_gray_background_and_preserves_a_busy_draft() {
    for (background, dark) in [(232, true), (243, true), (244, false), (255, false)] {
        let f = Fixture::new();
        fs::write(
            f.home.path().join("config.json"),
            r#"{"session_titles":"off","theme":"auto"}"#,
        )
        .unwrap();
        let mut terminal = Terminal::run(
            f.cmd(&["--api-base", &f.base])
                .env("COLORFGBG", format!("15;{background}")),
            24,
            96,
        );
        terminal.wait("Ask anything");
        let startup = String::from_utf8_lossy(&terminal.raw);
        let (dark_dim, light_dim) = ("38;2;156;156;161", "38;2;102;102;107");
        assert!(
            startup.contains(if dark { dark_dim } else { light_dim }),
            "background {background}"
        );
        terminal.send("wait for me\r");
        let request = f.request("/responses");
        terminal.send("next draft");
        terminal.wait("next draft");
        let at = terminal.raw.len();
        terminal.send(if dark {
            "\x1b[?997;2n remains"
        } else {
            "\x1b[?997;1n remains"
        });
        terminal.wait("next draft remains");
        assert!(
            String::from_utf8_lossy(&terminal.raw[at..]).contains(if dark {
                light_dim
            } else {
                dark_dim
            })
        );
        reply(request, 200, text("finished reply"));
        terminal.wait("finished reply");
        terminal.wait("shortcuts");
        assert!(terminal.visible().contains("next draft remains"));
        terminal.send("\x15");
        terminal.wait("Ask anything");
        terminal.finish();
        assert!(f.server.try_recv().unwrap().is_none());
    }
}

#[test]
fn failed_editor_restores_the_original_shell_modes() {
    let f = Fixture::new();
    fs::write(f.home.path().join("config.json"), r#"{"theme":"auto"}"#).unwrap();
    let mut t = Terminal::run(
        f.cmd(&["--api-base", &f.base])
            .env("VISUAL", "/bin/sh -c 'stty -icanon -echo; exit 1'"),
        25,
        104,
    );
    t.wait("Ask anything");
    t.send("\x1b[?2031;2$yunsubmitted draft\x07");
    t.wait("Command did not complete successfully");
    assert!(t.visible().contains("unsubmitted draft"));
    t.send("\x15");
    t.wait("Ask anything");
    let raw = t.finish();
    for mode in ["1049", "2004", "2031"] {
        for state in ["h", "l"] {
            assert_eq!(raw.matches(&format!("\x1b[?{mode}{state}")).count(), 2);
        }
    }
}

#[test]
fn termination_restores_the_terminal_before_exit() {
    use nix::{
        errno::Errno,
        sys::signal::{Signal, kill},
        unistd::Pid,
    };
    use std::os::unix::process::ExitStatusExt;
    let f = Fixture::new();
    let (status, raw) = Terminal::open(&f, &["--resume", "missing"]).wait_exit();
    assert!(!status.success());
    assert!(raw.contains("\x1b[?1049h") && raw.contains("\x1b[?1049l"));
    assert!(raw.contains("\x1b[?2004l"));

    for (phase, signal) in [
        ("idle", Signal::SIGHUP),
        ("provider", Signal::SIGTERM),
        ("bash", Signal::SIGTERM),
        ("editor", Signal::SIGTERM),
    ] {
        let f = Fixture::new();
        fs::write(
            f.home.path().join("config.json"),
            json!({"theme":"auto","api_base":f.base,"session_titles":"off","projects":{(f.home.path().canonicalize().unwrap().to_str().unwrap()):"trusted"}}).to_string(),
        ).unwrap();
        let mut t = Terminal::run(
            f.cmd(&["--allow-bash"]).env(
                "VISUAL",
                "/bin/sh -c 'stty -icanon -echo; echo $$ > tool-pid; echo running-editor; exec sleep 12'",
            ),
            22,
            98,
        );
        t.wait("Ask anything");
        t.send("\x1b[?2031;2$ytest");
        t.wait("› test");
        let mut request = None;
        if phase == "editor" {
            t.send("\x07");
            t.wait("running-editor");
        } else if phase != "idle" {
            t.send("\r");
            request = Some(f.request("/responses"));
        }
        if phase == "bash" {
            reply(
                request.take().unwrap(),
                200,
                bash("echo $$ > tool-pid; echo running-$(printf tool); exec sleep 12"),
            );
            t.wait("running-tool");
        }
        kill(Pid::from_raw(t.child.id() as i32), signal).unwrap();
        let (status, raw) = t.wait_exit();
        drop(request);
        assert_eq!(status.signal(), Some(signal as i32), "{phase}");
        for mode in ["1049", "2004", "2031"] {
            assert!(raw.contains(&format!("\x1b[?{mode}h")), "{phase} {mode}");
            assert!(raw.contains(&format!("\x1b[?{mode}l")), "{phase} {mode}");
        }
        if matches!(phase, "bash" | "editor") {
            let pid = fs::read_to_string(f.home.path().join("tool-pid")).unwrap();
            assert_eq!(
                kill(Pid::from_raw(pid.trim().parse().unwrap()), None),
                Err(Errno::ESRCH)
            );
        }
    }
}

#[test]
fn suspend_restores_terminal_modes_and_resume_repaints_the_draft() {
    use nix::{
        sys::{
            signal::{Signal, kill},
            wait::{WaitPidFlag, WaitStatus, waitpid},
        },
        unistd::Pid,
    };
    let f = Fixture::new();
    let mut t = Terminal::open(&f, &["--api-base", &f.base]);
    t.wait("Ask anything");
    t.send("draft before suspend");
    t.wait("draft before suspend");
    let pid = Pid::from_raw(t.child.id() as i32);
    t.send("\x1a");
    let started = Instant::now();
    loop {
        let status = waitpid(pid, Some(WaitPidFlag::WUNTRACED | WaitPidFlag::WNOHANG)).unwrap();
        if status == WaitStatus::Stopped(pid, Signal::SIGTSTP) {
            break;
        }
        assert_eq!(status, WaitStatus::StillAlive);
        assert!(
            started.elapsed() < Duration::from_secs(4),
            "suspend timed out"
        );
        std::thread::sleep(Duration::from_millis(10));
    }
    let slave = t.slave.as_ref().unwrap();
    let flags = tcgetattr(slave).unwrap().local_flags;
    // macOS marks pending input for reprocessing when canonical mode returns.
    #[cfg(target_os = "macos")]
    let flags = flags - LocalFlags::PENDIN;
    assert_eq!(flags, t.flags);
    kill(pid, Signal::SIGCONT).unwrap();
    t.wait("draft before suspend");
    t.send("\x03");
    t.wait("Cleared");
    t.finish();
}

#[test]
fn busy_commands_and_failed_turn_never_leak_into_the_next_model_request() {
    let f = Fixture::new();
    let config = f.home.path().join("config.json");
    fs::write(
        &config,
        r#"{"session_titles":"off","request_max_retries":0,"stream_max_retries":0}"#,
    )
    .unwrap();
    let mut t = Terminal::open(&f, &["--api-base", &f.base]);
    t.wait("Ask anything");
    t.send("initial\r");
    let held = f.request("/responses");
    t.wait("esc to interrupt");
    t.send("/usage\r");
    t.wait("This session");
    t.send("/theme light\r");
    t.wait("theme · light");
    assert_eq!(
        serde_json::from_slice::<Value>(&fs::read(config).unwrap()).unwrap()["theme"],
        "light"
    );
    t.send("/new\r");
    t.wait("Run this command once");
    t.send("\x7f\x7f\x7f\x7ffirst followup\rsecond followup\r");
    t.wait("second followup");
    t.send("/theme\r");
    t.wait("/theme dark");
    reply(held, 400, json!({"error":{"message":"fixture failure"}}));
    t.wait_for("back in the input", "/theme dark");
    let screen = t.screen.screen().contents();
    assert!(
        screen.contains("first followup") && screen.contains("second followup"),
        "{screen}"
    );
    assert!(
        !screen.contains("take back") && !screen.contains("/theme dark"),
        "{screen}"
    );
    t.send("\x03");
    t.wait("Cleared");
    t.send("recover\r");
    let mut req = f.request("/responses");
    let input = body(&mut req)["input"].to_string();
    assert!(input.contains("recover"), "{input}");
    for private in ["followup", "/new", "/usage", "/theme"] {
        assert!(!input.contains(private), "{input}");
    }
    reply(req, 200, text("recovered"));
    t.wait("recovered");
    t.finish();
}

#[test]
fn busy_user_command_keeps_the_submitted_prompt_and_can_be_withdrawn() {
    let f = Fixture::new();
    let root = f.home.path().join("commands");
    fs::create_dir(&root).unwrap();
    let file = root.join("examine.md");
    fs::write(&file, "Look into $ARGUMENTS").unwrap();
    fs::write(
        f.home.path().join("config.json"),
        r#"{"session_titles":"off"}"#,
    )
    .unwrap();
    let mut t = Terminal::open(&f, &["--api-base", &f.base]);
    t.wait("Ask anything");
    t.send("begin\r");
    let held = f.request("/responses");
    t.wait("esc to interrupt");
    t.send("/examine this\r");
    t.wait("take back");
    t.send("\x1b[A");
    t.wait_for("/examine this", "take back");
    t.send(" log\r");
    t.wait("take back");
    fs::write(&file, "This is a different command").unwrap();
    reply(held, 200, text("ready"));
    let mut request = f.request("/responses");
    let input = body(&mut request)["input"].clone();
    assert_eq!(
        input.as_array().unwrap().last().unwrap()["content"][0]["text"],
        "Look into this log"
    );
    reply(request, 200, text("examined"));
    t.wait("examined");
    t.wait("shortcuts");
    // Identical spellings can have different expansions. Keep both original
    // commands on failure, including the one whose definition was replaced.
    t.send("again\r");
    let held = f.request("/responses");
    t.wait("esc to interrupt");
    t.send("/examine this\r");
    t.wait("take back");
    fs::write(file, "A third template").unwrap();
    t.send("/examine this\r");
    t.wait("at the next step");
    reply(held, 400, json!({"error":{"message":"test failure"}}));
    t.wait_for("back in the input", "enter queues a message");
    let visible = t.screen.screen().contents();
    let (_, draft) = visible.split_once("back in the input").unwrap();
    assert_eq!(draft.matches("/examine this").count(), 2, "{visible}");
    assert!(!draft.contains("different command") && !draft.contains("third template"));
    t.send("\x03");
    t.wait("Cleared");
    t.finish();
}

#[test]
fn running_shell_output_scrolls_and_the_group_survives_replay() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        json!({
            "api_base":f.base, "session_titles":"off","mid_turn_steering":false,
            "projects":{(f.home.path().canonicalize().unwrap().to_str().unwrap()):"trusted"}
        })
        .to_string(),
    )
    .unwrap();
    let mut t = Terminal::sized(&f, &["--allow-bash"], 26, 112);
    t.wait("Ask anything");
    t.send("check the project\r");
    let script = "cat > notes.txt <<'EOF'\nfirst heredoc line\nsecond heredoc line\nEOF\nfor n in {1..38}; do echo sample-$n-end; done\nwhile [ ! -f release ]; do sleep 0.05; done";
    let mut calls = bash(script);
    calls["output"][0]["arguments"] =
        json!({"description":"Checking sample files","command":script, "timeout_s":25})
            .to_string()
            .into();
    calls["output"].as_array_mut().unwrap().push(
        json!({"type":"function_call","name":"bash","call_id":"second",
        "arguments":json!({"command":"head notes.txt; echo diagnostic; exit 3"}).to_string()}),
    );
    reply(f.request("/responses"), 200, calls);
    t.wait("sample-38-end");
    let visible = t.screen.screen().contents();
    assert!(
        visible.contains("sample-35-end")
            && !visible.contains("sample-34-end")
            && visible.contains("Checking sample files"),
        "{visible}"
    );
    t.send("\x0f");
    t.wait("sample-27-end");
    t.send("\x1b[5~");
    t.wait("sample-13-end");
    t.send("\x1b[5~");
    t.wait("second heredoc line");
    t.send("\x1b[F\x0f");
    t.wait("Running 1 shell command");
    fs::write(f.home.path().join("release"), "").unwrap();
    let next = f.request("/responses");
    t.wait("diagnostic");
    reply(next, 200, text("verified"));
    t.wait("shortcuts");
    t.wait("Read 1 file, ran 1 shell command · 1 failed");
    t.finish();

    let mut resumed = Terminal::sized(&f, &["--allow-bash", "-c"], 26, 112);
    resumed.wait("Read 1 file, ran 1 shell command · 1 failed");
    resumed.wait("diagnostic");
    resumed.send("\x0f");
    resumed.wait("sample-38-end");
    resumed.send("\x1b[5~\x1b[5~");
    resumed.wait("first heredoc line");
    resumed.finish();
}

#[test]
fn rewind_picker_only_offers_turn_boundaries_and_restores_the_selected_draft() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        r#"{"session_titles":"off","mid_turn_steering":false}"#,
    )
    .unwrap();
    let mut t = Terminal::open(&f, &["--api-base", &f.base]);
    t.wait("Ask anything");
    t.send("first turn\r");
    let started = f.request("/responses");
    t.wait("esc to interrupt");
    t.send("queued text\r");
    t.wait("take back");
    // A pending message after a cutoff stays within the first turn.
    let mut partial = text("first reply");
    partial["status"] = json!("incomplete");
    partial["incomplete_details"] = json!({"reason":"max_output_tokens"});
    reply(started, 200, partial);
    let next = f.request("/responses");
    t.wait_for("first reply", "take back");
    // A pending message after a final answer gets a separate rewind point.
    t.send("second turn\r");
    t.wait("take back");
    reply(next, 200, text("followup reply"));
    reply(f.request("/responses"), 200, text("second reply"));
    t.wait("second reply");
    t.wait("shortcuts");
    t.send("\x1b\x1b");
    t.wait("❯ 2  second turn");
    assert!(!t.screen.screen().contents().contains("queued text"));
    t.send("\r");
    t.wait("Restore conversation");
    t.send("\r");
    t.wait("second reply");
    t.send("/rewind\r");
    t.wait("❯ 2  second turn");
    t.send("\r");
    t.wait("Restore conversation");
    t.send("\x1b[B\r");
    t.wait("Rewound to before");
    t.wait("› second turn");
    t.send(" revised\r");
    let mut req = f.request("/responses");
    let input = body(&mut req)["input"].to_string();
    assert!(
        input.contains("queued text") && input.contains("followup reply"),
        "{input}"
    );
    assert_eq!(input.matches("second turn").count(), 1, "{input}");
    assert!(
        input.contains("second turn revised") && !input.contains("second reply"),
        "{input}"
    );
    reply(req, 200, text("revised reply"));
    t.wait("revised reply");
    t.wait("shortcuts");
    t.finish();
}

#[test]
fn rewind_files_only_or_together_and_keep_conversation_available_on_conflict() {
    for action in ["both", "files", "conflict", "overwrite", "late", "undo"] {
        let f = Fixture::new();
        let root = f.home.path().join("work");
        fs::create_dir(&root).unwrap();
        let path = root.join("story.txt");
        fs::write(&path, "original\n").unwrap();
        fs::write(
            f.home.path().join("config.json"),
            json!({
                "api_base": f.base,"session_titles":"off","mid_turn_steering":false,
                "projects":{(root.canonicalize().unwrap().to_str().unwrap()):"trusted"}
            })
            .to_string(),
        )
        .unwrap();
        let mut t = Terminal::in_folder(&f, &["--allow-bash"], 25, 110, &root);
        t.wait("Ask anything");
        t.send("edit story\r");
        reply(
            f.request("/responses"),
            200,
            bash("echo revised > story.txt; echo unrelated > added.txt"),
        );
        reply(f.request("/responses"), 200, text("changed story"));
        t.wait("changed story");
        t.wait("shortcuts");
        assert_eq!(fs::read_to_string(&path).unwrap(), "revised\n");
        let conflict = !matches!(action, "both" | "files");
        if conflict {
            fs::write(&path, "my later edit\n").unwrap();
        }
        if action == "undo" {
            t.send("/undo\r");
            t.wait("Undo these changes?");
        } else {
            t.send("/rewind\r");
            t.wait("❯ 1  edit story");
            t.send("\r");
            t.wait("Restore conversation");
            if conflict {
                t.wait("Conflicting changes in story.txt");
            } else {
                t.wait("story.txt");
                t.wait("Restore code and conversation");
                assert_eq!(fs::read_to_string(&path).unwrap(), "revised\n");
            }
        }
        if conflict {
            t.send("\x1b[B\r");
            t.wait("Overwrite those changes too?");
            t.wait("❯ No, keep my changes");
            if action == "conflict" {
                t.send("\r");
                t.wait("shortcuts");
                assert!(root.join("added.txt").exists());
                assert_eq!(fs::read_to_string(&path).unwrap(), "my later edit\n");
                t.send("/rewind 1\r");
                t.wait("Restore conversation");
            } else {
                if action == "late" {
                    fs::write(&path, "changed after preview\n").unwrap();
                }
                t.send("\x1b[B\r");
                if action == "late" {
                    t.wait("changed after the preview");
                    assert!(root.join("added.txt").exists());
                    assert_eq!(
                        fs::read_to_string(&path).unwrap(),
                        "changed after preview\n"
                    );
                    t.finish();
                    continue;
                }
                if action == "undo" {
                    t.wait("2 files restored");
                } else {
                    t.wait("Rewound to before");
                    t.wait("› edit story");
                    t.send("\x03");
                    t.wait("Cleared");
                }
                assert_eq!(fs::read_to_string(&path).unwrap(), "original\n");
                assert!(!root.join("added.txt").exists());
                t.send("/undo\r");
                t.wait("Yes, put them back");
                t.send("\x1b[B\r");
                t.wait("Put back 1 file.");
                assert_eq!(fs::read_to_string(&path).unwrap(), "my later edit\n");
                assert!(!root.join("added.txt").exists());
                t.finish();
                continue;
            }
        }
        if action == "files" {
            t.send("\x1b[B\x1b[B\x1b[B\r");
            t.wait("conversation kept");
        } else {
            t.send(if conflict {
                "\x1b[B\x1b[B\r"
            } else {
                "\x1b[B\r"
            });
            t.wait("Rewound to before");
            t.wait("› edit story");
            t.send("\x03");
            t.wait("Cleared");
        }
        let transcript =
            fs::read_to_string(super::runtime::session(&f).join("transcript.json")).unwrap();
        assert_eq!(
            transcript.contains("changed story"),
            action == "files",
            "{transcript}"
        );
        assert_eq!(
            fs::read_to_string(&path).unwrap(),
            if action == "conflict" {
                "my later edit\n"
            } else {
                "original\n"
            }
        );
        t.send("what changed?\r");
        let mut req = f.request("/responses");
        let input = body(&mut req)["input"].to_string();
        assert_eq!(
            input.contains("restored files and kept the conversation"),
            action == "files",
            "{input}"
        );
        assert_eq!(
            input.contains("rewound the conversation and kept the files"),
            action == "conflict",
            "{input}"
        );
        reply(req, 200, text("checked again"));
        t.wait("checked again");
        t.wait("shortcuts");
        t.finish();
    }
}

#[test]
fn two_idle_terminals_share_turns_but_restore_a_busy_draft_without_sending_it() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        r#"{"session_titles":"off"}"#,
    )
    .unwrap();
    let mut first = Terminal::open(&f, &["--api-base", &f.base]);
    first.wait("Ask anything");
    let answer = |msg: &str| {
        let mut v = text(msg);
        v["usage"] = json!({"input_tokens":100,"output_tokens":30,"cost_usd":0.01});
        v
    };
    first.send("one\r");
    reply(f.request("/responses"), 200, answer("first reply"));
    first.wait("first reply");
    first.wait("shortcuts");
    let session = super::runtime::session(&f);
    let id = session.file_name().unwrap().to_str().unwrap();
    let mut other = Terminal::open(&f, &["--resume", id, "--allow-bash"]);
    other.wait("first reply");
    other.send("remember orange\r");
    let mut req = f.request("/responses");
    assert!(body(&mut req)["input"].to_string().contains("first reply"));
    first.send("which fruit?\r");
    first.wait("Session already in use");
    first.wait("› which fruit?");
    assert!(
        f.server
            .recv_timeout(Duration::from_millis(100))
            .unwrap()
            .is_none()
    );
    reply(req, 200, answer("fruit saved"));
    other.wait("fruit saved");
    other.wait("shortcuts");
    first.send("\r");
    let mut req = f.request("/responses");
    let b = body(&mut req);
    let input = b["input"].to_string();
    assert!(
        input.contains("remember orange") && input.contains("fruit saved"),
        "{input}"
    );
    assert_eq!(input.matches("which fruit?").count(), 1);
    assert!(!input.contains("edited transcript.json"));
    assert!(!b["tools"].to_string().contains("bash"), "{b}");
    reply(req, 200, answer("it was orange"));
    first.wait("it was orange");
    first.wait("fruit saved");
    first.wait("shortcuts");
    other.send("once more\r");
    let mut req = f.request("/responses");
    let b = body(&mut req);
    assert!(b["input"].to_string().contains("it was orange"));
    assert!(b["tools"].to_string().contains("bash"));
    reply(req, 200, answer("orange again"));
    other.wait("orange again");
    other.wait("shortcuts");
    other.finish();
    first.finish();
    let meta: Value =
        serde_json::from_slice(&fs::read(session.join(".state/meta.json")).unwrap()).unwrap();
    assert_eq!(meta["model_calls"], 4);
    assert_eq!(meta["input_tokens"], 400);
    assert_eq!(meta["transcript_edits"], 0);
    let trace = success(f.cmd(&["trace", id, "--verify"]).spawn().unwrap());
    assert!(trace.contains("4 of 4"), "{trace}");
    let journal = fs::read_to_string(session.join("log/journal.jsonl")).unwrap();
    assert!(!journal.contains("\"kind\":\"transcript_edit\""));
    let messages: Vec<Value> =
        serde_json::from_slice(&fs::read(session.join("messages.json")).unwrap()).unwrap();
    assert_eq!(
        messages
            .iter()
            .map(|m| m["text"].as_str().unwrap())
            .collect::<Vec<_>>(),
        ["one", "remember orange", "which fruit?", "once more"]
    );
}

#[test]
fn late_title_cannot_overwrite_a_rename_and_deleted_sessions_do_not_resurrect() {
    let f = Fixture::new();
    let mut t = Terminal::open(&f, &["--api-base", &f.base]);
    t.wait("Ask anything");
    t.send("name this\r");
    reply(f.request("/responses"), 200, text("first exchange"));
    let title = f.request("/responses");
    t.wait("shortcuts");
    let dir = super::runtime::session(&f);
    let id = dir.file_name().unwrap().to_str().unwrap();
    let config = fs::read(dir.join("config.json")).unwrap();
    success(
        f.cmd(&["sessions", "rename", id, "Explicit title"])
            .spawn()
            .unwrap(),
    );
    reply(title, 200, text("ignored suggestion"));
    std::thread::sleep(Duration::from_millis(230));
    assert_eq!(fs::read(dir.join("config.json")).unwrap(), config);
    t.send("continue here\r");
    reply(f.request("/responses"), 200, text("new response"));
    t.wait("new response");
    t.wait("shortcuts");
    let info: Value = serde_json::from_slice(&fs::read(dir.join("session.json")).unwrap()).unwrap();
    assert_eq!(info["title"], "Explicit title");
    success(f.cmd(&["sessions", "rm", id, "--yes"]).spawn().unwrap());
    t.send("unsent question\r");
    t.wait("previous session was removed");
    t.wait("› unsent question");
    assert!(!dir.exists());
    assert!(
        f.home
            .path()
            .join("trash")
            .join(id)
            .join("transcript.json")
            .is_file()
    );
    assert!(
        f.server
            .recv_timeout(Duration::from_millis(100))
            .unwrap()
            .is_none()
    );
    t.send("\x03");
    t.wait("Cleared");
    t.finish();
}

#[test]
fn resume_and_new_keep_project_opt_out_even_when_global_trust_changes() {
    let f = Fixture::new();
    let root = f.home.path().join("work");
    fs::create_dir_all(root.join(".coder/commands")).unwrap();
    fs::create_dir_all(root.join(".agents/skills/private")).unwrap();
    fs::write(root.join("AGENTS.md"), "excluded instructions").unwrap();
    fs::write(
        root.join(".coder/commands/privatecommand.md"),
        "excluded command",
    )
    .unwrap();
    fs::write(
        root.join(".agents/skills/private/SKILL.md"),
        "---\nname: private\ndescription: excluded skill\n---\nbody",
    )
    .unwrap();
    fs::write(
        f.home.path().join("config.json"),
        json!({"session_titles":"off","api_base":f.base,"mid_turn_steering":false}).to_string(),
    )
    .unwrap();
    success(f.cmd(&["untrust"]).current_dir(&root).spawn().unwrap());
    let child = f.cmd(&["-p", "hello"]).current_dir(&root).spawn().unwrap();
    reply(f.request("/responses"), 200, text("first reply"));
    success(child);
    success(f.cmd(&["trust"]).current_dir(&root).spawn().unwrap());
    assert!(
        success(f.cmd(&["skills"]).current_dir(&root).spawn().unwrap()).contains("excluded skill")
    );
    let session = super::runtime::session(&f);
    let id = session.file_name().unwrap().to_str().unwrap();
    let mut t = Terminal::in_folder(&f, &["--resume", id, "--allow-bash"], 26, 110, &root);
    t.wait("first reply");
    t.send("/skills\r");
    t.wait("No skills found.");
    t.send("continue\r");
    let mut req = f.request("/responses");
    let request = body(&mut req);
    assert!(!request.to_string().contains("excluded"), "{request}");
    t.wait("esc to interrupt");
    t.send("/privatecommand\r");
    t.wait("Unknown command /privatecommand");
    t.send("\x15");
    reply(req, 200, text("second reply"));
    t.wait("second reply");
    t.wait("shortcuts");
    t.send("/new\r");
    t.wait("New session");
    t.send("fresh\r");
    let mut req = f.request("/responses");
    let request = body(&mut req);
    assert!(
        !request.to_string().contains("excluded") && !request.to_string().contains("second reply"),
        "{request}"
    );
    reply(req, 200, text("fresh reply"));
    t.wait("fresh reply");
    t.finish();
    let configs = fs::read_dir(f.home.path().join("sessions"))
        .unwrap()
        .map(|e| {
            serde_json::from_slice::<Value>(
                &fs::read(e.unwrap().path().join("config.json")).unwrap(),
            )
            .unwrap()
        })
        .collect::<Vec<_>>();
    assert_eq!(configs.len(), 2);
    assert!(configs.iter().all(|c| c["project_instructions"] == false));
}

#[test]
fn model_and_effort_selections_replace_launch_overrides_for_the_next_session() {
    let f = Fixture::new();
    let mut child = f
        .cmd(&[
            "--plain",
            "--api-base",
            &f.base,
            "--model",
            "launch-model",
            "--effort",
            "low",
        ])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = child.stdin.take().unwrap();
    writeln!(input, "/model picked-model\n/effort high\n/new\nhello").unwrap();
    let mut req = f.request("/responses");
    let request = body(&mut req);
    assert_eq!(request["model"], "picked-model");
    assert_eq!(request["reasoning"]["effort"], "high");
    reply(req, 200, text("reply"));
    writeln!(input, "/quit").unwrap();
    success(child);
}

#[test]
fn context_editor_keeps_the_session_locked_and_records_the_manual_edit_once() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        r#"{"session_titles":"off"}"#,
    )
    .unwrap();
    fs::write(
        f.home.path().join("editor.sh"),
        r#"set -eu
echo 'Editing in progress'
read -r reply
sed 's/original phrase/manual revision/g' "$1" > "$1.new"
mv "$1.new" "$1"
"#,
    )
    .unwrap();
    let mut t = Terminal::run(
        f.cmd(&["--api-base", &f.base])
            .env("EDITOR", "/bin/sh editor.sh"),
        25,
        110,
    );
    t.wait("Ask anything");
    t.send("original phrase\r");
    reply(f.request("/responses"), 200, text("noted"));
    t.wait("noted");
    t.wait("shortcuts");
    let session = super::runtime::session(&f);
    let id = session.file_name().unwrap().to_str().unwrap();
    t.send("/context\r");
    t.wait("Editing in progress");
    let rename = || {
        f.cmd(&["sessions", "rename", id, "new title"])
            .output()
            .unwrap()
    };
    let blocked = rename();
    assert!(!blocked.status.success());
    assert!(String::from_utf8_lossy(&blocked.stderr).contains("already in use"));
    t.send("save\r");
    t.wait("Your edits are sent");
    t.send("what changed?\r");
    let mut req = f.request("/responses");
    let input = body(&mut req)["input"].to_string();
    assert!(
        input.contains("manual revision") && !input.contains("original phrase"),
        "{input}"
    );
    t.wait(" ├─ Context edited · 2 → 2 items");
    reply(req, 200, text("verified"));
    t.wait("verified");
    t.wait("shortcuts");
    assert!(rename().status.success());
    let meta: Value =
        serde_json::from_slice(&fs::read(session.join(".state/meta.json")).unwrap()).unwrap();
    assert_eq!(meta["transcript_edits"], 1);
    t.finish();
    let mut resumed = Terminal::open(&f, &["--resume", id]);
    resumed.wait(" ├─ Context edited · 2 → 2 items");
    resumed.finish();
}

#[test]
fn live_image_edit_updates_context_before_the_reply_without_billing_the_estimate() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        json!({
            "api_base":f.base, "session_titles":"off", "context_window":100000,
            "mid_turn_steering":false,
            "projects":{(f.home.path().canonicalize().unwrap().to_str().unwrap()):"trusted"}
        })
        .to_string(),
    )
    .unwrap();
    let mut t = Terminal::sized(&f, &["--allow-bash"], 32, 126);
    t.wait("Ask anything");
    t.send("inspect the screenshot\r");
    let req = f.request("/responses");
    let dir = super::runtime::session(&f);
    let old = fs::read(dir.join("transcript.json")).unwrap();
    let mut edited: Value = serde_json::from_slice(&old).unwrap();
    let png = "iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAQAAAC1HAwCAAAAC0lEQVR42mNk+A8AAQUBAScY42YAAAAASUVORK5CYII=";
    edited["items"].as_array_mut().unwrap().push(json!({"role":"user","content":[{"type":"input_image","image_url":format!("data:image/png;base64,{png}")}]}));
    let new = serde_json::to_vec(&edited).unwrap();
    fs::write(f.home.path().join("edit.json"), &new).unwrap();
    let mut tool = bash(r#"cat edit.json > "$CODER_SESSION/transcript.json""#);
    tool["usage"] = json!({"input_tokens":10000,"output_tokens":12});
    reply(req, 200, tool);
    let mut held = f.request("/responses");
    let input = body(&mut held)["input"].to_string();
    assert!(
        input.contains(png)
            && input.contains("function_call_output")
            && input.contains("edited transcript.json")
    );
    t.wait("Viewed 1 image · 1×1 · ≈+");
    let journal = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
    let edit = journal
        .lines()
        .map(|line| serde_json::from_str::<Value>(line).unwrap())
        .find(|e| e["kind"] == "transcript_edit")
        .unwrap();
    assert_eq!(edit["when"], "mid-turn");
    assert_eq!(edit["tail"], 2);
    assert_eq!(edit["tokens_before"], 10000);
    assert!(edit["tokens_after_est"].as_u64().unwrap() >= 11500);
    assert_eq!(edit["bytes_before"], old.len());
    assert_eq!(edit["bytes_after"], new.len());
    assert!(!edit.to_string().contains(png));
    t.send("/status\r");
    t.wait("Context  ~");
    t.wait("in 10,000 · out 12");
    t.wait("context edits 1");
    let mut end = text("image inspected");
    end["usage"] = json!({"input_tokens":85000,"output_tokens":50,"input_tokens_details":{"cached_tokens":47500}});
    reply(held, 200, end);
    t.wait("context is 85% full");
    t.wait("shortcuts");
    t.send("/status\r");
    t.wait("85,000 tokens of 100,000 (85%)");
    t.wait("in 95,000 (≥50% cached) · out 62");
    t.finish();
}

#[test]
fn idle_prompt_reloads_expand_placeholders_without_rewriting_the_file() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        json!({
            "api_base":f.base, "session_titles":"off",
            "projects":{(f.home.path().canonicalize().unwrap().to_str().unwrap()):"trusted"}
        })
        .to_string(),
    )
    .unwrap();
    let mut t = Terminal::sized(&f, &["--allow-bash"], 26, 110);
    t.wait("Ask anything");
    t.send("start\r");
    reply(f.request("/responses"), 200, text("started"));
    t.wait("started");
    t.wait("shortcuts");
    let dir = super::runtime::session(&f).canonicalize().unwrap();
    let path = dir.join("prompt.md");
    let config = dir.join("config.json");
    let mut cfg: Value = serde_json::from_slice(&fs::read(&config).unwrap()).unwrap();
    use std::os::unix::fs::MetadataExt;
    let stamp = |file: &std::path::Path| {
        let m = fs::metadata(file).unwrap();
        (m.ino(), m.len(), m.modified().unwrap())
    };
    let mut observations = Vec::new();
    for (i, enabled) in [true, true, false].into_iter().enumerate() {
        let custom = format!("Template {i} {{transcript_path}} · {{image_part}}  ");
        let before = [stamp(&path), stamp(&config)];
        fs::write(&path, &custom).unwrap();
        cfg["progress_updates"] = json!(enabled);
        fs::write(&config, cfg.to_string()).unwrap();
        // Simulate an editor preserving mtimes on a same-length rewrite.
        // Neither the template nor the unchanged config may give a stat hint.
        if i == 1 {
            for (file, old) in [&path, &config].into_iter().zip(before) {
                fs::File::options()
                    .write(true)
                    .open(file)
                    .unwrap()
                    .set_modified(old.2)
                    .unwrap();
                assert_eq!(stamp(file), old);
            }
        }
        let same_stamp = [stamp(&path), stamp(&config)] == before;
        t.send("continue\r");
        let mut req = f.request("/responses");
        let data = body(&mut req);
        let prompt = data["instructions"].as_str().unwrap();
        let expected = format!(
            "Template {i} {} · an input_image part  ",
            dir.join("transcript.json").display()
        );
        assert!(
            prompt.starts_with(&expected),
            "wrong instructions for edit {i}"
        );
        let sections = prompt.matches("## Progress updates").count();
        assert_eq!(sections, usize::from(enabled));
        if !enabled {
            assert_eq!(prompt, expected);
        }
        let response = format!("reply number {i}");
        reply(req, 200, text(&response));
        t.wait(&response);
        t.wait("shortcuts");
        let saved = fs::read_to_string(&path).unwrap();
        assert_eq!(saved, custom);

        // Keep the exact template and request body, abstracting only the
        // temporary directory and the prose following the progress heading.
        let body = prompt
            .split_once("\n## Progress updates")
            .map_or(prompt, |(body, _)| body);
        let normalized = body.replace(dir.to_str().unwrap(), "<session>");
        observations.push(vec![
            i as u64,
            enabled.into(),
            sections as u64,
            same_stamp.into(),
        ]);
        observations.push(normalized.chars().map(u64::from).collect());
        observations.push(saved.chars().map(u64::from).collect());
    }
    t.finish();
    super::design::observe("promptReload.json", &observations);
}

#[test]
fn consecutive_edits_chain_estimates_and_rejection_keeps_manual_shell_results() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        json!({
            "api_base":f.base, "session_titles":"off", "context_window":100000,
            "projects":{(f.home.path().canonicalize().unwrap().to_str().unwrap()):"trusted"}
        })
        .to_string(),
    )
    .unwrap();
    let mut t = Terminal::sized(&f, &["--allow-bash"], 32, 126);
    t.wait("Ask anything");
    t.send("start\r");
    let mut response = text("accepted answer");
    response["usage"] = json!({"input_tokens":10000,"output_tokens":10});
    reply(f.request("/responses"), 200, response);
    t.wait("accepted answer");
    t.wait("shortcuts");
    let dir = super::runtime::session(&f);
    let file = dir.join("transcript.json");
    let mut previous = 10000;
    for i in 1..=2 {
        let mut edited: Value = serde_json::from_slice(&fs::read(&file).unwrap()).unwrap();
        edited["items"]
            .as_array_mut()
            .unwrap()
            .push(json!({"role":"user","content":"unaccepted edit"}));
        fs::write(&file, edited.to_string()).unwrap();
        t.send(&format!("!echo manual-{i}\r"));
        let before = format!("{:.1}K", previous as f64 / 1000.);
        t.wait(&format!("Context edited · {before} →"));
        t.wait("shortcuts");
        t.send("/status\r");
        t.wait(&format!("context edits {i}"));
        let journal = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
        let edits: Vec<Value> = journal
            .lines()
            .map(|l| serde_json::from_str::<Value>(l).unwrap())
            .filter(|e| e["kind"] == "transcript_edit")
            .collect();
        assert_eq!(edits.len(), i);
        let edit = &edits[i - 1];
        assert_eq!(edit["when"], "between turns");
        assert_eq!(edit["tokens_before"], previous);
        previous = edit["tokens_after_est"].as_u64().unwrap();
        assert!(previous > 10000);
    }
    t.send("continue\r");
    let mut req = f.request("/responses");
    assert!(
        body(&mut req)["input"]
            .to_string()
            .contains("unaccepted edit")
    );
    reply(req, 400, json!({}));
    let mut retry = f.request("/responses");
    let recovered = body(&mut retry)["input"].to_string();
    for part in [
        "accepted answer",
        "manual-1",
        "manual-2",
        "continue",
        "transcript was restored",
    ] {
        assert!(recovered.contains(part), "{recovered}");
    }
    assert!(!recovered.contains("unaccepted edit"));
    t.send("/status\r");
    t.wait("Context  10,000 tokens of 100,000 (10%)");
    t.wait("in 10,000 · out 10");
    reply(retry, 200, text("recovered"));
    t.wait("recovered");
    t.wait("shortcuts");
    t.finish();
}

#[test]
fn secure_websocket_first_turn_negotiates_tls_and_survives_a_failed_handshake() {
    use std::net::TcpListener;

    // Vertex and the WebSocket client enable different rustls providers.
    // An ordinary ws:// fixture never exercises provider selection.
    let f = Fixture::new();
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    listener.set_nonblocking(true).unwrap();
    let base = format!("https://{}/v1", listener.local_addr().unwrap());
    fs::write(
        f.home.path().join("config.json"),
        json!({
            "api_base":base, "auth":"none", "mid_turn_steering":true,
            "request_max_retries":0, "stream_max_retries":0,
            "unbounded_connection_retries":false, "session_titles":"off",
            "projects":{(f.home.path().canonicalize().unwrap().to_str().unwrap()):"trusted"}
        })
        .to_string(),
    )
    .unwrap();
    let mut t = Terminal::sized(&f, &["--allow-bash"], 27, 112);
    t.wait("Ask anything");
    t.send("hey\r");

    let mut handshakes = Vec::new();
    for transport in ["WebSocket", "HTTPS fallback"] {
        let start = Instant::now();
        let mut stream = loop {
            match listener.accept() {
                Ok((tcp, _)) => break tcp,
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    assert!(
                        start.elapsed() < Duration::from_secs(5),
                        "No {transport} connection"
                    );
                    std::thread::sleep(Duration::from_millis(10));
                }
                Err(e) => panic!("{transport} accept failed: {e}"),
            }
        };
        stream.set_nonblocking(false).unwrap();
        stream
            .set_read_timeout(Some(Duration::from_secs(4)))
            .unwrap();
        let mut header = [0; 5];
        stream
            .read_exact(&mut header)
            .unwrap_or_else(|e| panic!("No {transport} TLS handshake: {e}"));
        assert_eq!(header[0], 22, "Expected TLS handshake on {transport}");
        let mut payload = vec![0; u16::from_be_bytes([header[3], header[4]]) as usize];
        stream.read_exact(&mut payload).unwrap();
        assert_eq!(
            payload.first(),
            Some(&1),
            "Expected a ClientHello on {transport}"
        );
        // Refuse the handshake. No test CA or credentials are needed.
        handshakes.extend([u64::from(header[0]), u64::from(payload[0])]);
        stream.write_all(&[21, 3, 3, 0, 2, 2, 40]).unwrap();
    }
    t.wait("Stopped");
    t.wait("shortcuts");
    t.send("/status\r");
    t.wait("model calls 0");
    let responsive = t.screen.screen().contents().contains("model calls 0");
    let output = t.finish();
    assert!(!output.contains("panicked"));
    let meta: Value = serde_json::from_slice(
        &fs::read(super::runtime::session(&f).join(".state/meta.json")).unwrap(),
    )
    .unwrap();
    let calls = meta["model_calls"].as_u64().unwrap();
    assert_eq!(calls, 0);
    super::design::observe(
        "tls.json",
        &[handshakes, vec![u64::from(responsive), calls]],
    );
}

#[test]
fn gateway_picker_survives_protocol_switches_and_refreshes_saved_models() {
    let f = Fixture::new();
    let gateway = json!({"api_base":format!("{}/shared/v1", f.base),
        "anthropic_api_base":format!("{}/claude",f.base),"api_key_env":"TEAM_KEY"});
    let mut cfg = json!({"gateway":gateway,"active_connection":"team","model":"gw-claude-opus-5-5",
        "session_titles":"off", "connections":{"team":{"config":{"gateway":gateway}}}});
    let file = f.home.path().join("config.json");
    fs::write(&file, cfg.to_string()).unwrap();
    let mut t = Terminal::run(f.cmd(&[]).env("TEAM_KEY", "fixture-only"), 25, 110);
    t.wait("Ask anything");
    t.send("\x1bp");
    let request = f.request("/shared/v1/models");
    assert_eq!(
        header(&request, "authorization"),
        Some("Bearer fixture-only")
    );
    reply(
        request,
        200,
        json!({"data":[{"id":"gw-gemini-test"},{"id":"gw-claude-test"}]}),
    );
    t.wait("gw-gemini-test");
    t.send("\r");
    // The menu closes before the main thread finishes saving the model.
    // Wait for the actual confirmation before changing that same profile.
    t.wait("gw-gemini-test ·");
    t.send("\x1bp");
    t.wait("gw-claude-test");
    assert!(f.server.try_recv().unwrap().is_none());
    t.send("\x1b");
    t.wait("shortcuts");
    cfg = f.read("config.json");
    cfg["connections"]["team"]["models"] = json!(["edited-list"]);
    fs::write(&file, cfg.to_string()).unwrap();
    t.send("\x1bp");
    t.wait_for("edited-list", "gw-claude-test");
    t.send("\x1b");
    t.wait("shortcuts");
    t.finish();
    assert!(f.server.try_recv().unwrap().is_none());
    assert_eq!(f.read("config.json")["model"], "gw-gemini-test");
}

#[test]
fn foreground_shell_during_inference() {
    let mut rows = Vec::new();
    #[derive(Clone, Copy, PartialEq)]
    enum Boundary {
        Answer,
        Tool,
        Idle,
        Rejected,
        Removed,
        Mixed,
    }
    use Boundary::*;
    for (allow, private, stop, boundary) in [
        (false, false, false, Answer),
        (false, true, false, Answer),
        (true, true, false, Tool),
        (true, false, false, Tool),
        (true, false, true, Tool),
        (true, false, false, Idle),
        (true, false, false, Answer),
        (true, false, false, Rejected),
        (true, false, false, Removed),
        (true, false, false, Mixed),
    ] {
        let late = boundary == Idle;
        let f = Fixture::new();
        fs::write(
            f.home.path().join("config.json"),
            json!({"api_base":f.base,"session_titles":"off","mid_turn_steering":false,"projects":{(f.home.path().canonicalize().unwrap().to_str().unwrap()):"trusted"}}).to_string(),
        )
        .unwrap();
        let mut t = Terminal::sized(&f, if allow { &["--allow-bash"] } else { &[] }, 32, 120);
        t.wait("Ask anything");
        t.send("initial\r");
        let first = f.request("/responses");
        t.wait("esc to interrupt");
        let prefix = if private { "!!" } else { "!" };
        let wait = if stop || late {
            "while [ ! -f release ]; do sleep 0.04; done; "
        } else {
            ""
        };
        fs::write(
            f.home.path().join("fixture.png"),
            b"\x89PNG\r\n\x1a\nfixture",
        )
        .unwrap();
        let command = format!(
            "printf x >> count; echo foreground-$(printf ready) @fixture.png; {wait}exit 7"
        );
        t.send(&format!("{prefix}{command}\r"));
        if !allow {
            t.wait("Start with --allow-bash");
        } else {
            t.wait("foreground-ready");
            if stop {
                t.send("\x1b");
                t.wait("stopped");
            } else if !late && !private {
                t.wait("at its next step");
                if boundary == Mixed {
                    t.send("follow up\r");
                    t.wait("take back");
                }
            }
        }
        let before = fs::read(f.home.path().join("count")).unwrap_or_default();
        if boundary == Tool {
            reply(first, 200, bash("printf agent-output"));
        } else if matches!(boundary, Rejected | Removed) {
            reply(first, 400, json!({"error":{"message":"test rejection"}}));
            t.wait_for("back in the input", "enter queues a message");
            assert!(t.visible().contains("[Command output #1]"));
            if boundary == Removed {
                t.send("\x7ffollow up\r");
            } else {
                t.send("\r");
            }
        } else {
            reply(first, 200, text("initial finished"));
        }
        if late || !allow {
            // Text can already be visible while the agent is still consuming
            // its inbox. Only the receipt signals the idle session boundary.
            t.wait("Worked for");
            if late {
                fs::write(f.home.path().join("release"), "").unwrap();
                t.wait("with your next message");
            }
            t.wait("shortcuts");
            t.send("follow up\r");
        }
        let mut req = f.request("/responses");
        let payload = body(&mut req);
        let input = payload["input"].to_string();
        let copies = input.matches("foreground-ready").count();
        let images = input.matches("input_image").count();
        assert_eq!(images, 0, "Shell output must stay text");
        if copies > 0 {
            let mut expected = format!(
                "I ran this command myself:\n$ {command}\nforeground-ready @fixture.png\n[exit 7]"
            );
            if boundary == Mixed {
                expected.push_str("\n\nfollow up");
            }
            assert!(
                payload["input"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|item| item["role"] == "user" && item["content"][0]["text"] == expected),
                "{input}"
            );
        } else {
            assert!(!input.contains("printf x >> count"), "{input}");
        }
        if late || !allow || boundary == Removed {
            assert!(input.contains("follow up"), "{input}");
            assert!(!input.contains("[Command output"), "{input}");
        } else if boundary == Tool {
            assert!(input.contains("agent-output"), "{input}");
        } else if boundary != Rejected {
            assert!(input.contains("initial finished"), "{input}");
        }
        reply(req, 200, text("completed next request"));
        t.wait("completed next request");
        t.wait("shortcuts");
        let after = fs::read(f.home.path().join("count")).unwrap_or_default();
        assert_eq!(before, after);
        assert!(before.len() <= 1);
        let dir = super::runtime::session(&f);
        let transcript = fs::read_to_string(dir.join("transcript.json")).unwrap();
        if copies > 0 && !late {
            let journal = fs::read_to_string(dir.join("log/journal.jsonl")).unwrap();
            let event = journal
                .lines()
                .map(|line| serde_json::from_str::<Value>(line).unwrap())
                .find(|e| {
                    e["kind"] == "user"
                        && e["text"]
                            .as_str()
                            .is_some_and(|s| s.contains("foreground-ready"))
                })
                .unwrap();
            assert_eq!(
                event["recall_text"],
                if boundary == Mixed { "follow up" } else { "" },
                "{event}"
            );
        }
        for path in fs::read_dir(dir.join("log/outputs")).unwrap() {
            assert!(
                !fs::read_to_string(path.unwrap().path())
                    .unwrap()
                    .contains("foreground-")
            );
        }
        rows.push(vec![
            allow.into(),
            private.into(),
            stop.into(),
            boundary as u64,
            before.len() as u64,
            copies as u64,
            transcript.matches("foreground-ready").count() as u64,
            images as u64,
            input.contains("follow up").into(),
            input.contains("agent-output").into(),
        ]);
        if boundary == Mixed {
            t.send("/rewind 2 chat\r");
            t.wait("Rewound to before");
            t.wait("› follow up");
            t.send(" revised\r");
            let mut revised = f.request("/responses");
            let items = body(&mut revised)["input"].to_string();
            assert!(items.contains("follow up revised"), "{items}");
            assert!(
                !items.contains("foreground-ready") && !items.contains("input_image"),
                "{items}"
            );
            reply(revised, 200, text("revised answer"));
            t.wait("revised answer");
        }
        t.finish();
    }
    super::design::observe("manual.json", &rows);
}

// Deliver a terminal's own reply between the first frame and the user's
// first Enter, with a gap longer than the keyboard Escape timeout.
#[test]
fn first_message_survives_delayed_or_unfinished_terminal_reports() {
    let mut rows = vec![];
    for (i, (before, after, expected)) in [
        ("", "", "hey"),
        ("\x1b]1", "1;rgb:ffff/ffff/ffff\x07", "hey"),
        ("\x1b]11", ";rgb:f/f/f\x1b\\", "hey"),
        ("\x1b]11;rgb:0/0/0", "", "hey"),
        ("\x1b[?2031;2$", "", "hey"),
        ("\x1b[?997;2", "", "hey"),
        ("\x1b]11;rgb:0/0/0", "\x1b[200~note \x1b[201~", "note hey"),
        ("\x1b]11;rgb:f/f/f", "\x1b[?997;1n", "hey"),
        ("\x1b]11;rgb:0/0/0", "abc", "abchey"),
        ("\x1b[?997;2", "123", "123hey"),
        ("", "\x1b]11;rgb:0000/0000/0000", "hey"),
    ]
    .into_iter()
    .enumerate()
    {
        let f = Fixture::new();
        fs::write(
            f.home.path().join("config.json"),
            json!({
                "api_base":f.base,"session_titles":"off","mid_turn_steering":false,
                "projects":{(f.home.path().canonicalize().unwrap().to_str().unwrap()):"trusted"}
            })
            .to_string(),
        )
        .unwrap();
        // If a BEL terminator is misread as Ctrl+G, don't open a real editor.
        let mut t = Terminal::run(
            f.cmd(&["--allow-bash"])
                .env("VISUAL", "/bin/sh -c 'touch editor-was-invoked'"),
            26,
            112,
        );
        t.wait("Ask anything");
        if !before.is_empty() {
            t.send(before);
            std::thread::sleep(Duration::from_millis(120));
        }
        t.send(&format!("{after}hey"));
        // The prompt must be editable before Enter. Waiting for a future
        // control byte makes ordinary text appear to be lost.
        t.wait(expected);
        t.send("\r");
        let mut req = f.request("/responses");
        let data = body(&mut req);
        reply(req, 200, text("first reply"));
        t.wait("first reply");
        t.wait("shortcuts");
        t.finish();
        let opened = f.home.path().join("editor-was-invoked").exists();
        assert!(!opened, "an appearance reply opened the editor in case {i}");
        let prompt = data["input"][0]["content"][0]["text"].as_str().unwrap();
        let prompt = prompt
            .split_once("</context>\n\n")
            .map_or(prompt, |(_, text)| text);
        assert_eq!(prompt, expected, "case {i}");
        assert!(f.server.try_recv().unwrap().is_none());
        let mut row = vec![
            i as u64,
            data["input"].as_array().unwrap().len() as u64,
            opened.into(),
        ];
        row.extend(prompt.bytes().map(u64::from));
        rows.push(row);
    }
    super::design::observe("firstMessage.json", &rows);
}

// A duplicate status report can describe our own enablement. Only the
// original mode determines whether the terminal must be restored on exit.
#[test]
fn terminal_appearance_subscription_restores_only_owned_modes() {
    let mut rows = Vec::new();
    for mode in [0, 1, 2, 3, 4, 9] {
        let f = Fixture::new();
        fs::write(f.home.path().join("config.json"), r#"{"theme":"auto"}"#).unwrap();
        let mut term = Terminal::open(&f, &["--api-base", &f.base]);
        term.wait("Ask anything");
        term.send(&format!("\x1b[?2031;{mode}$y\x1b[?2031;2$ydraft remains"));
        term.wait("draft remains");
        term.send("\x15");
        term.wait("Ask anything");
        let raw = term.finish();
        let counts = ["\x1b[?2031$p", "\x1b[?2031h", "\x1b[?996n", "\x1b[?2031l"]
            .map(|query| raw.matches(query).count() as u64);
        let owns = u64::from(mode == 2);
        assert_eq!(
            counts,
            [1, owns, u64::from((1..=3).contains(&mode)), owns],
            "{mode}"
        );
        assert!(f.server.try_recv().unwrap().is_none());
        let mut row = vec![mode];
        row.extend(counts);
        rows.push(row);
    }
    super::design::observe("terminalModes.json", &rows);
}

#[test]
fn repeated_paste_labels_survive_withdrawal_but_never_reach_the_model() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        json!({"api_base": f.base, "session_titles": "off", "mid_turn_steering": false})
            .to_string(),
    )
    .unwrap();
    let mut t = Terminal::open(&f, &[]);
    t.wait("Ask anything");
    t.send("hold this turn\r");
    let first = f.request("/responses");
    t.wait("esc to interrupt");
    let text_body = format!("/quit {}", "x".repeat(1501));
    let paste = format!("\x1b[200~{text_body}\x1b[201~");
    t.send(&paste);
    t.wait("[Pasted text #1 +1 lines]");
    t.send(&format!("\x7f{paste}{paste}"));
    let pair = "[Pasted text #2 +1 lines][Pasted text #3 +1 lines]";
    t.wait(pair);
    t.send("\r");
    t.wait_for("↳", pair);
    t.send("\x1b[A");
    t.wait(pair);
    t.send(" question\r");
    t.wait_for("↳", pair);
    reply(first, 200, text("Ready."));
    let mut next = f.request("/responses");
    let request = body(&mut next);
    let last = request["input"].as_array().unwrap().last().unwrap();
    assert_eq!(
        last["content"][0]["text"],
        format!("{text_body}{text_body} question")
    );
    reply(next, 200, text("Received."));
    t.wait("Received.");
    t.finish();
}

#[test]
fn folded_prefix_survives_queue_and_restart_without_sharing_private_shell() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        json!({
            "api_base":f.base, "session_titles":"off","mid_turn_steering":false,
            "projects":{(f.home.path().canonicalize().unwrap().to_str().unwrap()):"trusted"}
        })
        .to_string(),
    )
    .unwrap();
    let mut t = Terminal::sized(&f, &["--allow-bash"], 30, 120);
    t.wait("Ask anything");
    let paste = |prefix: &str| format!("\x1b[200~{prefix}{}\x1b[201~", "x".repeat(1501));
    t.send(&paste(
        "!!printf private > privateflag; echo local-$(printf ready) #",
    ));
    t.send("\r");
    t.wait("local-ready");
    t.wait("shortcuts");
    let private = fs::read_to_string(f.home.path().join("privateflag")).unwrap();
    assert_eq!(private, "private");
    t.send("hold this turn\r");
    let mut first = f.request("/responses");
    let mut leaked = body(&mut first).to_string().contains("privateflag");
    t.wait("esc to interrupt");
    let prefix = "!printf ran > shellflag #";
    let raw = format!("{prefix}{}", "x".repeat(1501));
    t.send(&paste(prefix));
    t.wait("[Pasted text");
    t.send("\r");
    t.wait("↳");
    reply(first, 200, text("initial finished"));
    let mut verify = |mut t: Terminal, resume: bool| {
        let mut req = f.request("/responses");
        let payload = body(&mut req);
        leaked |= payload.to_string().contains("privateflag");
        let last = payload["input"].as_array().unwrap().last().unwrap();
        let exact = last["content"][0]["text"] == raw;
        let ran = f.home.path().join("shellflag").exists();
        assert!(exact && !ran && !leaked, "{last}");
        reply(
            req,
            200,
            text(if resume {
                "recalled paste"
            } else {
                "queued paste"
            }),
        );
        t.wait(if resume {
            "recalled paste"
        } else {
            "queued paste"
        });
        t.wait("shortcuts");
        t.finish();
        vec![
            resume as u64,
            exact as u64,
            ran as u64,
            (private == "private") as u64,
            leaked as u64,
        ]
    };
    let queued = verify(t, false);
    let mut resumed = Terminal::sized(&f, &["--allow-bash", "-c"], 30, 120);
    resumed.wait("Ask anything");
    resumed.send("\x1b[A");
    resumed.wait("[Pasted text");
    resumed.send("\r");
    super::design::observe("pasteDelivery.json", &[queued, verify(resumed, true)]);
}

fn shell_fixture() -> Fixture {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        json!({
            "api_base":f.base,"session_titles":"off","mid_turn_steering":false,
            "projects":{(f.home.path().canonicalize().unwrap().to_str().unwrap()):"trusted"}
        })
        .to_string(),
    )
    .unwrap();
    f
}

#[test]
fn folded_command_failure_keeps_status_and_tail_on_a_narrow_screen() {
    let f = shell_fixture();
    let mut t = Terminal::sized(&f, &["--allow-bash"], 30, 56);
    t.wait("Ask anything");
    t.send("show the build failure\r");
    let script = format!(
        ": build-{}\n# hidden instruction\nfor n in {{1..20}}; do echo line-$n-end; done\nprintf '%0350d\\n' 123456\necho build-failed\nexit 7",
        "界".repeat(72)
    );
    let mut call = bash(&script);
    call["output"][0]["arguments"] = json!({"command":script, "timeout_s":25}).to_string().into();
    reply(f.request("/responses"), 200, call);
    let next = f.request("/responses");
    t.wait("build-failed");
    reply(next, 200, text("done"));
    t.wait("Worked for");
    let screen = t.visible();
    let header = screen
        .lines()
        .find(|line| line.contains("$ : build"))
        .unwrap_or_else(|| panic!("{screen}"));
    assert!(
        header.contains("…")
            && header.contains("+5 lines")
            && header.contains("timeout 25s")
            && header.contains("exit 7"),
        "{screen}"
    );
    assert!(
        screen.contains("… +15 earlier lines") && screen.contains("ctrl+o"),
        "{screen}"
    );
    assert!(
        screen.contains("line-16-end") && !screen.contains("line-15-end"),
        "{screen}"
    );
    assert!(
        !screen.contains("hidden instruction") && !screen.contains("123456"),
        "{screen}"
    );
    t.send("\x0f");
    t.wait("123456");
    t.send("\x1b[5~");
    t.wait("hidden instruction");
    t.finish();

    let mut replay = Terminal::sized(&f, &["--allow-bash", "-c"], 30, 56);
    replay.wait("timeout 25s");
    replay.wait("build-failed");
    assert!(!replay.visible().contains("hidden instruction"));
    replay.finish();
}

#[test]
fn manual_shell_preview_shows_both_the_start_and_end_of_long_output() {
    let f = shell_fixture();
    let mut t = Terminal::sized(&f, &["--allow-bash"], 36, 100);
    t.wait("Ask anything");
    t.send("!for i in {1..55}; do echo preview-$i-end; done\r");
    t.wait("with your next message");
    let visible = t.visible();
    assert!(
        visible.contains("preview-1-end") && visible.contains("preview-55-end"),
        "{visible}"
    );
    assert!(
        visible.contains("ctrl+o") && !visible.contains("preview-29-end"),
        "{visible}"
    );
    t.send("\x0f");
    t.wait("preview-29-end");
    t.finish();
}

#[test]
fn shell_summary_distinguishes_quoted_arguments_from_file_redirections() {
    let f = shell_fixture();
    fs::write(f.home.path().join("tee"), "a>b\n").unwrap();
    let mut t = Terminal::sized(&f, &["--allow-bash"], 28, 110);
    t.wait("Ask anything");
    t.send("check the files\r");
    let commands = [
        "grep 'a>b' tee",
        "cat tee",
        "cat 'tee' 2>/dev/null",
        "cat ./tee 1>out",
        "cat out &>copy",
    ];
    let calls = commands
        .into_iter()
        .enumerate()
        .map(|(id, command)| {
            json!({
                "type":"function_call","name":"bash","call_id":format!("call_{id}"),
                "arguments":json!({"command":command}).to_string()
            })
        })
        .collect::<Vec<_>>();
    reply(
        f.request("/responses"),
        200,
        json!({"status":"completed","output":calls}),
    );
    reply(f.request("/responses"), 200, text("done"));
    t.wait("Worked for");
    assert_eq!(
        fs::read_to_string(f.home.path().join("copy")).unwrap(),
        "a>b\n"
    );
    let screen = t.visible();
    assert!(
        screen.contains("Searched for 1 pattern, read 2 files, ran 2 shell commands"),
        "{screen}"
    );
    t.finish();
}

#[test]
fn opt_in_tui_metrics_count_actual_frames_without_printing_content() {
    let f = Fixture::new();
    for enabled in [false, true] {
        let mut cmd = f.cmd(&["--api-base", &f.base]);
        cmd.env_remove("CODER_TUI_METRICS");
        if enabled {
            cmd.env("CODER_TUI_METRICS", "1");
        }
        let mut t = Terminal::run(&mut cmd, 22, 98);
        drop(cmd);
        t.wait("Ask anything");
        // The last backspace can be coalesced with the following typing burst.
        t.send("\x7f\x7f\x7f\x7f\x7f\x7fprivate-draft");
        t.wait("› private-draft");
        t.send("\x15\x0c");
        t.wait("Ask anything");
        let raw = t.finish();
        assert_eq!(raw.contains("TUI metrics:"), enabled);
        if !enabled {
            continue;
        }
        let (before, report) = raw.split_once("TUI metrics: ").unwrap();
        assert!(before.contains("\x1b[?1049l"));
        let stats: std::collections::HashMap<_, _> = report
            .lines()
            .next()
            .unwrap()
            .split_whitespace()
            .map(|field| {
                let (key, value) = field.split_once('=').unwrap();
                (key, value.parse::<usize>().unwrap())
            })
            .collect();
        let frames: Vec<_> = before
            .split_inclusive("\x1b[?2026l")
            .filter_map(|part| {
                part.split_once("\x1b[?2026h")
                    .map(|(_, frame)| frame.len() + 8)
            })
            .collect();
        assert_eq!(stats["written"], frames.len());
        assert_eq!(stats["bytes"], frames.iter().sum::<usize>());
        assert!(stats["requested"] >= stats["written"] + 3, "{stats:?}");
        assert!(stats["cells"] > 0 && stats["draw_us"] > 0 && stats["bytes_per_second"] > 0);
    }
}

fn grant_fixture() -> Fixture {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        json!({
            "session_titles":"off", "api_base":f.base,
            "projects":{f.home.path().canonicalize().unwrap().to_str().unwrap():"trusted"}
        })
        .to_string(),
    )
    .unwrap();
    f
}

fn offered_bash(f: &Fixture) -> bool {
    let mut req = f.request("/responses");
    let tools = body(&mut req)["tools"].clone();
    reply(req, 200, text("permission checked"));
    tools
        .as_array()
        .is_some_and(|tools| tools.iter().any(|tool| tool["name"] == "bash"))
}

fn check_chat(f: &Fixture, args: &[&str], expected: bool) -> Vec<u64> {
    let mut t = Terminal::open(f, args);
    t.wait("shortcuts");
    t.send("check permission\r");
    let offered = offered_bash(f);
    t.wait("shortcuts");
    let shown = t.visible().contains("bash on");
    assert_eq!((offered, shown), (expected, expected), "{args:?}");
    t.finish();
    vec![offered.into(), shown.into()]
}

#[test]
fn foreground_shell_owns_input_until_it_exits() {
    let f = grant_fixture();
    let mut t = Terminal::sized(&f, &["--allow-bash"], 32, 120);
    let hints = |t: &Terminal| {
        let screen = t.visible();
        [
            "Esc stops command",
            "enter queues a message",
            "? for shortcuts",
            "Ask anything",
        ]
        .map(|hint| u64::from(screen.contains(hint)))
        .to_vec()
    };
    t.wait("Ask anything");
    t.send("initial\r");
    let req = f.request("/responses");
    t.wait("enter queues a message");
    let mut rows = vec![hints(&t)];
    // Keep the private shell alive across the provider receipt. Its first
    // output is not evidence that the editor can accept /quit yet.
    t.send("!!echo shell-$(printf ready); while [ ! -f release ]; do sleep 0.04; done\r");
    t.wait("shell-ready");
    rows.push(hints(&t));
    reply(req, 200, text("turn complete"));
    t.wait("Worked for");
    rows.push(hints(&t));
    fs::write(f.home.path().join("release"), "").unwrap();
    assert_eq!(rows[2], [1, 0, 0, 0], "premature editor readiness");
    t.wait_for("? for shortcuts", "Esc stops command");
    rows.push(hints(&t));
    t.finish();
    super::design::observe("shellReadiness.json", &rows);
}

#[test]
fn tools_changes_bash_for_the_selected_chat() {
    let f = grant_fixture();
    let grants = f.home.path().join("bash-grants");
    let mut rows = vec![];
    let mut check = |t: &mut Terminal, enabled: bool| {
        let step = format!("inspect permission {}", rows.len());
        let marker = format!("ran-{}", rows.len());
        t.send(&format!("{step}\r"));
        let mut req = f.request("/responses");
        let sent = body(&mut req);
        assert!(sent["input"].to_string().contains(&step));
        assert!(!sent["input"].to_string().contains("/tools"));
        let offered = sent["tools"]
            .as_array()
            .is_some_and(|tools| tools.iter().any(|tool| tool["name"] == "bash"));
        t.wait("esc to interrupt");
        t.send(&format!("!!touch {marker}; echo shell-$(printf ready)\r"));
        t.wait(if enabled {
            "shell-ready"
        } else {
            "Start with --allow-bash"
        });
        reply(req, 200, text("checked"));
        t.wait("shortcuts");
        let shown = t.visible().contains("bash on");
        let ran = f.home.path().join(marker).exists();
        let saved = grants.is_dir() && fs::read_dir(&grants).unwrap().next().is_some();
        assert_eq!([offered, shown, ran], [enabled; 3]);
        rows.push(vec![
            u64::from(offered),
            shown.into(),
            ran.into(),
            saved.into(),
        ]);
    };
    let mut t = Terminal::open(&f, &[]);
    t.wait("shortcuts");
    t.send("/tools\r");
    t.wait("❯ Disable Bash");
    t.send("\x1b");
    t.wait_for("shortcuts", "Enable Bash");
    check(&mut t, false);
    t.send("/tools\r");
    t.wait("Tools · Bash is off");
    t.send("\x1b[B\r");
    t.wait("bash on");
    check(&mut t, true);
    t.send("/tools\r");
    t.wait("❯ Enable Bash");
    t.send("\x1b");
    t.wait_for("shortcuts", "Disable Bash");
    check(&mut t, true);
    t.finish();
    let mut t = Terminal::open(&f, &["-c"]);
    t.wait("bash on");
    check(&mut t, true);
    t.send("/tools\r");
    t.wait("Tools · Bash is on");
    t.send("\x1b[A\r");
    t.wait_for("Bash is off for this chat", "bash on");
    check(&mut t, false);
    t.finish();
    let mut t = Terminal::open(&f, &["-c"]);
    t.wait("shortcuts");
    check(&mut t, false);
    t.finish();
    let mut t = Terminal::open(&f, &["-c", "--no-bash"]);
    t.wait("shortcuts");
    t.send("/tools\r");
    t.wait("locked off by --no-bash");
    check(&mut t, false);
    t.finish();
    super::design::observe("toolsMenu.json", &rows);
}

#[test]
fn tools_does_not_grant_from_text_or_failed_storage() {
    let f = grant_fixture();
    let mut cmd = f.cmd(&["--plain"]);
    let mut child = cmd.stdin(Stdio::piped()).spawn().unwrap();
    writeln!(
        child.stdin.take().unwrap(),
        "/tools\n/tools on\ncheck\n/quit"
    )
    .unwrap();
    assert!(!offered_bash(&f));
    success(child);
    let grants = f.home.path().join("bash-grants");
    let mut t = Terminal::open(&f, &[]);
    t.wait("shortcuts");
    fs::write(&grants, "not a private directory").unwrap();
    t.send("/tools\r");
    t.wait("Enable Bash");
    t.send("\x1b[B\r");
    t.wait("Invalid private Bash grants folder");
    t.send("check\r");
    assert!(!offered_bash(&f));
    t.wait("permission checked");
    t.wait("shortcuts");
    fs::remove_file(&grants).unwrap();
    t.send("/tools\r");
    t.wait("Enable Bash");
    t.send("\x1b[B\r");
    t.wait("bash on");
    fs::rename(&grants, f.home.path().join("saved-grants")).unwrap();
    fs::write(&grants, "not a directory").unwrap();
    t.send("/tools\r");
    t.wait("Disable Bash");
    t.send("\x1b[A\r");
    t.wait_for("saved grant could not be removed", "bash on");
    fs::remove_file(&grants).unwrap();
    fs::rename(f.home.path().join("saved-grants"), &grants).unwrap();
    let mut rows = Vec::new();
    let mut inspect = |t: &mut Terminal, saved: bool| {
        t.send("check again\r");
        t.wait("esc to interrupt");
        let offered = offered_bash(&f);
        t.wait("shortcuts");
        let exists = fs::read_dir(&grants).unwrap().next().is_some();
        assert_eq!((offered, exists), (false, saved));
        rows.push(vec![u64::from(offered), u64::from(exists)]);
    };
    inspect(&mut t, true);
    for _ in 0..2 {
        t.send("/tools\r");
        t.wait("❯ Disable Bash");
        t.send("\r");
        t.wait_for("shortcuts", "Enable Bash");
        inspect(&mut t, false);
    }
    t.finish();
    let mut t = Terminal::open(&f, &["-c"]);
    t.wait("shortcuts");
    inspect(&mut t, false);
    t.finish();
    super::design::observe("toolsRepair.json", &rows);
}

#[test]
fn bash_grants_follow_the_selected_terminal_session_only() {
    let f = grant_fixture();
    let mut rows = vec![check_chat(&f, &["--allow-bash"], true)];
    let folder = super::runtime::session(&f);
    let id = folder.file_name().unwrap().to_str().unwrap();
    rows.push(check_chat(&f, &["-c"], true));
    rows.push(check_chat(&f, &["--resume", id], true));
    for print in [true, false] {
        let mut cmd = f.cmd(&["--resume", id]);
        if print {
            cmd.args(["-p", "headless"]);
        } else {
            cmd.arg("--plain").stdin(Stdio::piped());
        }
        let mut child = cmd.spawn().unwrap();
        if !print {
            writeln!(child.stdin.take().unwrap(), "piped\n/quit").unwrap();
        }
        let offered = offered_bash(&f);
        assert!(!offered);
        success(child);
        rows.push(vec![offered.into(), 0]);
    }
    rows.push(check_chat(&f, &["--resume", id, "--fork"], false));
    rows.push(check_chat(&f, &[], false));
    rows.push(check_chat(&f, &["--resume", id], true));
    rows.push(check_chat(&f, &["--resume", id, "--no-bash"], false));
    // Neither an old agent flag nor a fabricated config preference is consent.
    for (file, key) in [("session.json", "agent"), ("config.json", "allow_bash")] {
        let path = folder.join(file);
        let mut v: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        v[key] = json!(true);
        fs::write(path, v.to_string()).unwrap();
    }
    rows.push(check_chat(&f, &["--resume", id], false));
    rows.push(check_chat(&f, &["--resume", id, "--allow-bash"], true));
    rows.push(check_chat(&f, &["--resume", id], true));
    assert_eq!(
        f.cmd(&["--allow-bash", "--no-bash"])
            .output()
            .unwrap()
            .status
            .code(),
        Some(2)
    );
    super::design::observe("bashGrants.json", &rows);
}

// Removing a saved native grant affects the next open, not another live terminal.
#[test]
fn revocation_changes_next_open_not_other_live_chat() {
    use std::{collections::HashSet, os::unix::fs::MetadataExt};

    // Match both parts of the same frame. Do not print screen contents on timeout.
    fn frame(t: &mut Terminal, marker: &str, footer: &str) {
        let deadline = Instant::now() + Duration::from_secs(8);
        loop {
            let screen = t.visible();
            if screen.contains(marker) && screen.contains(footer) {
                return;
            }
            let left = deadline.saturating_duration_since(Instant::now());
            assert!(!left.is_zero(), "missing peer grant frame");
            let bytes = t.output.recv_timeout(left).expect("peer grant frame");
            t.screen.process(&bytes);
        }
    }

    const PRIVATE: &str = "peer-project-instruction-not-for-wire";
    let f = Fixture::new();
    let project = tempfile::tempdir().unwrap();
    let cwd = project.path().canonicalize().unwrap();
    fs::write(cwd.join("AGENTS.md"), PRIVATE).unwrap();
    let settings = json!({
        "provider":"openai-responses", "api_base":f.base, "model":"unpriced-local",
        "auth":"none", "stream":false, "session_titles":"off", "next_question":false,
        "mid_turn_steering":false, "status_line":false, "progress_updates":false,
        "projects":{(cwd.to_str().unwrap()):"untrusted"}
    });
    fs::write(f.home.path().join("config.json"), settings.to_string()).unwrap();
    let open = |args: &[&str], badge: &str| {
        let mut t = Terminal::run(
            f.cmd(&["--context-policy", "full"])
                .args(args)
                .current_dir(&cwd),
            36,
            128,
        );
        frame(&mut t, badge, "? for shortcuts");
        t
    };
    let mut seed = open(&["--allow-bash"], "bash on");
    let dir = super::runtime::session(&f);
    let sid = dir.file_name().unwrap().to_str().unwrap();
    let read = |name: &str| -> Value {
        serde_json::from_slice(&fs::read(dir.join(name)).unwrap()).unwrap()
    };
    let provider = read(".state/meta.json")["session_id"].clone();
    assert!(provider.is_string());
    let lock_path = dir.join(".state/session.lock");
    let lock = fs::File::open(&lock_path).unwrap();
    let held = || {
        let current = fs::symlink_metadata(&lock_path).unwrap();
        let original = lock.metadata().unwrap();
        assert!(current.dev() == original.dev() && current.ino() == original.ino());
        match lock.try_lock() {
            Err(fs::TryLockError::WouldBlock) => true,
            Err(fs::TryLockError::Error(e)) => panic!("session lock probe failed: {e}"),
            Ok(()) => {
                lock.unlock().unwrap();
                false
            }
        }
    };
    let grants = f.home.path().join("bash-grants");
    let name: String = Sha256::digest(sid.as_bytes())
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    let file = grants.join(name);
    let original = fs::read(&file).unwrap();
    assert_eq!(
        serde_json::from_slice::<String>(&original).unwrap().len(),
        64
    );
    let saved = || {
        let mut entries = fs::read_dir(&grants).unwrap();
        let Some(entry) = entries.next() else {
            return 0_u64;
        };
        let entry = entry.unwrap();
        assert!(entry.file_type().unwrap().is_file() && entry.path() == file);
        assert!(entries.next().is_none() && fs::read(&file).unwrap() == original);
        1
    };

    let mut rows = Vec::new();
    let mut history: Vec<Value> = Vec::new();
    let mut journal: Vec<Value> = Vec::new();
    let mut opened = HashSet::new();
    let mut turn = |t: &mut Terminal, owner: u64| {
        let step = rows.len() + 1;
        let prompt = format!("peer question {step}");
        let answer = format!("peer answer {step}");
        let enabled = t.visible().contains("bash on");
        let on_submit = saved();
        t.send(&format!("{prompt}\r"));
        let mut req = f.request("/responses");
        frame(t, &prompt, "esc to interrupt");
        let busy = held();
        assert!(busy);
        let before = saved();
        assert_eq!(before, on_submit);
        let session = uuid::Uuid::parse_str(header(&req, "session_id").unwrap()).unwrap();
        assert!(header(&req, "Authorization").is_none());
        assert!(provider == session.simple().to_string());
        let wire = body(&mut req);
        assert!(wire["model"] == "unpriced-local" && wire["stream"] == false);
        assert!(wire["prompt_cache_key"] == provider);
        let leak = wire.to_string().contains(PRIVATE);
        assert!(!leak);
        let tools = wire["tools"].as_array().unwrap();
        assert!(
            tools
                .iter()
                .all(|t| t["type"] == "function" && t["name"] == "bash")
        );
        assert_eq!(tools.len(), usize::from(enabled));
        let input = wire["input"].as_array().unwrap();
        let [last] = input
            .strip_prefix(history.as_slice())
            .expect("saved prefix")
        else {
            panic!("expected one new message");
        };
        assert!(last["role"] == "user");
        let text_in = last["content"][0]["text"].as_str().unwrap();
        if step == 1 {
            assert!(text_in.contains("<environment>"));
        }
        assert!(text_in.ends_with(&prompt) && text_in.matches(&prompt).count() == 1);
        let users = input.iter().filter(|m| m["role"] == "user").count();
        let answers = input.iter().filter(|m| m["role"] == "assistant").count();
        assert_eq!((users, answers), (step, step - 1));

        let cached = if step == 1 { 8 } else { 0 };
        let mut response = text(&answer);
        response["usage"] = json!({"input_tokens":40, "output_tokens":step,
            "input_tokens_details":{"cached_tokens":cached}});
        reply(req, 200, response);
        // A receipt is delivered only after idle() releases the session lock.
        frame(t, &answer, "? for shortcuts");
        let released = !held();
        assert!(released);
        assert_eq!(t.visible().contains("bash on"), enabled);
        let after = saved();
        assert_eq!(before, after);
        assert!(f.server.try_recv().unwrap().is_none());
        assert_eq!(
            fs::read_dir(f.home.path().join("sessions"))
                .unwrap()
                .count(),
            1
        );
        let info = read("session.json");
        assert!(info["id"] == sid && info["cwd"] == cwd.to_str().unwrap());
        assert_eq!(info["agent"], enabled);
        assert_eq!(read("config.json")["project_instructions"], false);

        // Only Responses item IDs are stripped from this text-only wire history.
        history = read("transcript.json")["items"].as_array().unwrap().clone();
        for item in &mut history {
            assert!(item["type"] == "message");
            assert_eq!(item["content"].as_array().unwrap().len(), 1);
            item.as_object_mut().unwrap().remove("id");
        }
        let [tail] = history
            .strip_prefix(input.as_slice())
            .expect("submitted input")
        else {
            panic!("expected one saved answer");
        };
        assert!(tail["role"] == "assistant" && tail["content"][0]["text"] == answer);
        let messages = read("messages.json");
        let messages = messages.as_array().unwrap();
        assert_eq!(messages.len(), step);
        for (i, m) in messages.iter().enumerate() {
            assert!(m["text"] == format!("peer question {}", i + 1) && m["items"] == 2 * i);
        }

        let log: Vec<Value> = fs::read_to_string(dir.join("log/journal.jsonl"))
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        let mut delta = log
            .strip_prefix(journal.as_slice())
            .expect("journal prefix");
        if opened.insert(owner) {
            assert!(delta[0]["type"] == "session" && delta[0]["id"] == sid);
            delta = &delta[1..];
        }
        let [user, call, assistant, usage, result] = delta else {
            panic!("unexpected peer turn events");
        };
        assert!(user["type"] == "user" && user["text"] == prompt);
        assert!(call["type"] == "model_call" && call["turn"] == step);
        assert!(assistant["type"] == "assistant" && assistant["text"] == answer);
        assert!(usage["type"] == "usage" && usage["turn"] == step);
        assert_eq!(usage["input_tokens"], 40);
        assert_eq!(usage["output_tokens"], step);
        assert_eq!(usage["cached_tokens"], cached);
        assert_eq!(usage["cache_write_tokens"], 0);
        assert!(usage["usage_complete"] == true && usage["cache_measured"] == true);
        assert!(usage["cost_known"] == false && usage["cost_usd"].is_null());
        assert!(
            result["type"] == "result" && result["status"] == "done" && result["session"] == sid
        );
        let opens = log.iter().filter(|e| e["type"] == "session").count();
        let bills: Vec<_> = log
            .iter()
            .filter(|e| e["type"] == "usage")
            .map(|e| e["billing_id"].as_str().unwrap())
            .collect();
        let distinct = bills.iter().copied().collect::<HashSet<_>>().len();
        assert!(bills.iter().all(|id| !id.is_empty()));
        assert_eq!((opens, bills.len(), distinct), (opened.len(), step, step));
        let meta = read(".state/meta.json");
        assert!(meta["session_id"] == provider && meta["last_billing_id"] == usage["billing_id"]);
        assert!(meta["billing_receipt"].is_null() && meta["cost_known"] == false);
        assert_eq!(meta["transcript_edits"], 0);
        assert_eq!(meta["cache_write_tokens"], 0);
        assert_eq!(meta["bash_calls"], 0);
        assert_eq!(meta["tool_calls"], 0);
        assert_eq!(meta["model_calls"], step);
        assert_eq!(meta["input_tokens"], 40 * step);
        assert_eq!(meta["output_tokens"], step * (step + 1) / 2);
        assert_eq!(meta["cached_tokens"], 8);
        rows.push([
            step as u64,
            owner,
            before,
            tools.len() as u64,
            after,
            leak.into(),
            users as u64,
            answers as u64,
            busy.into(),
            released.into(),
            opens as u64,
            bills.len() as u64,
            distinct as u64,
            meta["model_calls"].as_u64().unwrap(),
            meta["input_tokens"].as_u64().unwrap(),
            meta["output_tokens"].as_u64().unwrap(),
            meta["cached_tokens"].as_u64().unwrap(),
            messages.len() as u64,
        ]);
        journal = log;
    };

    assert_eq!(saved(), 1);
    turn(&mut seed, 1);
    seed.finish();
    assert_eq!(saved(), 1);
    let resume = ["--resume", sid];
    let mut live = open(&resume, "bash on");
    turn(&mut live, 2);
    assert_eq!(saved(), 1);
    let mut peer = open(&["--resume", sid, "--no-bash"], "bash off");
    assert_eq!(saved(), 0);
    turn(&mut peer, 3);
    peer.finish();
    // Same PTY must load the peer answer, not reopen or inherit again.
    assert_eq!(saved(), 0);
    frame(&mut live, "bash on", "? for shortcuts");
    turn(&mut live, 2);
    live.finish();
    assert_eq!(saved(), 0);
    let mut next = open(&resume, "bash off");
    assert_eq!(saved(), 0);
    turn(&mut next, 4);
    next.finish();
    assert_eq!(saved(), 0);
    assert!(f.server.try_recv().unwrap().is_none());
    super::receipts::observe("peerGrant.json", &rows);
}

#[test]
fn bash_grants_never_follow_a_changed_folder_or_connection() {
    let f = grant_fixture();
    check_chat(&f, &["--allow-bash"], true);
    let folder = super::runtime::session(&f);
    let id = folder.file_name().unwrap().to_str().unwrap();
    for (file, key, new) in [
        ("session.json", "cwd", json!(folder)),
        ("config.json", "connection_id", json!("different")),
    ] {
        let path = folder.join(file);
        let saved = fs::read(&path).unwrap();
        let mut v: Value = serde_json::from_slice(&saved).unwrap();
        v[key] = new;
        fs::write(&path, v.to_string()).unwrap();
        check_chat(&f, &["--resume", id], false);
        fs::write(path, saved).unwrap();
    }
    let replacement = f.home.path().join("copy");
    fs::rename(&folder, &replacement).unwrap();
    fs::create_dir(&folder).unwrap();
    for item in fs::read_dir(replacement).unwrap() {
        let item = item.unwrap();
        fs::rename(item.path(), folder.join(item.file_name())).unwrap();
    }
    check_chat(&f, &["--resume", id], false);
}

#[test]
fn bash_grants_restore_manual_shell_and_switch_with_the_picker() {
    let f = grant_fixture();
    check_chat(&f, &["--allow-bash"], true);
    let mut t = Terminal::open(&f, &["--resume"]);
    t.wait("check permission");
    t.send("\r");
    t.wait("bash on");
    t.send("!!printf 'shell-%s' restored\r");
    t.wait("shell-restored");
    t.send("/new\r");
    t.wait_for("New session", "bash on");
    t.send("!!echo blocked > should-not-run\r");
    t.wait("Start with --allow-bash");
    assert!(!f.home.path().join("should-not-run").exists());
    t.send("/resume\r");
    t.wait("check permission");
    t.send("\r");
    t.wait("bash on");
    t.send("again\r");
    assert!(offered_bash(&f));
    t.wait("shortcuts");
    t.finish();
}

#[test]
fn compaction_cost_and_cache_ratio_survive_exit_before_the_next_step() {
    let f = Fixture::new();
    fs::write(
        f.home.path().join("config.json"),
        json!({
            "api_base":f.base,"session_titles":"off","context_window":100000,
            "pricing_per_token":{"input":0.00001,"cached_input":0.000002,"output":0.00003},
            "compaction":{"enabled":false,"keep_recent_tokens":1}
        })
        .to_string(),
    )
    .unwrap();
    let answer = |value: &str, input: u64, read: u64| {
        let mut response = text(value);
        response["usage"] = json!({"input_tokens":input,"input_tokens_details":{"cached_tokens":read},"output_tokens":1000});
        response
    };
    let metrics = |t: &Terminal| {
        let screen = t.visible();
        let footer = screen.lines().last().unwrap();
        footer[footer.find("cache:").unwrap()..]
            .chars()
            .map(u64::from)
            .collect::<Vec<_>>()
    };
    let mut t = Terminal::sized(&f, &[], 32, 140);
    t.wait("Ask anything");
    t.send("first question\r");
    reply(
        f.request("/responses"),
        200,
        answer(&"old content ".repeat(4200), 20000, 10000),
    );
    t.wait("cache: 50% · $0.15");
    t.send("second question\r");
    reply(
        f.request("/responses"),
        200,
        answer("recent answer", 30000, 0),
    );
    t.wait("cache: 20% · $0.48");
    t.send("/compact\r");
    let mut summary = f.request("/responses");
    assert!(body(&mut summary).to_string().contains("old content"));
    reply(summary, 200, answer("old summary", 10000, 0));
    let mut split = f.request("/responses");
    assert!(body(&mut split).to_string().contains("second question"));
    reply(split, 200, answer("second summary", 1000, 0));
    t.wait("Compaction cost $0.170");
    t.wait("cache: 16.4% · $0.65");
    assert!(!t.visible().contains("Est. "));
    let mut rows = vec![metrics(&t)];
    t.finish();
    let mut t = Terminal::sized(&f, &["-c"], 32, 140);
    t.wait("Compaction cost $0.170");
    t.wait("cache: 16.4% · $0.65");
    assert!(!t.visible().contains("Est. "));
    rows.push(metrics(&t));
    t.send("/usage\r");
    t.wait("10000 read / 61000 input tokens");
    t.wait("Summary cost $0.170");
    assert!(!t.visible().contains("Est. net"));
    t.send("continue\r");
    let mut req = f.request("/responses");
    assert!(body(&mut req).to_string().contains("old summary"));
    reply(req, 200, answer("continued", 5000, 0));
    t.wait("cache: 15.2% · $0.73");
    assert!(!t.visible().contains("Est. "));
    rows.push(metrics(&t));
    t.finish();
    let dir = super::runtime::session(&f);
    let id = dir.file_name().unwrap().to_str().unwrap();
    let read_meta = || -> Value {
        serde_json::from_slice(&fs::read(dir.join(".state/meta.json")).unwrap()).unwrap()
    };
    let billing = |meta: &Value| {
        assert_eq!(meta["cost_known"], true);
        vec![
            meta["input_tokens"].as_u64().unwrap(),
            meta["cached_tokens"].as_u64().unwrap(),
            (meta["cost_usd"].as_f64().unwrap() * 1_000_000.).round() as u64,
            meta["economics"]["summaries"].as_u64().unwrap(),
        ]
    };
    let continued = read_meta();
    rows.push(billing(&continued));
    let ledger = &continued["economics"];
    assert!(ledger["removed"].as_u64().unwrap() > 0);
    // Changing the model must preserve the recorded usage without another call.
    let mut change = f
        .cmd(&["-c", "--plain"])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    writeln!(change.stdin.take().unwrap(), "/model gpt-6-astra\n/quit").unwrap();
    success(change);
    let saved = read_meta();
    assert_eq!(saved["economics_scope"][1], "gpt-6-astra");
    assert_eq!(&saved["economics"], ledger);
    rows.push(billing(&saved));
    let md = success(f.cmd(&["sessions", "export", id]).spawn().unwrap());
    assert!(
        md.contains("Compaction cost $0.170")
            && md.contains("15.2% cached")
            && md.contains("$0.73")
            && !md.contains("Est. "),
        "{md}"
    );
    receipts::observe("compactionTotals.json", &rows);
}

#[test]
fn sigil_suppresses_but_does_not_revoke_shell_consent() {
    let f = grant_fixture();
    let program = concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl");
    let mut rows = vec![check_chat(&f, &["--allow-bash"], true)];
    let folder = super::runtime::session(&f);
    let id = folder.file_name().unwrap().to_str().unwrap();
    for revoke in [false, true] {
        let mut args = vec!["--resume", id, "--session-program", program];
        if revoke {
            args.push("--no-bash");
        }
        rows.push(check_chat(&f, &args, false));
        rows.push(check_chat(&f, &["--resume", id], !revoke));
    }
    let journal = fs::read_to_string(folder.join("log/journal.jsonl")).unwrap();
    assert_eq!(
        journal
            .lines()
            .filter(|line| serde_json::from_str::<Value>(line).unwrap()["type"] == "sigil_graph")
            .count(),
        2
    );
    super::receipts::observe("sigilGrants.json", &rows);
}
