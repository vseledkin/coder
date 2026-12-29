//! Distinguish launch-only terminal authority from saved native Bash grants.

// Rust guideline compliant 2026-08-12

use super::{Fixture, bash, body, receipts, reply, runtime::session, terminal::Terminal, text};
use serde_json::{Value, json};
use std::fs;

const PROGRAM: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl");
const AGENT: &[&str] = &["--terminal-program", PROGRAM, "--allow-bash"];

fn setup() -> Fixture {
    let f = Fixture::new();
    let root = f.home.path().canonicalize().unwrap();
    fs::create_dir(root.join("project")).unwrap();
    fs::write(root.join("config.json"),json!({"api_base":f.base,"auth":"none","model":"unpriced-local",
        "stream":false,"session_titles":"off","status_line":false,"project_instructions":false,
        "projects":{(root.to_str().unwrap()):"trusted",(root.join("project").to_str().unwrap()):"trusted"},
        "mid_turn_steering":false,"shell_environment_policy":{"inherit":"none"}}).to_string()).unwrap();
    f
}

fn measured(mut value: Value, cached: usize) -> Value {
    value["usage"] = json!({"input_tokens":40,"output_tokens":2,"input_tokens_details":{"cached_tokens":cached}});
    value
}

#[test]
fn admission() {
    let f = setup();
    let home = f.home.path();
    fs::write(
        home.join("other.sgl"),
        format!("{}\n", fs::read_to_string(PROGRAM).unwrap()),
    )
    .unwrap();
    let mut rows = Vec::new();
    let rejected = [
        &[][..],
        &["--plain"],
        &["-p", "ask"],
        &["-c"],
        &["--resume", "other"],
        &["--fork"],
        &["--switch-provider"],
        &["--worktree", "name"],
        &["--session-program", PROGRAM],
        &["--program", PROGRAM],
        &["--agent-program", PROGRAM],
        &["--no-bash"],
        &["acp"],
        &["--context-policy", "rolling"],
        &["--max-turns", "65537"],
        &["--provider", "anthropic"],
    ];
    let cases = rejected
        .into_iter()
        .map(|extra| [AGENT, extra].concat())
        .chain([
            vec!["--terminal-program", PROGRAM],
            vec!["--terminal-program", "other.sgl", "--allow-bash"],
        ]);
    for (i, args) in cases.enumerate() {
        let failed = if i == 0 {
            let out = f.cmd(&args).output().unwrap();
            !out.status.success()
                && String::from_utf8_lossy(&out.stderr).contains("full-screen terminal")
        } else {
            let (status, _) = Terminal::sized(&f, &args, 28, 112).wait_exit();
            !status.success()
        };
        let opened = home
            .join("sessions")
            .read_dir()
            .is_ok_and(|mut d| d.next().is_some());
        let sent = f.server.try_recv().unwrap().is_some();
        assert!(failed && !opened && !sent, "case {i}");
        assert!(!home.join("bash-grants").exists());
        rows.push([
            i,
            usize::from(failed),
            usize::from(opened),
            usize::from(sent),
        ]);
    }
    receipts::observe("sigilTtyAdmission.json", &rows);
}

fn ask(t: &mut Terminal, f: &Fixture, answer: &str, cached: usize) -> usize {
    t.send("check permission\r");
    let mut req = f.request("/responses");
    let request = body(&mut req);
    reply(req, 200, measured(text(answer), cached));
    t.wait(answer);
    t.wait_for("shortcuts", "esc to interrupt");
    let tools = request["tools"].as_array().unwrap().len();
    assert_eq!(t.visible().contains("bash on"), tools == 1);
    tools
}

#[test]
fn switch() {
    let mut rows = Vec::new();
    for (case, cmd) in ["/new", "/fork", "/resume"].into_iter().enumerate() {
        let f = setup();
        let mut native = Terminal::sized(&f, &["--allow-bash"], 30, 120);
        native.wait("bash on");
        let prior = ask(&mut native, &f, "saved native", 8);
        native.finish();
        let dir = session(&f);
        let sid = dir.file_name().unwrap().to_str().unwrap();
        let grants = f.home.path().join("bash-grants");
        let snapshots = || {
            fs::read_dir(&grants)
                .unwrap()
                .map(|file| {
                    let file = file.unwrap();
                    (file.file_name(), fs::read(file.path()).unwrap())
                })
                .collect::<Vec<_>>()
        };
        let saved = snapshots();
        assert_eq!(saved.len(), 1);
        let mut t = Terminal::sized(&f, AGENT, 30, 120);
        t.wait("bash on");
        let initial = ask(&mut t, &f, "agent answer", 8);
        assert_eq!(saved, snapshots());
        if cmd == "/resume" {
            t.send(&format!("/resume {sid}\r"));
            t.wait_for("saved native", "bash on");
        } else {
            t.send(&format!("{cmd}\r"));
            t.wait_for(
                if cmd == "/new" {
                    "New session"
                } else {
                    "Forked into"
                },
                "bash on",
            );
        }
        t.send("/tools\r");
        t.wait("Sigil sessions do not allow tools");
        t.send("!!printf blocked > proof\r");
        t.wait("Start with --allow-bash");
        let next = ask(
            &mut t,
            &f,
            "restricted answer",
            if cmd == "/resume" { 0 } else { 8 },
        );
        t.finish();
        let writes = f.home.path().join("proof").exists();
        assert!(!writes);
        let preserved = snapshots() == saved;
        assert!(preserved);
        let mut reopened = Terminal::sized(&f, &["--resume", sid], 30, 120);
        reopened.wait("bash on");
        let restored = ask(&mut reopened, &f, "native restored", 0);
        reopened.finish();
        assert_eq!([prior, initial, next, restored], [1, 1, 0, 1]);
        assert!(f.server.try_recv().unwrap().is_none());
        rows.push([
            case,
            prior,
            initial,
            next,
            usize::from(writes),
            usize::from(preserved),
            restored,
        ]);
    }
    receipts::observe("sigilTtySwitch.json", &rows);
}

#[test]
fn moved() {
    let mut rows = Vec::new();
    for connection in [false, true] {
        let f = setup();
        let root = f.home.path();
        let cwd = root.join("project");
        let moved = root.join("moved");
        let mut t = Terminal::run(f.cmd(AGENT).current_dir(&cwd), 32, 120);
        t.wait("bash on");
        t.send("check workspace\r");
        let mut req = f.request("/responses");
        let offered = body(&mut req)["tools"].as_array().unwrap().len();
        let diagnostic = if connection {
            let file = session(&f).join("config.json");
            let mut config: Value = serde_json::from_slice(&fs::read(&file).unwrap()).unwrap();
            config["connection_id"] = json!("another-fixture");
            fs::write(file, config.to_string()).unwrap();
            "Sigil terminal grant does not match this chat or connection"
        } else {
            fs::rename(&cwd, &moved).unwrap();
            fs::create_dir(&cwd).unwrap();
            "Sigil workspace grant does not match this session or directory"
        };
        reply(req, 200, measured(bash("printf wrong > model-proof"), 8));
        t.wait(diagnostic);
        t.wait_for("shortcuts", "esc to interrupt");
        t.send("!!printf wrong > manual-proof\r");
        t.wait(&format!("bash: {diagnostic}"));
        t.finish();
        let count = |name: &str| {
            [&cwd, &moved]
                .iter()
                .filter(|p| p.join(name).exists())
                .count()
        };
        let journal = fs::read_to_string(session(&f).join("log/journal.jsonl")).unwrap();
        let events: Vec<Value> = journal
            .lines()
            .map(|l| serde_json::from_str(l).unwrap())
            .collect();
        let kind = |name: &str| events.iter().filter(|e| e["type"] == name).count();
        assert!(
            events.iter().any(|e| e["type"] == "usage"
                && e["cached_tokens"] == 8
                && e["cost_known"] == false)
        );
        assert!(f.server.try_recv().unwrap().is_none());
        assert_eq!(
            kind("tool_start") + count("model-proof") + count("manual-proof"),
            0
        );
        rows.push([
            usize::from(connection),
            offered,
            kind("tool_start"),
            count("model-proof"),
            count("manual-proof"),
            kind("usage"),
            kind("sigil_graph"),
        ]);
    }
    receipts::observe("sigilTtyMoved.json", &rows);
}

#[test]
fn compact() {
    let run = |graph| {
        let f = setup();
        let mut cfg = f.read("config.json");
        cfg["context_window"] = json!(100000);
        cfg["compaction"] = json!({"enabled":false,"keep_recent_tokens":1});
        fs::write(f.home.path().join("config.json"), cfg.to_string()).unwrap();
        let mut t = Terminal::sized(
            &f,
            if graph {
                AGENT
            } else {
                &["--context-policy", "full", "--allow-bash"]
            },
            32,
            140,
        );
        t.wait("bash on");
        let mut key = None;
        let mut exchange = |summary: bool, needle: &str, response: &str, cached| {
            let mut req = f.request("/responses");
            let data = body(&mut req);
            assert_eq!(
                data["instructions"]
                    .as_str()
                    .unwrap()
                    .starts_with("You are a context summarization assistant"),
                summary
            );
            assert!(
                data["input"].to_string().contains(needle),
                "missing {needle}"
            );
            assert_eq!(
                key.get_or_insert_with(|| data["prompt_cache_key"].clone()),
                &data["prompt_cache_key"]
            );
            let tools = data["tools"].as_array().unwrap();
            if !summary {
                assert_eq!(tools[0]["name"], "bash");
            }
            reply(req, 200, measured(text(response), cached));
            tools.len()
        };
        t.send("first question\r");
        let start = exchange(
            false,
            "first question",
            &format!("{}\nold answer", "earlier text ".repeat(1200)),
            8,
        );
        t.wait("cache: 20%");
        t.wait_for("shortcuts", "esc to interrupt");
        t.send("second question\r");
        let next = exchange(false, "second question", "recent answer", 0);
        t.wait("recent answer");
        t.wait_for("shortcuts", "esc to interrupt");
        t.send("/compact\r");
        let first = exchange(true, "earlier text", "saved context", 0);
        let second = exchange(true, "second question", "recent context", 0);
        t.wait("Context compacted");
        t.send("continue\r");
        let after = exchange(false, "saved context", "context restored", 0);
        t.wait("context restored");
        t.wait_for("shortcuts", "esc to interrupt");
        t.finish();
        assert!(f.server.try_recv().unwrap().is_none());
        let journal = fs::read_to_string(session(&f).join("log/journal.jsonl")).unwrap();
        let events: Vec<Value> = journal
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        let kind = |k: &str| events.iter().filter(|e| e["type"] == k).collect::<Vec<_>>();
        let edits = kind("compaction");
        assert_eq!(edits.len(), 1);
        assert_eq!(edits[0]["reason"], "manual");
        let estimate = edits[0]["estimated_tokens_after"].as_u64().unwrap();
        let usage = kind("usage");
        for (i, e) in usage.iter().enumerate() {
            assert_eq!(e["purpose"] == "compaction", matches!(i, 2 | 3));
            assert_eq!(e["cached_tokens"], if i == 0 { 8 } else { 0 });
            assert_eq!(e["cache_measured"], true);
            assert_eq!(e["cost_known"], false);
        }
        let markers = kind("sigil_graph");
        let manual = markers
            .iter()
            .filter(|e| e["entry"] == "CompactContext" && e["status"] == "compacted")
            .count();
        (
            [
                start,
                next,
                first,
                second,
                after,
                kind("user").len(),
                usage.len(),
                edits.len(),
                markers.len(),
                manual,
            ],
            estimate,
        )
    };
    let (native, expected) = run(false);
    let (graph, estimate) = run(true);
    assert_eq!(native, [1, 1, 0, 0, 1, 3, 5, 1, 0, 0]);
    assert_eq!(graph[..8], native[..8]);
    assert_eq!(estimate, expected);
    receipts::observe("sigilTtyCompact.json", &[graph]);
}

#[test]
fn launch_window() {
    use launch::Cut::*;
    let mut rows = Vec::new();
    for cut in [Unchanged, Pending, Hook, Cancel] {
        let (native, a) = launch::sample(cut, false);
        let (sigil, b) = launch::sample(cut, true);
        assert!(native == sigil);
        assert_eq!(&a[1..15], &b[1..15]);
        assert_eq!(&a[41..], &b[41..]);
        if matches!(cut, Unchanged | Cancel) {
            assert_eq!(&a[15..38], &b[15..38]);
            assert_eq!(&a[39..41], &b[39..41]);
        }
        rows.extend([a, b]);
    }
    receipts::observe("ttyLaunch.json", &rows);
}

mod launch {
    use super::*;
    use nix::{
        errno::Errno,
        sys::{signal::kill, stat::Mode},
        unistd::{Pid, mkfifo},
    };
    use sha2::{Digest, Sha256};
    use std::{
        io::Write,
        os::unix::fs::{MetadataExt, OpenOptionsExt, PermissionsExt},
        path::{Path, PathBuf},
        process::Stdio,
        time::{Duration, Instant},
    };
    use wait_timeout::ChildExt;

    #[derive(Clone, Copy, PartialEq, Eq)]
    #[repr(u64)]
    pub(super) enum Cut {
        Unchanged,
        Pending,
        Hook,
        Cancel,
    }

    const PROMPT: &str = "check launch";
    const COMMANDS: [&str; 2] = [
        "printf a >> audit; printf first",
        "printf b >> audit; printf second",
    ];
    const IDS: [&str; 2] = ["edit", "later"];
    const MISSING: &str =
        "[harness] Interrupted before a result was recorded. Check side effects before retrying.";
    const CHANGED: &str = "Sigil terminal grant does not match this chat or connection";
    const PENDING: &str = ".state/pending.json";
    const META: &str = ".state/meta.json";

    // Both readers publish readiness *inside* the redirected group. Removing
    // the FIFO after that signal makes the next invocation pass through.
    const GIT: &str = r#"#!/bin/sh
set -e
case " $* " in
  *" ls-files --others "*)
    if test "$1" = --git-dir && test -p "$HOME/git-release"; then
      {
        printf g >> "$HOME/checkpoint"
        IFS= read -r token || exit 2
        test "$token" = go || exit 3
        printf G >> "$HOME/checkpoint"
      } < "$HOME/git-release"
    fi ;;
esac
exec /usr/bin/git "$@"
"#;
    const PRE: &str = r#"set -e
if test -p "$HOME/hook-release"; then
  {
    printf '%s\n' "$$" > "$HOME/first-pid"
    printf p >> audit
    IFS= read -r token || exit 2
    test "$token" = go || exit 3
  } < "$HOME/hook-release"
else
  printf p >> audit
fi
printf r >> audit"#;

    fn until(label: &str, ready: impl Fn() -> bool) {
        let start = Instant::now();
        while !ready() {
            assert!(
                start.elapsed() < Duration::from_secs(6),
                "missing {label} barrier"
            );
            std::thread::yield_now();
        }
    }

    // A silent writer keeps the child's read blocked. Neither endpoint is
    // inherited. On unwind, unlink before closing so a future open can't hang.
    struct Gate {
        path: PathBuf,
        _reader: fs::File,
        writer: fs::File,
    }
    impl Gate {
        fn new(path: PathBuf) -> Self {
            mkfifo(&path, Mode::S_IRUSR | Mode::S_IWUSR).unwrap();
            let reader = fs::OpenOptions::new()
                .read(true)
                .custom_flags(nix::libc::O_NONBLOCK)
                .open(&path)
                .unwrap();
            let writer = fs::OpenOptions::new()
                .write(true)
                .custom_flags(nix::libc::O_NONBLOCK)
                .open(&path)
                .unwrap();
            Self {
                path,
                _reader: reader,
                writer,
            }
        }
        fn entered(&self, marker: &Path, token: &[u8]) {
            until("reader", || {
                fs::read(marker).is_ok_and(|bytes| bytes == token)
            });
            fs::remove_file(&self.path).unwrap();
        }
        fn release(mut self) {
            self.writer.write_all(b"go\n").unwrap();
        }
    }
    impl Drop for Gate {
        fn drop(&mut self) {
            let _ = fs::remove_file(&self.path);
        }
    }

    fn configure(f: &Fixture) -> PathBuf {
        let root = f.home.path().canonicalize().unwrap();
        let bin = root.join("bin");
        fs::create_dir(&bin).unwrap();
        let shim = bin.join("git");
        fs::write(&shim, GIT).unwrap();
        fs::set_permissions(&shim, fs::Permissions::from_mode(0o700)).unwrap();
        let mut cfg = f.read("config.json");
        cfg.as_object_mut().unwrap().extend(json!({
            "provider":"openai-responses","request_max_retries":0,"stream_max_retries":0,
            "unbounded_connection_retries":false,"progress_updates":false,"next_question":false,
            "reasoning_summary":null,"shell_environment_policy":{"inherit":"none","set":{"PATH":"/usr/bin:/bin"}},
            "hooks":{"pre_bash":{"command":PRE,"timeout_s":60},"post_bash":"printf q >> audit","post_turn":"printf t >> audit"}
        }).as_object().unwrap().clone());
        fs::write(root.join("config.json"), cfg.to_string()).unwrap();
        root
    }

    fn read(dir: &Path, file: &str) -> Value {
        serde_json::from_slice(&fs::read(dir.join(file)).unwrap()).unwrap()
    }
    fn journal(dir: &Path) -> Vec<Value> {
        fs::read_to_string(dir.join("log/journal.jsonl"))
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect()
    }
    fn events<'a>(log: &'a [Value], kind: &str) -> Vec<&'a Value> {
        log.iter().filter(|e| e["type"] == kind).collect()
    }
    fn number(n: &Value) -> u64 {
        n.as_u64().unwrap()
    }
    fn identity(path: &Path) -> (u64, u64) {
        let meta = fs::symlink_metadata(path).unwrap();
        assert!(meta.is_dir());
        (meta.dev(), meta.ino())
    }

    struct Selection {
        dir: PathBuf,
        cwd: PathBuf,
        files: [(u64, u64); 2],
        provider: Value,
        original: Value,
        alternate: Value,
    }
    impl Selection {
        fn new(f: &Fixture, cwd: PathBuf) -> Self {
            let named = session(f);
            assert!(fs::symlink_metadata(&named).unwrap().is_dir());
            let dir = named.canonicalize().unwrap();
            let root = f.home.path().canonicalize().unwrap();
            assert!(dir.parent().unwrap() == root.join("sessions") && cwd == root.join("project"));
            let original = read(&dir, "config.json");
            assert!(original.get("connection_id") == Some(&Value::Null));
            assert!(
                original["provider"] == "openai-responses"
                    && original["api_base"] == f.base
                    && original["auth"] == "none"
            );
            assert!(
                original["model"] == "unpriced-local"
                    && original["workdir"] == cwd.to_str().unwrap()
            );
            let mut alternate = original.clone();
            alternate["connection_id"] = json!("other-fixture");
            let files = [identity(&dir), identity(&cwd)];
            let provider = read(&dir, META)["session_id"].clone();
            Self {
                dir,
                cwd,
                files,
                provider,
                original,
                alternate,
            }
        }
        fn id(&self) -> &str {
            self.dir.file_name().unwrap().to_str().unwrap()
        }
        fn sample(&self) -> u64 {
            assert_eq!(fs::read_dir(self.dir.parent().unwrap()).unwrap().count(), 1);
            assert!(self.files == [identity(&self.dir), identity(&self.cwd)]);
            let info = read(&self.dir, "session.json");
            assert!(info["id"] == self.id() && info["cwd"] == self.cwd.to_str().unwrap());
            assert!(read(&self.dir, META)["session_id"] == self.provider);
            let cfg = read(&self.dir, "config.json");
            if cfg == self.original {
                1
            } else {
                assert!(cfg == self.alternate);
                2
            }
        }
        fn change(&self) {
            assert_eq!(self.sample(), 1);
            let mut tmp = tempfile::NamedTempFile::new_in(&self.dir).unwrap();
            serde_json::to_writer(&mut tmp, &self.alternate).unwrap();
            tmp.as_file().sync_all().unwrap();
            assert!(tmp.persist(self.dir.join("config.json")).is_ok());
            assert_eq!(self.sample(), 2);
        }
    }

    fn calls() -> Value {
        let mut packet = measured(bash(COMMANDS[0]), 8);
        let mut next = bash(COMMANDS[1])["output"][0].take();
        next["call_id"] = json!(IDS[1]);
        packet["output"].as_array_mut().unwrap().push(next);
        packet["usage"]["input_tokens_details"]["cache_write_tokens"] = json!(0);
        packet
    }

    // Preserve the whole request for the pair comparison, except for verified
    // fixture identities and the calendar day. No provider text becomes keys.
    fn request(req: &mut tiny_http::Request, s: &Selection, posts: &mut u64) -> (Value, Value) {
        request_for(req, s, posts, PROMPT, &[])
    }

    fn request_for(
        req: &mut tiny_http::Request,
        s: &Selection,
        posts: &mut u64,
        prompt: &str,
        extra: &[Value],
    ) -> (Value, Value) {
        assert_eq!(req.method(), &tiny_http::Method::Post);
        *posts += 1;
        assert!(super::super::header(req, "Authorization").is_none());
        let mut headers = req.headers().iter().filter(|h| h.field.equiv("session_id"));
        let id = uuid::Uuid::parse_str(headers.next().unwrap().value.as_str()).unwrap();
        assert!(headers.next().is_none());
        let mut data = body(req);
        assert!(
            data["prompt_cache_key"] == id.simple().to_string()
                && data["prompt_cache_key"] == s.provider
        );
        assert!(
            data["model"] == s.original["model"]
                && data["store"] == false
                && data["stream"] == false
                && data["reasoning"].get("summary").is_none()
        );
        let mut offer = json!([{"type":"function","name":"bash","strict":false,
            "description":"Run Bash in the task directory. Returns combined output and exit status. Default timeout 120 seconds. The editable transcript is $CODER_SESSION/transcript.json.",
            "parameters":{"type":"object","additionalProperties":false,"required":["command","description"],
                "properties":{"command":{"type":"string"},"timeout_s":{"type":"integer"},
                    "description":{"type":"string","description":"Describe the action in 5–10 words in the person's language, using active voice. Do not echo the command or pipes. State destructive effects clearly, e.g. Discard all local changes."}}}}]);
        offer.as_array_mut().unwrap().extend_from_slice(extra);
        assert!(data["tools"] == offer);
        let user = data["input"][0].clone();
        let raw = user["content"][0]["text"].as_str().unwrap();
        assert!(
            data["input"]
                == json!([{"type":"message","role":"user","content":[{"type":"input_text","text":raw}]}])
        );
        assert!(read(&s.dir, "transcript.json")["items"] == data["input"]);
        let (env, rest) = raw.split_once("\ndate: ").unwrap();
        let (day, tail) = rest.split_once('\n').unwrap();
        assert!(chrono::NaiveDate::parse_from_str(day, "%Y-%m-%d").is_ok());
        assert!(tail == format!("</environment>\n</context>\n\n{prompt}"));
        let root = s.cwd.to_str().unwrap();
        assert!(env.starts_with(&format!("<context>\n<environment>\ncwd: {root}\n")));
        data["input"][0]["content"][0]["text"] = json!(format!(
            "{}\ndate: DAY\n{tail}",
            env.replace(root, "PROJECT")
        ));
        let file = s.dir.join("transcript.json");
        let path = file.to_str().unwrap();
        let instructions = data["instructions"].as_str().unwrap();
        assert!(instructions.contains(path));
        data["instructions"] = json!(instructions.replace(path, "TRANSCRIPT"));
        data["prompt_cache_key"] = json!("SESSION");
        (data, user)
    }

    fn reservation(dir: &Path, p: &Value, packet: &Value) -> bool {
        reserved_for(dir, p, packet, &IDS)
    }

    fn reserved_for(dir: &Path, p: &Value, packet: &Value, ids: &[&str]) -> bool {
        let meta = read(dir, META);
        let basis = &p["billing"];
        let mut tail = packet["output"].as_array().unwrap().clone();
        assert_eq!(tail.len(), ids.len());
        for &id in ids {
            tail.push(json!({"type":"function_call_output","call_id":id,"output":MISSING}));
        }
        p["generation"].is_u64()
            && p["generation"] == meta["generation"]
            && p["stamp"]["id"].as_str().is_some_and(|v| !v.is_empty())
            && p["tail"] == Value::Array(tail)
            && p["tool_calls"] == 0
            && p["bash_calls"] == 0
            && p["usage"] == packet["usage"]
            && basis["model"] == "unpriced-local"
            && basis["provider"] == "openai-responses"
            && basis["auth"] == "none"
            && basis.get("pricing") == Some(&Value::Null)
            && meta["model_calls"] == 0
            && meta["last_billing_id"].is_null()
            && meta["billing_receipt"].is_null()
    }

    struct Effects {
        audit: Vec<u8>,
        files: [u64; 2],
    }
    impl Effects {
        fn read(s: &Selection) -> Self {
            let path = s.cwd.join("audit");
            assert!(fs::symlink_metadata(&path).unwrap().is_file());
            let audit = fs::read(path).unwrap();
            let outputs = s.dir.join("log/outputs");
            let files = [0usize, 1].map(|i| {
                let file = outputs.join(format!("t001_c{}.txt", i + 1));
                if !file.try_exists().unwrap() {
                    return 0;
                }
                assert!(fs::symlink_metadata(&file).unwrap().is_file());
                let content = fs::read_to_string(file).unwrap();
                let header = format!("$ {}\n", COMMANDS[i]);
                if content == header {
                    1
                } else {
                    assert!(content == format!("{header}{}", ["first", "second"][i]));
                    2
                }
            });
            assert_eq!(
                fs::read_dir(outputs).unwrap().count(),
                files.iter().filter(|&&v| v != 0).count()
            );
            Self { audit, files }
        }
        fn order(&self) -> u64 {
            match self.audit.as_slice() {
                b"praqprbqt" => 1,
                b"t" => 2,
                b"prt" => 3,
                b"pt" => 4,
                _ => panic!("unexpected hook or command order"),
            }
        }
    }

    // Check the observed slots against the actual call prefix and journal.
    // A stale selection can leave a header with no reported path.
    fn slots<const N: usize>(
        dir: &Path,
        items: &[Value],
        frozen: &Value,
        log: &[Value],
    ) -> [u64; N] {
        assert!((1..=IDS.len()).contains(&N));
        let starts = events(log, "tool_start");
        let ends = events(log, "tool_end");
        assert_eq!(starts.len(), ends.len());
        assert!(starts.len() <= N);
        assert!(items[1..=N] == frozen["tail"].as_array().unwrap()[..N]);
        std::array::from_fn(|i| {
            let item = &items[1 + N + i];
            let output = item["output"].as_str().unwrap();
            assert!(
                *item == json!({"type":"function_call_output","call_id":IDS[i],"output":output})
            );
            if i >= starts.len() {
                assert!(output == MISSING);
                return 0;
            }
            let end = ends[i];
            for e in [starts[i], end] {
                assert!(e["name"] == "bash" && e["call_id"] == IDS[i]);
            }
            assert!(
                starts[i]["args"] == items[1 + i]["arguments"]
                    && end["result"] == output
                    && end["killed"] == false
            );
            if end["exit_code"] == 0 {
                let elapsed = end["duration_s"].as_f64().unwrap();
                assert!(output == format!("{}\n[exit 0, {elapsed:.1}s]", ["first", "second"][i]));
                assert!(
                    end["output"]
                        == dir
                            .join(format!("log/outputs/t001_c{}.txt", i + 1))
                            .to_str()
                            .unwrap()
                );
                return 1;
            }
            assert!(end.get("exit_code") == Some(&Value::Null) && end["output"].is_null());
            if output == format!("bash: {CHANGED}") {
                2
            } else {
                assert!(output == "bash: blocked by hook: Interrupted");
                3
            }
        })
    }

    fn reopen(f: &Fixture, s: &Selection, graph: bool) {
        reopen_with(f, s, graph, Stdio::null());
    }

    fn reopen_with(f: &Fixture, s: &Selection, graph: bool, stderr: Stdio) {
        let selector = if graph {
            ["--session-program", PROGRAM]
        } else {
            ["--context-policy", "full"]
        };
        let mut child = f
            .cmd(&selector)
            .args(["--plain", "--resume", s.id(), "--max-turns", "1"])
            .current_dir(&s.cwd)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(stderr)
            .spawn()
            .unwrap();
        let Ok(Some(exit)) = child.wait_timeout(Duration::from_secs(8)) else {
            let _ = child.kill();
            let _ = child.wait();
            panic!("tool-free reopen stalled");
        };
        assert!(exit.success());
    }

    struct Joined {
        log: Vec<Value>,
        meta: Value,
        effects: Effects,
        pending: bool,
        // The exact persisted prefix plus, only if still pending, its frozen tail.
        merged: Vec<Value>,
    }

    fn primary(
        s: &Selection,
        cut: Cut,
        graph: bool,
        frozen: &Value,
        user: &Value,
        row: &mut Vec<u64>,
    ) -> Joined {
        let dir = &s.dir;
        let effects = Effects::read(s);
        let order = effects.order();
        let log = journal(dir);
        let meta = read(dir, META);
        let pending = dir.join(PENDING).try_exists().unwrap();
        assert!(
            log.iter()
                .all(|event| event["type"] != "usage" || event.get("purpose").is_none())
        );
        let first = read(dir, "transcript.json");
        let mut merged = first["items"].as_array().unwrap().clone();
        assert!(merged[0] == *user);
        if pending {
            assert!(
                merged.len() == 1
                    && read(dir, PENDING) == *frozen
                    && meta["generation"] == frozen["generation"]
            );
            for k in [
                "turn",
                "input_tokens",
                "cached_tokens",
                "cache_write_tokens",
                "output_tokens",
            ] {
                assert!(meta[k] == 0);
            }
            merged.extend(frozen["tail"].as_array().unwrap().iter().cloned());
        }
        let outputs = slots::<2>(dir, &merged, frozen, &log);
        let starts = events(&log, "tool_start");
        let ends = events(&log, "tool_end");
        let exits = ends.iter().filter(|e| e["exit_code"].is_number()).count();
        let requests = events(&log, "model_call");
        assert!(
            requests.len() == 1
                && requests[0]["turn"] == 1
                && requests[0]["model"] == "unpriced-local"
        );
        let usage = events(&log, "usage");
        let stamp = &frozen["stamp"]["id"];
        let charged = usage.len() == 1
            && usage[0]["billing_id"] == *stamp
            && meta["last_billing_id"] == *stamp;
        assert!(meta["billing_receipt"].is_null() && meta["model_calls"] == usage.len());
        assert!(charged || (usage.is_empty() && meta["last_billing_id"].is_null()));
        let interrupts = events(&log, "interrupt");
        assert_eq!(merged.len(), 5 + interrupts.len());
        if !interrupts.is_empty() {
            assert!(
                merged[5]
                    == json!({"type":"message","role":"developer","content":[{"type":"input_text","text":"[harness] the user interrupted your previous turn."}]})
            );
        }
        let results = events(&log, "result");
        assert!(results.len() == 1 && results[0]["session"] == s.id());
        let result = results[0];
        for k in [
            "turn",
            "model_calls",
            "input_tokens",
            "cached_tokens",
            "cache_write_tokens",
            "output_tokens",
            "usage_complete",
            "cost_known",
        ] {
            assert!(result["usage"][k] == meta[k]);
        }
        let (status, summary) = match result["status"].as_str().unwrap() {
            "stopped_max_turns" => (1, "Reached --max-turns 1 without a final answer"),
            "error" => (2, CHANGED),
            "interrupted" => (3, "Interrupted"),
            _ => panic!("unexpected primary status"),
        };
        assert!(result["summary"] == summary);
        if status == 3 {
            assert!(meta["status"] == "idle" && meta["finish_summary"].is_null());
        } else {
            assert!(meta["status"] == result["status"] && meta["finish_summary"] == summary);
        }
        let markers = events(&log, "sigil_graph");
        assert_eq!(markers.len(), usize::from(graph));
        let marker = if let Some(e) = markers.first() {
            let revision: String = Sha256::digest(fs::read(PROGRAM).unwrap())
                .iter()
                .map(|byte| format!("{byte:02x}"))
                .collect();
            assert!(
                e.get("entry").is_none() && e["turn"] == meta["turn"] && e["revision"] == revision
            );
            match e["exit"].as_str().unwrap() {
                "TurnLimit" => 1,
                "LoopbackFailure" => 2,
                _ => panic!("unexpected graph exit"),
            }
        } else {
            0
        };
        let mut expected = vec!["session", "user", "model_call"];
        for _ in &starts {
            expected.extend(["tool_start", "tool_end"]);
        }
        if charged {
            expected.push("usage");
        }
        if graph {
            expected.push("sigil_graph");
        }
        if status == 3 {
            expected.push("interrupt");
        }
        expected.push("result");
        assert!(log.iter().map(|e| e["type"].as_str().unwrap()).eq(expected));
        assert!(log[0]["id"] == s.id() && log[0]["resumed"] == false && log[1]["text"] == PROMPT);
        let messages = read(dir, "messages.json");
        assert!(messages.as_array().unwrap().len() == 1 && messages[0]["text"] == PROMPT);
        assert!(meta["tool_calls"] == ends.len() && meta["bash_calls"] == exits);
        assert_eq!(charged, !pending);
        // Assert the causal distinction only after reading the actual markers.
        let required = match (cut, graph) {
            (Cut::Cancel, _) => 4,
            (Cut::Pending, true) => 2,
            (Cut::Hook, true) => 3,
            _ => 1,
        };
        assert_eq!(order, required);
        let (files, codes, stop) = match order {
            1 => ([2, 2], [1, 1], 1),
            2 => ([0, 0], [0, 0], 2),
            3 => ([1, 0], [2, 2], 1),
            4 => ([0, 0], [3, 0], 3),
            _ => unreachable!(),
        };
        assert_eq!((effects.files, outputs, status), (files, codes, stop));
        assert_eq!(pending, order == 2);
        assert_eq!(
            marker,
            if graph {
                if status == 1 { 1 } else { 2 }
            } else {
                0
            }
        );
        row.extend(
            b"prabqt"
                .iter()
                .map(|b| effects.audit.iter().filter(|c| *c == b).count() as u64),
        );
        row.extend([
            order,
            effects.files[0],
            effects.files[1],
            outputs[0],
            outputs[1],
            starts.len() as u64,
            ends.len() as u64,
            exits as u64,
            number(&meta["tool_calls"]),
            number(&meta["bash_calls"]),
            requests.len() as u64,
            number(&meta["model_calls"]),
            usage.len() as u64,
            charged.into(),
            pending.into(),
            interrupts.len() as u64,
            status,
            marker,
        ]);
        assert_eq!(row.len(), 39);
        Joined {
            log,
            meta,
            effects,
            pending,
            merged,
        }
    }

    fn recovery(
        f: &Fixture,
        s: &Selection,
        graph: bool,
        frozen: &Value,
        before: Joined,
        row: &mut Vec<u64>,
    ) {
        let Joined {
            log,
            meta,
            effects,
            pending,
            merged,
        } = before;
        let dir = &s.dir;
        let joined = s.sample();
        let stamp = &frozen["stamp"]["id"];
        // Reopen even the already posted controls: the same pending stamp must
        // settle exactly once in total, without ever replaying either command.
        reopen(f, s, graph);
        let after = journal(dir);
        assert!(after.starts_with(&log));
        let added = &after[log.len()..];
        let recovered = events(added, "recovery").len();
        let late = events(added, "usage").len();
        assert!(added[0]["resumed"] == true && added[0]["id"] == s.id());
        let kinds = if pending {
            vec!["session", "usage", "recovery"]
        } else {
            vec!["session"]
        };
        let exact_suffix = added.iter().map(|e| e["type"].as_str().unwrap()).eq(kinds);
        assert!(exact_suffix);
        if pending {
            assert!(added[2]["reason"] == "interrupted tool call");
        }
        let final_meta = read(dir, META);
        let debits = events(&after, "usage");
        assert_eq!(debits.len(), 1);
        let debit = debits[0];
        let same = debit["billing_id"] == *stamp && final_meta["last_billing_id"] == *stamp;
        assert!(same && final_meta["billing_receipt"].is_null());
        assert!(
            debit.get("purpose").is_none()
                && debit["request_model"] == debit["model"]
                && debit["model"] == frozen["billing"]["model"]
                && debit["auth"] == frozen["billing"]["auth"]
                && debit["turn"] == 1
        );
        assert!(
            debit.get("provider_cost_usd").is_none()
                && debit.get("cost_usd") == Some(&Value::Null)
                && debit["cost_known"] == false
        );
        assert!(debit["cache_measured"] == true && debit["usage_complete"] == true);
        let u = &frozen["usage"];
        let tokens = [
            number(&debit["input_tokens"]),
            number(&debit["cached_tokens"]),
            number(&debit["cache_write_tokens"]),
            number(&debit["output_tokens"]),
        ];
        assert_eq!(
            tokens,
            [
                number(&u["input_tokens"]),
                number(&u["input_tokens_details"]["cached_tokens"]),
                number(&u["input_tokens_details"]["cache_write_tokens"]),
                number(&u["output_tokens"])
            ]
        );
        for field in [
            "input_tokens",
            "cached_tokens",
            "cache_write_tokens",
            "output_tokens",
            "cost_known",
            "usage_complete",
        ] {
            assert!(debit[field] == final_meta[field] && (pending || debit[field] == meta[field]));
        }
        let final_files = Effects::read(s);
        let pending_end = dir.join(PENDING).try_exists().unwrap();
        let no_replay = exact_suffix
            && after.starts_with(&log)
            && read(dir, "transcript.json")["items"] == Value::Array(merged)
            && effects.audit == final_files.audit
            && effects.files == final_files.files
            && final_meta["model_calls"] == 1
            && final_meta["tool_calls"] == meta["tool_calls"]
            && final_meta["bash_calls"] == meta["bash_calls"]
            && f.server.try_recv().unwrap().is_none();
        assert!(no_replay && !pending_end && s.sample() == joined);
        row.extend([
            recovered as u64,
            late as u64,
            debits.len() as u64,
            u64::from(same),
        ]);
        row.extend(tokens);
        row.extend([
            u64::from(debit["cache_measured"].as_bool().unwrap()),
            u64::from(debit["usage_complete"].as_bool().unwrap()),
            u64::from(debit["cost_known"].as_bool().unwrap()),
            pending_end.into(),
            no_replay.into(),
        ]);
        assert_eq!(row.len(), 52);
    }

    pub(super) fn sample(cut: Cut, graph: bool) -> (Value, Vec<u64>) {
        let f = setup();
        let root = configure(&f);
        let cwd = root.join("project");
        let checkpoint = root.join("checkpoint");
        let audit = cwd.join("audit");
        assert!(!audit.try_exists().unwrap());
        let git = Gate::new(root.join("git-release"));
        let mut hook = (cut != Cut::Pending).then(|| Gate::new(root.join("hook-release")));
        let args = if graph {
            AGENT
        } else {
            &["--context-policy", "full", "--allow-bash"]
        };
        let mut cmd = f.cmd(args);
        cmd.current_dir(&cwd).args(["--max-turns", "1"]).env(
            "PATH",
            std::env::join_paths([
                root.join("bin"),
                PathBuf::from("/usr/bin"),
                PathBuf::from("/bin"),
            ])
            .unwrap(),
        );
        // The CLI and its checkpoint worker alone see the private wrapper.
        let mut t = Terminal::run(&mut cmd, 32, 120);
        // Release the parent’s slave descriptors before waiting for PTY EOF.
        drop(cmd);
        t.wait("Ask anything");
        t.wait("bash on");
        t.send(&format!("{PROMPT}\r"));
        let mut req = f.request("/responses");
        t.wait_for("enter queues a message", "? for shortcuts");
        let s = Selection::new(&f, cwd);
        let initial = s.sample();
        assert_eq!(initial, 1);
        let mut posts = 0;
        let (wire, user) = request(&mut req, &s, &mut posts);
        let offered = wire["tools"].as_array().unwrap().len() as u64;
        git.entered(&checkpoint, b"g");
        // Reserve persists the entire batch before it joins the Git worker.
        let pending = s.dir.join(PENDING);
        assert!(!pending.try_exists().unwrap());
        let packet = calls();
        reply(req, 200, packet.clone());
        until("pending", || pending.is_file());
        let frozen = read(&s.dir, PENDING);
        let reserved = reservation(&s.dir, &frozen, &packet);
        let held = journal(&s.dir);
        let starts = events(&held, "tool_start").len();
        let postings = events(&held, "usage").len();
        let output_count = || fs::read_dir(s.dir.join("log/outputs")).unwrap().count();
        assert!(
            reserved && starts + postings + output_count() == 0 && !audit.try_exists().unwrap()
        );
        assert!(held.iter().map(|e| e["type"].as_str().unwrap()).eq([
            "session",
            "user",
            "model_call"
        ]));
        if cut == Cut::Pending {
            s.change();
        }
        let checkpoint_selection = s.sample();
        assert_eq!(
            checkpoint_selection,
            if cut == Cut::Pending { 2 } else { 1 }
        );
        assert!(fs::read(&checkpoint).unwrap() == b"g" && read(&s.dir, PENDING) == frozen);
        git.release();
        // A second hold crosses the pre-hook but not the final launch check.
        let mut hook_selection = 0;
        let mut hook_starts = 0;
        let mut hook_frozen = false;
        let mut pid = None;
        if let Some(gate) = hook.as_ref() {
            gate.entered(&audit, b"p");
            let raw = fs::read_to_string(root.join("first-pid")).unwrap();
            let live = Pid::from_raw(raw.trim().parse().unwrap());
            assert!(live.as_raw() > 1 && kill(live, None).is_ok());
            pid = Some(live);
            let log = journal(&s.dir);
            hook_starts = events(&log, "tool_start").len();
            hook_frozen = read(&s.dir, PENDING) == frozen;
            assert!(
                log.starts_with(&held)
                    && log.len() == held.len() + 1
                    && hook_starts == 1
                    && hook_frozen
            );
            assert!(output_count() == 0 && reservation(&s.dir, &frozen, &packet));
            if cut == Cut::Hook {
                s.change();
            }
            hook_selection = s.sample();
            assert_eq!(hook_selection, if cut == Cut::Hook { 2 } else { 1 });
            if cut == Cut::Cancel {
                // A silent writer stays alive through join: cancellation, not EOF,
                // has to terminate this pre-hook before any command can spawn.
                t.send("\x1b");
            } else {
                hook.take().unwrap().release();
            }
        }
        t.wait_for("? for shortcuts", "esc to interrupt");
        t.finish();
        let reaped = pid.is_some_and(|p| kill(p, None) == Err(Errno::ESRCH));
        assert_eq!(reaped, cut != Cut::Pending);
        drop(hook);
        assert!(f.server.try_recv().unwrap().is_none());
        let released = fs::read(checkpoint).unwrap() == b"gG";
        assert!(released);
        let joined = s.sample();
        assert_eq!(
            joined,
            if hook_selection == 0 {
                checkpoint_selection
            } else {
                hook_selection
            }
        );
        let mut row: Vec<u64> = vec![
            graph.into(),
            cut as u64,
            posts,
            offered,
            initial,
            checkpoint_selection,
            hook_selection,
            joined,
            released.into(),
            reserved.into(),
            starts as u64,
            postings as u64,
            hook_starts as u64,
            hook_frozen.into(),
            reaped.into(),
        ];
        let before = primary(&s, cut, graph, &frozen, &user, &mut row);
        recovery(&f, &s, graph, &frozen, before, &mut row);
        (wire, row)
    }

    // One goal call. Observe the reservation before Perform and again inside
    // pre_bash, after the first shell check but before the last launch check.
    pub(super) fn goal_sample(late: bool) -> (Value, [u64; 53]) {
        run_goal(late, None).unwrap()
    }

    pub(super) fn park_sample() -> Vec<Vec<u64>> {
        let mut park = Park::default();
        assert!(run_goal(false, Some(&mut park)).is_none());
        park.rows
    }

    fn run_goal(late: bool, mut park: Option<&mut Park>) -> Option<(Value, [u64; 53])> {
        let f = setup();
        let root = configure(&f);
        let cwd = root.join("project");
        let audit = cwd.join("audit");
        let checkpoint = root.join("checkpoint");
        let git = Gate::new(root.join("git-release"));
        let hook = park.is_none().then(|| Gate::new(root.join("hook-release")));
        let path = std::env::join_paths([
            root.join("bin"),
            PathBuf::from("/usr/bin"),
            PathBuf::from("/bin"),
        ])
        .unwrap();
        let mut t = Terminal::run(
            f.cmd(AGENT)
                .current_dir(&cwd)
                .args(["--context-policy", "full", "--max-turns", "1"])
                .env("PATH", path),
            32,
            120,
        );
        t.wait("Ask anything");
        t.wait("bash on");
        // Welcome and status can precede idle(). This local-only rejection
        // arms an error receipt without recording a turn. Receipt follows unlock.
        assert!(!cwd.join("absent.png").try_exists().unwrap());
        t.send("probe @absent.png now\r");
        t.wait("Cannot attach absent.png");
        t.wait("× Stopped");
        t.wait("? for shortcuts");
        let chat = session(&f).canonicalize().unwrap();
        let original_dir = identity(&chat);
        let empty = read(&chat, META);
        let opening = journal(&chat);
        assert!(
            opening.len() == 1
                && opening[0]["type"] == "session"
                && opening[0]["resumed"] == false
                && empty["thread_goal"].is_null()
                && empty["model_calls"] == 0
                && read(&chat, "transcript.json")["items"] == json!([])
        );
        assert!(
            ["task.md", "messages.json", PENDING]
                .iter()
                .all(|name| !chat.join(name).try_exists().unwrap())
                && !checkpoint.try_exists().unwrap()
                && !audit.try_exists().unwrap()
                && f.server.try_recv().unwrap().is_none()
        );

        // A separate open, never a clone or a new lock file. Keep the pin,
        // not the lock. Exactly one nonblocking attempt at each fenced cut.
        let named = chat.join(".state/session.lock");
        let pin = fs::OpenOptions::new()
            .read(true)
            .custom_flags(nix::libc::O_NOFOLLOW | nix::libc::O_NONBLOCK)
            .open(&named)
            .unwrap();
        let file = pin.metadata().unwrap();
        assert!(file.is_file());
        let sample_lock = || -> u64 {
            let check = || {
                let m = fs::symlink_metadata(&named).unwrap();
                assert!(
                    identity(&chat) == original_dir
                        && m.is_file()
                        && (m.dev(), m.ino()) == (file.dev(), file.ino())
                );
            };
            check();
            let code = match pin.try_lock() {
                Ok(()) => {
                    pin.unlock().unwrap();
                    1
                }
                Err(fs::TryLockError::WouldBlock) => 2,
                Err(fs::TryLockError::Error(_)) => panic!("session lock probe failed"),
            };
            check();
            code
        };
        let idle_lock = sample_lock();
        assert_eq!(idle_lock, 1);

        t.send(&format!("/goal --budget 35 {PROMPT}\r"));
        let mut req = f.request("/responses");
        let ruler = format!("── Goal · active · {PROMPT} ─");
        t.wait(&ruler);
        t.wait_for("enter queues a message", "? for shortcuts");
        let mut s = Selection::new(&f, cwd);
        if let Some(r) = park.as_deref_mut().and_then(|p| p.refusal.as_mut()) {
            r.bind(&f, &mut s, &mut t);
        }
        assert!(s.dir == chat && s.files[0] == original_dir && s.provider == empty["session_id"]);
        let dir = &s.dir;
        let initial = s.sample();
        let info = read(dir, "session.json");
        let bound = info["agent"] == true
            && info["interactive"] == true
            && s.original["context_policy"] == "full"
            && s.original["max_turns"] == 1
            && !root.join("bash-grants").try_exists().unwrap();
        let first = read(dir, META);
        let goal = &first["thread_goal"];
        let active = t.visible().contains(&ruler)
            && goal["objective"] == PROMPT
            && goal["status"] == "active"
            && goal["token_budget"] == 35
            && goal["tokens_used"] == 0
            && goal["estimated"] == false;
        assert!(bound && initial == 1 && active);
        let extra = [
            json!({"type":"function","name":"get_goal","description":"Read the user's session objective, status, elapsed time, usage and remaining token budget.","strict":false,
                "parameters":{"type":"object","properties":{},"required":[],"additionalProperties":false}}),
            json!({"type":"function","name":"update_goal","description":"End goal work. First tell the user the result. Complete only after verifying the entire objective. Blocked requires the same blocker on three consecutive goal turns and no safe progress possible. Pause only if the user explicitly asks. Never stop merely because the task is difficult.","strict":false,
                "parameters":{"type":"object","properties":{"status":{"type":"string","enum":["complete","blocked","paused"]}},"required":["status"],"additionalProperties":false}}),
        ];
        let expanded = format!(
            "Pursue this session goal: {PROMPT}\n\nKeep the full objective intact. Verify each requirement against current evidence before calling update_goal with status complete. Report concrete progress; unfinished work continues automatically. Use get_goal after compaction. Only use blocked after the same unavoidable blocker persists for three consecutive goal turns. Explain the outcome before updating status. Token budget: 35; remaining: 35."
        );
        let mut posts = 0;
        let (wire, user) = request_for(&mut req, &s, &mut posts, &expanded, &extra);
        let tools = wire["tools"].as_array().unwrap();
        let [bash_at, get_at, update_at] = ["bash", "get_goal", "update_goal"].map(|name| {
            tools
                .iter()
                .position(|v| v["name"] == name)
                .map_or(0, |i| i as u64 + 1)
        });
        assert_eq!((tools.len(), bash_at, get_at, update_at), (3, 1, 2, 3));
        let prompt = read(dir, "messages.json")[0]["text"] == expanded
            && fs::read_to_string(dir.join("task.md"))
                .unwrap()
                .strip_suffix('\n')
                == user["content"][0]["text"].as_str();
        assert!(prompt && posts == 1);

        git.entered(&checkpoint, b"g");
        let pending = dir.join(PENDING);
        assert!(!pending.try_exists().unwrap());
        let post_lock = sample_lock();
        assert_eq!(post_lock, 2);
        let mut packet = measured(bash(COMMANDS[0]), 8);
        packet["usage"]["input_tokens_details"]["cache_write_tokens"] = json!(0);
        if let Some(p) = park.as_deref_mut() {
            if let Some(r) = &mut p.refusal {
                r.wire = wire.clone();
                let [input, cached, writes, output] = r.split;
                packet["usage"] = json!({"input_tokens":input,"output_tokens":output,
                    "input_tokens_details":{"cached_tokens":cached,"cache_write_tokens":writes}});
            }
            p.offer = [
                idle_lock,
                posts,
                tools.len() as u64,
                bash_at,
                get_at,
                update_at,
            ];
            p.generation = number(&first["generation"]);
            p.user = user.clone();
            p.record(&f, &s, post_lock);
        }
        // The hook controls need a spare token. Perform checks the saved
        // grant before even the goal-stopping test inside tool dispatch.
        reply(req, 200, packet.clone());
        until("goal reservation", || pending.is_file());
        let frozen = read(dir, PENDING);
        let tail = frozen["tail"].as_array().unwrap();
        let calls = tail.iter().filter(|v| v["type"] == "function_call").count();
        let stamp = &frozen["stamp"]["id"];
        let reserved = reserved_for(dir, &frozen, &packet, &IDS[..1])
            && frozen["generation"] == first["generation"];
        let uncharged = || {
            read(dir, META)["thread_goal"] == *goal
                && reserved_for(dir, &frozen, &packet, &IDS[..1])
        };
        let no_output = || {
            fs::read_dir(dir.join("log/outputs"))
                .unwrap()
                .next()
                .is_none()
        };
        let held = journal(dir);
        let early = events(&held, "tool_start").len();
        let prior = events(&held, "usage").len();
        let mut live = uncharged();
        assert!(
            live && reserved
                && calls == 1
                && early + prior == 0
                && held.len() == 3
                && !audit.try_exists().unwrap()
                && no_output()
                && s.sample() == initial
        );
        let checkpoint_lock = sample_lock();
        assert_eq!(checkpoint_lock, 2);
        if let Some(p) = park {
            // The pending image owns the usage before the checkpoint join
            // returns. Fail Perform's grant check, not the later shell check.
            p.frozen = frozen.clone();
            p.record(&f, &s, checkpoint_lock);
            s.change();
            p.record(&f, &s, sample_lock());
            git.release();
            t.wait(&format!("/goal failed, {CHANGED}"));
            if let Some(r) = &mut p.refusal {
                r.settled(&mut t);
            } else {
                t.wait_for(
                    &format!("── Goal · paused · {PROMPT} ─"),
                    "esc to interrupt",
                );
                t.wait_for("? for shortcuts", "enter queues a message");
            }
            p.record(&f, &s, sample_lock());
            t.send("z");
            t.wait("› z");
            t.send("\x15");
            t.wait_for("Ask anything", "› z");
            t.finish();
            p.record(&f, &s, sample_lock());
            for _ in 0..2 {
                if let Some(r) = &mut p.refusal {
                    r.passive(&f, &s);
                } else {
                    reopen(&f, &s, true);
                }
                p.record(&f, &s, sample_lock());
            }
            return None;
        }
        let hook = hook.unwrap();
        git.release();
        hook.entered(&audit, b"p");
        let passed = fs::read(&checkpoint).unwrap() == b"gG";
        let log = journal(dir);
        let starts = events(&log, "tool_start");
        let entered = log.starts_with(&held)
            && log.len() == 4
            && starts.len() == 1
            && no_output()
            && read(dir, PENDING) == frozen;
        assert!(passed && entered && uncharged() && s.sample() == initial);
        let start = starts[0];
        assert!(
            start["name"] == "bash"
                && start["call_id"] == tail[0]["call_id"]
                && start["args"] == tail[0]["arguments"]
        );
        if late {
            s.change();
        }
        let selected = s.sample();
        let stable = journal(dir) == log
            && read(dir, PENDING) == frozen
            && fs::read(&audit).unwrap() == b"p"
            && no_output();
        live &= uncharged();
        assert!(stable && live && selected == 1 + u64::from(late));
        let hook_lock = sample_lock();
        assert_eq!(hook_lock, 2);
        hook.release();
        t.wait_for(
            &format!("── Goal · paused · {PROMPT} ─"),
            "esc to interrupt",
        );
        // The earlier Stopped can still be in scrollback. Require the
        // return from the positively observed busy footer while still live.
        t.wait_for("? for shortcuts", "enter queues a message");
        let return_lock = sample_lock();
        assert_eq!(return_lock, 1);
        t.send("z");
        t.wait("› z");
        t.send("\x15");
        t.wait_for("Ask anything", "› z");
        t.finish();

        let joined = s.sample();
        let effects = Effects::read(&s);
        let count = |token: u8| effects.audit.iter().filter(|&&b| b == token).count() as u64;
        let all = journal(dir);
        let audit: &[u8] = if late { b"prt" } else { b"praqt" };
        let kinds = "session user model_call tool_start tool_end usage sigil_graph result";
        let ordered = all.starts_with(&log)
            && effects.audit == audit
            && all
                .iter()
                .map(|e| e["type"].as_str().unwrap())
                .eq(kinds.split_ascii_whitespace());
        assert!(
            ordered
                && joined == selected
                && all[0]["resumed"] == false
                && all[0]["id"] == s.id()
                && all[1]["text"] == expanded
                && all[2]["model"] == wire["model"]
                && all[2]["turn"] == 1
        );
        let ends = events(&all, "tool_end");
        let exits = ends.iter().filter(|e| e["exit_code"].is_number()).count();
        let saved = read(dir, "transcript.json");
        let items = saved["items"].as_array().unwrap();
        let [slot] = slots::<1>(dir, items, &frozen, &all);
        assert_eq!(
            (slot, effects.files),
            if late { (2, [1, 0]) } else { (1, [2, 0]) }
        );
        let history = items.len() == 3
            && items[0] == user
            && items[1] == tail[0]
            && items[2]["output"] == ends[0]["result"];
        let meta = read(dir, META);
        let usage = events(&all, "usage");
        let debit = usage[0];
        let linked = usage.len() == 1
            && debit.get("purpose").is_none()
            && debit["billing_id"] == *stamp
            && meta["last_billing_id"] == *stamp
            && meta["billing_receipt"].is_null();
        let open = pending.try_exists().unwrap();
        assert!(
            history
                && linked
                && !open
                && meta["model_calls"] == 1
                && meta["tool_calls"] == ends.len()
                && meta["bash_calls"] == exits
        );
        let [input, cached, writes, output] = [
            "input_tokens",
            "cached_tokens",
            "cache_write_tokens",
            "output_tokens",
        ]
        .map(|key| {
            assert!(debit[key] == meta[key] && all[7]["usage"][key] == meta[key]);
            number(&meta[key])
        });
        assert_eq!([input, cached, writes, output], [40, 8, 0, 2]);
        assert!(
            debit["cache_measured"] == true
                && debit["usage_complete"] == true
                && meta["usage_complete"] == true
        );
        let marker = &all[6];
        let result = &all[7];
        let revision: String = Sha256::digest(fs::read(PROGRAM).unwrap())
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        assert!(
            marker["revision"] == revision
                && marker["turn"] == meta["turn"]
                && result["session"] == s.id()
                && result["status"] == meta["status"]
                && result["summary"] == meta["finish_summary"]
        );
        let parked = &meta["thread_goal"];
        let code =
            |v: &Value, labels: &[&str]| labels.iter().position(|&s| v == s).unwrap() as u64 + 1;
        let status = code(&result["status"], &["stopped_max_turns", "error", "done"]);
        let graph = code(
            &marker["exit"],
            &["TurnLimit", "LoopbackFailure", "success"],
        );
        let state = code(
            &parked["status"],
            &["paused", "budget_limited", "usage_limited", "active"],
        );
        let used = number(&parked["tokens_used"]);
        let estimated = parked["estimated"].as_bool().unwrap();
        assert_eq!((status, graph, state), (1, 1, 1));
        assert!(
            result["summary"] == "Reached --max-turns 1 without a final answer"
                && parked["objective"] == goal["objective"]
                && parked["token_budget"] == goal["token_budget"]
                && used == input - cached + output
                && !estimated
        );
        let requests = events(&all, "model_call").len();
        let quiet = requests == 1
            && ends.len() == 1
            && count(b'a') == exits as u64
            && f.server.try_recv().unwrap().is_none();
        assert!(quiet);
        let row = [
            late.into(),
            bound.into(),
            initial,
            posts,
            tools.len() as u64,
            bash_at,
            get_at,
            update_at,
            active.into(),
            prompt.into(),
            calls as u64,
            passed.into(),
            reserved.into(),
            early as u64,
            prior as u64,
            entered.into(),
            starts.len() as u64,
            stable.into(),
            live.into(),
            selected,
            count(b'r'),
            count(b'a'),
            count(b'q'),
            count(b't'),
            effects.files[0],
            ends.len() as u64,
            slot,
            exits as u64,
            number(&meta["tool_calls"]),
            number(&meta["bash_calls"]),
            ordered.into(),
            requests as u64,
            number(&meta["model_calls"]),
            usage.len() as u64,
            linked.into(),
            open.into(),
            input,
            cached,
            writes,
            output,
            status,
            graph,
            state,
            used,
            estimated.into(),
            history.into(),
            joined,
            quiet.into(),
            idle_lock,
            post_lock,
            checkpoint_lock,
            hook_lock,
            return_lock,
        ];
        Some((wire, row))
    }

    #[derive(Default)]
    struct Park {
        refusal: Option<Refusal>,
        offer: [u64; 6],
        generation: u64,
        user: Value,
        frozen: Value,
        log: Vec<Value>,
        meta: Value,
        rows: Vec<Vec<u64>>,
    }

    impl Park {
        // The usage row is not a new model request. Check the old billing
        // identity, original route and actual measured split before linking it.
        fn linked(&self, usage: &[&Value], meta: &Value) -> bool {
            if let Some(e) = usage.first() {
                let origin = &self.frozen["billing"];
                assert!(
                    usage.len() == 1
                        && e.get("purpose").is_none()
                        && e["request_model"] == origin["model"]
                        && e["model"] == origin["model"]
                        && e["auth"] == origin["auth"]
                        && e["turn"] == 1
                );
                assert!(
                    e["cache_measured"] == true
                        && e["usage_complete"] == true
                        && e["cost_known"] == false
                        && e.get("cost_usd") == Some(&Value::Null)
                        && e.get("provider_cost_usd").is_none()
                );
                for key in [
                    "input_tokens",
                    "cached_tokens",
                    "cache_write_tokens",
                    "output_tokens",
                    "cost_known",
                    "usage_complete",
                ] {
                    assert!(e[key] == meta[key]);
                }
                e["billing_id"] == self.frozen["stamp"]["id"]
                    && e["billing_id"] == meta["last_billing_id"]
            } else {
                assert!(meta["last_billing_id"].is_null());
                false
            }
        }

        // Read each cut independently. Only the frozen check at reservation
        // establishes the call/billing image; later cuts must not replace it.
        fn record(&mut self, f: &Fixture, s: &Selection, lock: u64) {
            let cut = self.rows.len();
            let dir = &s.dir;
            let root = f.home.path();
            let selection = s.sample();
            let checkpoint = match fs::read(root.join("checkpoint")).unwrap().as_slice() {
                b"g" => 1,
                b"gG" => 2,
                _ => panic!("unexpected checkpoint order"),
            };
            let log = journal(dir);
            let meta = read(dir, META);
            assert!(!dir.join(".state/checkpoint.json").try_exists().unwrap());
            assert!(!root.join("bash-grants").try_exists().unwrap());
            let pending = dir.join(PENDING).try_exists().unwrap();
            let reserved = pending
                && read(dir, PENDING) == self.frozen
                && self.frozen["generation"] == meta["generation"];
            let generation = number(&meta["generation"])
                .checked_sub(self.generation)
                .unwrap();
            let count = |name: &str| events(&log, name).len() as u64;
            let suffix = log
                .strip_prefix(self.log.as_slice())
                .expect("changed journal prefix");
            let order = match cut {
                0 => "session user model_call",
                1 | 2 | 4 => "",
                3 => "usage sigil_graph result",
                5 | 6 => "session",
                _ => unreachable!(),
            };
            let ordered = suffix
                .iter()
                .map(|e| e["type"].as_str().unwrap())
                .eq(order.split_ascii_whitespace());
            let messages = read(dir, "messages.json");
            let command = format!("/goal --budget 35 {PROMPT}");
            assert!(
                ordered
                    && messages.as_array().unwrap().len() == 1
                    && messages[0]["recall_text"] == command
                    && log[1]["recall_text"] == command
                    && log[1]["text"] == messages[0]["text"]
                    && log[1]["steered"] == false
                    && log[1]["queued"] == false
                    && log[2]["model"] == s.original["model"]
                    && log[2]["turn"] == 1
            );
            let sessions = events(&log, "session");
            let resumes = sessions.iter().filter(|e| e["resumed"] == true).count();
            assert!(
                sessions
                    .iter()
                    .enumerate()
                    .all(|(i, e)| e["id"] == s.id() && e["resumed"] == (i != 0))
            );
            let code = |v: &Value, names: &[&str]| {
                names.iter().position(|&name| v == name).unwrap() as u64 + 1
            };
            let status = code(
                &meta["status"],
                &["running", "error", "idle", "ready", "done"],
            );
            let goal = &meta["thread_goal"];
            let state = code(
                &goal["status"],
                &[
                    "active",
                    "paused",
                    "budget_limited",
                    "usage_limited",
                    "complete",
                    "blocked",
                ],
            );
            let budget = number(&goal["token_budget"]);
            let used = number(&goal["tokens_used"]);
            let estimated = goal["estimated"].as_bool().unwrap();
            let same_goal = cut > 0 && self.meta["thread_goal"] == *goal;
            let graph = events(&log, "sigil_graph").first().map_or(0, |e| {
                let revision: String = Sha256::digest(fs::read(PROGRAM).unwrap())
                    .iter()
                    .map(|b| format!("{b:02x}"))
                    .collect();
                assert!(e["revision"] == revision && e["turn"] == 1 && e.get("entry").is_none());
                code(&e["exit"], &["LoopbackFailure", "TurnLimit", "success"])
            });
            let failure = events(&log, "result").first().is_some_and(|e| {
                e["session"] == s.id()
                    && e["status"] == "error"
                    && e["summary"] == CHANGED
                    && e["model"] == s.original["model"]
                    && [
                        "turn",
                        "model_calls",
                        "input_tokens",
                        "cached_tokens",
                        "cache_write_tokens",
                        "output_tokens",
                    ]
                    .iter()
                    .all(|&k| e["usage"][k] == meta[k])
                    && e["usage"]["usage_complete"] == true
                    && e["usage"]["cost_known"] == false
            });
            let usage = events(&log, "usage");
            let linked = self.linked(&usage, &meta);
            let receipt = !meta["billing_receipt"].is_null();
            let [turn, calls, tools, bash, input, cached, writes, output] = [
                "turn",
                "model_calls",
                "tool_calls",
                "bash_calls",
                "input_tokens",
                "cached_tokens",
                "cache_write_tokens",
                "output_tokens",
            ]
            .map(|k| number(&meta[k]));
            let complete = meta["usage_complete"].as_bool().unwrap();
            let known = meta["cost_known"].as_bool().unwrap();
            let same_lifetime = cut > 0
                && [
                    "turn",
                    "model_calls",
                    "tool_calls",
                    "bash_calls",
                    "input_tokens",
                    "cached_tokens",
                    "cache_write_tokens",
                    "output_tokens",
                    "usage_complete",
                    "cost_known",
                    "cost_usd",
                    "reasoning_tokens",
                    "cost_limit_extra_usd",
                    "economics_version",
                    "economics",
                    "economics_scope",
                    "economics_checksum",
                    "last_billing_id",
                    "billing_receipt",
                ]
                .iter()
                .all(|&k| self.meta.get(k) == meta.get(k));
            let saved = read(dir, "transcript.json");
            let items = saved["items"].as_array().unwrap();
            let tail = &self.frozen["tail"];
            let call = items.get(1).is_some_and(|v| *v == tail[0]);
            let missing = items.get(2).is_some_and(|v| *v == tail[1]);
            let path = s.cwd.join("audit");
            let (audit, launch) = if path.try_exists().unwrap() {
                assert!(fs::symlink_metadata(&path).unwrap().is_file());
                let bytes = fs::read(path).unwrap();
                (
                    if bytes == b"t" { 1 } else { 2 },
                    bytes.iter().filter(|&&c| c == b'a').count(),
                )
            } else {
                (0, 0)
            };
            let files = fs::read_dir(dir.join("log/outputs")).unwrap().count();
            let quiet = f.server.try_recv().unwrap().is_none()
                && launch + files == 0
                && count("tool_start") + count("tool_end") == 0
                && audit != 2;

            let failed = cut >= 3;
            assert_eq!(lock, if failed { 1 } else { 2 });
            assert_eq!(selection, if cut < 2 { 1 } else { 2 });
            assert_eq!(checkpoint, if failed { 2 } else { 1 });
            assert!(
                quiet
                    && audit == u64::from(failed)
                    && failure == failed
                    && graph == u64::from(failed)
            );
            assert!(
                pending == (1..=2).contains(&cut)
                    && reserved == pending
                    && generation == u64::from(failed)
            );
            assert!(items[0] == self.user && items.len() == if failed { 3 } else { 1 });
            assert!(call == failed && missing == failed && !receipt && linked == failed);
            let (split, debit) = self
                .refusal
                .as_ref()
                .map_or(([40, 8, 0, 2], 34), |r| (r.split, r.debit));
            let stopped = if debit >= 35 { 3 } else { 2 };
            assert!(
                goal["objective"] == PROMPT
                    && budget == 35
                    && !estimated
                    && state == if failed { stopped } else { 1 }
            );
            // The model answered before Perform lost authority. Charge that
            // reply to the still-active goal, never to a later resume.
            assert_eq!(used, if failed { debit } else { 0 });
            assert_eq!(status, if failed { 2 } else { 1 });
            if failed {
                assert!(meta["finish_summary"] == CHANGED);
            }
            assert_eq!(same_goal, !matches!(cut, 0 | 3));
            assert_eq!(same_lifetime, !matches!(cut, 0 | 3));
            assert_eq!(count("recovery"), 0);
            if matches!(cut, 2 | 4 | 6) {
                assert!(self.meta == meta);
            }
            assert!(
                tools + bash == 0
                    && complete
                    && known != failed
                    && calls == u64::from(failed)
                    && turn == calls
                    && meta["economics"]["calls"] == calls
                    && meta["economics"]["input"] == input
                    && meta["economics"]["read"] == cached
                    && meta["economics"]["missing"] == 0
            );
            assert_eq!(
                [input, cached, writes, output],
                if failed { split } else { [0; 4] }
            );
            let [idle, posts, offered, bash_at, get_at, update_at] = self.offer;
            let row: [u64; 52] = [
                cut as u64,
                idle,
                lock,
                selection,
                checkpoint,
                posts,
                offered,
                bash_at,
                get_at,
                update_at,
                pending.into(),
                reserved.into(),
                generation,
                state,
                budget,
                used,
                estimated.into(),
                status,
                sessions.len() as u64,
                resumes as u64,
                count("user"),
                count("model_call"),
                count("tool_start"),
                count("tool_end"),
                graph,
                failure.into(),
                usage.len() as u64,
                events(suffix, "usage").len() as u64,
                count("recovery"),
                events(suffix, "recovery").len() as u64,
                linked.into(),
                receipt.into(),
                turn,
                calls,
                tools,
                bash,
                input,
                cached,
                writes,
                output,
                complete.into(),
                known.into(),
                items.len() as u64,
                call.into(),
                missing.into(),
                audit,
                launch as u64,
                files as u64,
                ordered.into(),
                same_goal.into(),
                same_lifetime.into(),
                quiet.into(),
            ];
            let mut row = row.to_vec();
            if let Some(r) = &mut self.refusal {
                let previous = if cut == 0 {
                    used
                } else {
                    number(&self.meta["thread_goal"]["tokens_used"])
                };
                let measured = usage
                    .first()
                    .is_some_and(|e| e["cache_measured"].as_bool().unwrap());
                let history = [saved, messages];
                let same = r.history.as_ref() == Some(&history);
                assert_eq!(same, !matches!(cut, 0 | 3));
                r.history = Some(history);
                assert_eq!(measured, failed);
                assert_eq!(
                    r.frame,
                    match cut {
                        0 => 1,
                        3 => state,
                        _ => 0,
                    }
                );
                let [base, connection, rest, home, agent, quiet] = r.selection(f, s);
                assert_eq!(base, selection);
                let split = r.frozen(&self.frozen);
                let relation = match used.cmp(&budget) {
                    std::cmp::Ordering::Less => 1,
                    std::cmp::Ordering::Equal => 2,
                    std::cmp::Ordering::Greater => 3,
                };
                let extra: [u64; 20] = [
                    r.case,
                    base,
                    connection,
                    rest,
                    home,
                    agent,
                    std::mem::take(&mut r.banner),
                    budget.saturating_sub(used),
                    relation,
                    split.is_some().into(),
                    split.unwrap_or_default()[0],
                    split.unwrap_or_default()[1],
                    split.unwrap_or_default()[2],
                    split.unwrap_or_default()[3],
                    split.map_or(0, |[input, reads, _, output]| input - reads + output),
                    measured.into(),
                    used.checked_sub(previous).unwrap(),
                    same.into(),
                    quiet,
                    std::mem::take(&mut r.frame),
                ];
                row.extend(extra);
            }
            self.rows.push(row);
            self.meta = meta;
            self.log = log;
        }
    }

    // Keep both listeners bound. Changing only the port is a real direct
    // route mismatch, not a trailing-slash spelling or a provider switch.
    struct Refusal {
        case: u64,
        split: [u64; 4],
        debit: u64,
        peer: tiny_http::Server,
        home: Value,
        wire: Value,
        history: Option<[Value; 2]>,
        frame: u64,
        banner: u64,
    }

    impl Refusal {
        fn base(&self) -> String {
            format!("http://{}", self.peer.server_addr())
        }

        fn bind(&mut self, f: &Fixture, s: &mut Selection, t: &mut Terminal) {
            self.home = f.read("config.json");
            let base = self.base();
            assert!(base != f.base && self.home["api_base"] == f.base);
            assert!(s.original["gateway"].is_null() && s.original["api_key_env"].is_null());
            s.alternate = s.original.clone();
            s.alternate["api_base"] = json!(base);
            let active = format!("── Goal · active · {PROMPT} ─");
            t.wait_reclaim_frame(|v| {
                v.contains(&active)
                    && v.contains("bash on")
                    && v.contains("enter queues a message")
                    && !v.contains("? for shortcuts")
            });
            self.frame = 1;
        }

        fn settled(&mut self, t: &mut Terminal) {
            let paused = format!("── Goal · paused · {PROMPT} ─");
            let limited = format!("── Goal · budget limited · {PROMPT} ─");
            let frame = t.wait_reclaim_frame(|v| {
                (v.contains(&paused) || v.contains(&limited))
                    && v.contains("? for shortcuts")
                    && !v.contains("enter queues a message")
                    && !v.contains("esc to interrupt")
            });
            self.frame = match (frame.contains(&paused), frame.contains(&limited)) {
                (true, false) => 2,
                (false, true) => 3,
                _ => panic!("ambiguous goal ruler"),
            };
        }

        // The original agent bit is not a grant. Inspect each new invocation's
        // banner separately, draining the private pipe before it can fill.
        fn passive(&mut self, f: &Fixture, s: &Selection) {
            let (reader, writer) = std::io::pipe().unwrap();
            let drain = std::thread::spawn(move || std::io::read_to_string(reader).unwrap());
            reopen_with(f, s, true, writer.into());
            let stderr = drain.join().unwrap();
            let mut headers = stderr
                .lines()
                .filter(|line| line.starts_with("Coder · unpriced-local · "));
            let line = headers.next().unwrap();
            assert!(headers.next().is_none());
            self.banner = if line.ends_with(" · no tools · /help") {
                1
            } else {
                assert!(line.ends_with(" · Bash enabled · /help"));
                2
            };
            assert_eq!(self.banner, 1);
        }

        // Re-read, including after each join. Never infer the saved base from
        // a resume exit code, from the home default, or from the planned cut.
        fn selection(&self, f: &Fixture, s: &Selection) -> [u64; 6] {
            let mut cfg = read(&s.dir, "config.json");
            let base = if cfg["api_base"] == f.base {
                1
            } else {
                assert!(cfg["api_base"] == self.base());
                2
            };
            let connection = if cfg.get("connection_id").unwrap().is_null() {
                1
            } else {
                2
            };
            cfg["api_base"] = s.original["api_base"].clone();
            let rest = cfg == s.original;
            let settings = f.read("config.json");
            let home = settings["api_base"] == f.base;
            let agent = read(&s.dir, "session.json")["agent"].as_bool().unwrap();
            let quiet = self.peer.try_recv().unwrap().is_none();
            assert!(rest && connection == 1 && settings == self.home && home && agent && quiet);
            [
                base,
                connection,
                rest.into(),
                home.into(),
                agent.into(),
                quiet.into(),
            ]
        }

        fn frozen(&self, pending: &Value) -> Option<[u64; 4]> {
            if pending.is_null() {
                return None;
            }
            let usage = &pending["usage"];
            let details = &usage["input_tokens_details"];
            let split = [
                number(&usage["input_tokens"]),
                number(&details["cached_tokens"]),
                number(&details["cache_write_tokens"]),
                number(&usage["output_tokens"]),
            ];
            assert_eq!(split, self.split);
            assert_eq!(split[0] - split[1] + split[3], self.debit);
            Some(split)
        }
    }

    pub(super) fn refusal_sample() -> Vec<Vec<u64>> {
        // Same request and reservation shape. Distinguish equality, an
        // explicit cold read, and an all-zero call from absent telemetry.
        let cases = [
            ([40, 8, 0, 2], 34),
            ([40, 7, 0, 2], 35),
            ([40, 0, 0, 2], 42),
            ([0; 4], 0),
        ];
        let mut reference = None;
        let mut rows = Vec::new();
        for (case, (split, debit)) in cases.into_iter().enumerate() {
            let mut park = Park {
                refusal: Some(Refusal {
                    case: case as u64,
                    split,
                    debit,
                    peer: tiny_http::Server::http("127.0.0.1:0").unwrap(),
                    home: Value::Null,
                    wire: Value::Null,
                    history: None,
                    frame: 0,
                    banner: 0,
                }),
                ..Park::default()
            };
            assert!(run_goal(false, Some(&mut park)).is_none());
            let observed = park.refusal.unwrap();
            assert_eq!(park.rows.len(), 7);
            assert!(observed.wire.is_object());
            if let Some(first) = &reference {
                assert!(first == &observed.wire);
            } else {
                reference = Some(observed.wire);
            }
            rows.extend(park.rows);
        }
        rows
    }
}

#[test]
fn goal_prefix() {
    capture_goal(GoalRun::Prefix);
}

#[test]
fn goal_park() {
    capture_goal(GoalRun::Park);
}

#[test]
fn goal_refusal() {
    capture_goal(GoalRun::Refusal);
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum GoalRun {
    Prefix,
    Park,
    Refusal,
}

fn capture_goal(mode: GoalRun) {
    // PTY helper failures may contain whole screens. Keep diagnostics local
    // to a receipt-disabled exact-test worker; no replay on failure.
    use std::{
        env,
        process::{Command, Stdio},
        time::Duration,
    };
    use wait_timeout::ChildExt;
    let (owner, child, tag) = match mode {
        GoalRun::Prefix => (
            "sigil_tty_guard::goal_prefix",
            "CODER_TEST_GOAL_PREFIX",
            "GOAL_PREFIX:",
        ),
        GoalRun::Park => (
            "sigil_tty_guard::goal_park",
            "CODER_TEST_GOAL_PARK",
            "GOAL_PARK:",
        ),
        GoalRun::Refusal => (
            "sigil_tty_guard::goal_refusal",
            "CODER_TEST_GOAL_REFUSAL",
            "GOAL_REFUSAL:",
        ),
    };
    let run = ["--exact", owner, "--nocapture"];
    if env::var_os(child).is_some() {
        assert!(
            env::var_os("CODER_TEST_RECEIPTS").is_none()
                && env::args_os().skip(1).eq(run.map(std::ffi::OsString::from))
        );
        std::panic::set_hook(Box::new(|info| {
            if let Some(at) = info.location() {
                println!("\nPREFIX_LINE:{}", at.line())
            }
        }));
        if mode != GoalRun::Prefix {
            let rows = if mode == GoalRun::Park {
                launch::park_sample()
            } else {
                launch::refusal_sample()
            };
            println!("\n{tag}{}", serde_json::to_string(&rows).unwrap());
            return;
        }
        let [(a, x), (b, y)] = [false, true].map(launch::goal_sample);
        assert!(a == b && x[1..19] == y[1..19]);
        let rows = [x.as_slice(), y.as_slice()];
        println!("\n{tag}{}", serde_json::to_string(&rows).unwrap());
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let mut worker = Command::new(env::current_exe().unwrap())
        .args(run)
        .env_clear()
        .env(child, "1")
        .env("HOME", tmp.path())
        .env("TMPDIR", tmp.path())
        .current_dir(tmp.path())
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    // Drain while waiting: the larger multi-case packet need not fit in a pipe.
    let pipe = worker.stdout.take().unwrap();
    let drain = std::thread::spawn(move || std::io::read_to_string(pipe).unwrap());
    let Some(status) = worker.wait_timeout(Duration::from_secs(45)).unwrap() else {
        let _ = worker.kill();
        let _ = worker.wait();
        panic!("{owner} timeout")
    };
    let output = drain.join().unwrap();
    if !status.success() {
        let line = output
            .lines()
            .find_map(|s| s.strip_prefix("PREFIX_LINE:")?.parse::<u32>().ok());
        panic!("{owner} failed at line {line:?}")
    }
    let mut packets = output.lines().filter_map(|s| s.strip_prefix(tag));
    let packet = packets.next().unwrap();
    if mode == GoalRun::Refusal {
        let rows: [Vec<u64>; 28] = serde_json::from_str(packet).unwrap();
        assert!(
            packets.next().is_none()
                && rows.iter().enumerate().all(|(i, r)| r.len() == 72
                    && r[0] == (i % 7) as u64
                    && r[52] == (i / 7) as u64)
        );
        receipts::observe("ttyRefusal.json", &rows);
        return;
    }
    if mode == GoalRun::Park {
        let rows: [Vec<u64>; 7] = serde_json::from_str(packet).unwrap();
        assert!(
            packets.next().is_none()
                && rows
                    .iter()
                    .enumerate()
                    .all(|(i, r)| r.len() == 52 && r[0] == i as u64)
        );
        receipts::observe("ttyPark.json", &rows);
        return;
    }
    let rows: [Vec<u64>; 2] = serde_json::from_str(packet).unwrap();
    assert!(
        packets.next().is_none()
            && rows
                .iter()
                .enumerate()
                .all(|(i, r)| r.len() == 53 && r[0] == i as u64)
    );
    receipts::observe("ttyPrefix.json", &rows);
}
