//! Drive a real session against localhost and a separate headless reader.

// Rust guideline compliant 2026-08-12

use super::*;
use crate::{
    Cli,
    auth::Store,
    config::Route,
    control::Control,
    history::Record,
    oauth::OpenAi,
    session::{Delivery, OpenMode, Session},
};
use clap::Parser;
use scope_window::packet::Stream;
use serde_json::{Value, json};
use std::{env, fs, io::Read, process::Command, thread};

fn wait_for(path: &Path) {
    let deadline = Instant::now() + Duration::from_secs(5);
    while !path.exists() {
        assert!(Instant::now() < deadline, "missing viewer signal");
        thread::sleep(Duration::from_millis(10));
    }
}

// Re-exec only this test, never a program discovered from the workspace.
fn read_child(path: &Path) {
    let mut stream = pair::connect(path, crate::program::FULL_REVISION).unwrap();
    stream
        .set_read_timeout(Some(Duration::from_secs(10)))
        .unwrap();
    let mut alias = [0; 8];
    stream.read_exact(&mut alias).unwrap();
    assert_eq!(u64::from_be_bytes(alias), 17);
    let mut validator = Stream::default();
    let mut snapshots = 0;
    let mut sends = 0;
    let mut roots = 0;
    let mut calls = 0;
    loop {
        let mut bytes = [0; 64];
        stream.read_exact(&mut bytes).unwrap();
        let message = Packet::decode(bytes).unwrap();
        assert!(validator.accept(message));
        let v = match message {
            Packet::End => break,
            Packet::Totals(t) => {
                snapshots += 1;
                assert_eq!(t.calls, snapshots);
                assert_eq!(t.input, Some(40 * snapshots));
                assert_eq!(t.output, Some(2 * snapshots));
                assert_eq!(t.cached, Some(if snapshots == 1 { 0 } else { 8 }));
                assert_eq!(t.written, None);
                assert_eq!(t.usd, None);
                continue;
            }
            Packet::Visit(v, _) => v,
        };
        if v.phase == Phase::Running {
            match v.site {
                1 => roots += 1,
                32 => {
                    assert!(v.frame > 0);
                    calls += 1;
                }
                12 => {
                    sends += 1;
                    if Path::new("drop").exists() {
                        drop(stream);
                        fs::write("pending-1", []).unwrap();
                        return;
                    }
                    fs::write(format!("pending-{sends}"), []).unwrap();
                }
                _ => (),
            }
        }
    }
    assert_eq!(snapshots, 2);
    assert_eq!((sends, roots, calls), (2, 2, 2));
    fs::write("finished", []).unwrap();
}

fn run(mode: &str) -> (Vec<Value>, Value) {
    let dir = tempfile::tempdir().unwrap();
    let home = dir.path().canonicalize().unwrap();
    let store = Store(home.clone());
    fs::create_dir(store.sessions().unwrap()).unwrap();
    let server = tiny_http::Server::http("127.0.0.1:0").unwrap();
    let settings = json!({"provider":"openai-responses","api_base":format!("http://{}",server.server_addr()),"auth":"none","model":"unpriced-local","stream":false,"request_max_retries":0,"session_titles":"off","project_instructions":false,"mid_turn_steering":false});
    store
        .write("config.json", settings.to_string().as_bytes())
        .unwrap();
    let cli = Cli::try_parse_from([
        "coder",
        "--session-program",
        concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl"),
        "--scope",
        if mode == "off" { "off" } else { "on" },
    ])
    .unwrap();
    let route = Route::new(&cli, &settings).unwrap();
    let mut record = Record::new(&route, false, home.clone(), "").unwrap();
    record.cwd = home.clone();
    record.info["interactive"] = json!(true);
    let mut session = Session::open(&store, &settings, record, OpenMode::New, false).unwrap();
    let mut control = Control::task(&cli).unwrap();
    control.interactive = true;
    control.configure(&cli, &session.record.config).unwrap();
    let watching = mode != "off";
    if watching {
        if mode == "drop" {
            fs::write(home.join("drop"), []).unwrap();
        }
        let test = thread::current().name().unwrap().to_owned();
        let relay = pair_child(&home, 17, |endpoint| {
            Command::new(env::current_exe()?)
                .env_clear()
                .env("CODER_TEST_CHILD_PAIR", endpoint)
                .current_dir(&home)
                .stdout(std::process::Stdio::null())
                .args(["--exact", &test, "--nocapture"])
                .spawn()
        })
        .unwrap();
        let link = Arc::new(Link::default());
        link.start(17, relay, |_| {
            anyhow::bail!("no replacement in this fixture")
        })
        .unwrap();
        control.scope = Some(Tap {
            link,
            high: Cell::new(0),
            start: Instant::now(),
            session: session.record.id.clone(),
            bash_launch: false,
        });
    }
    let viewer = home.clone();
    let dropping = mode == "drop";
    let requests = thread::spawn(move || {
        let mut requests = Vec::new();
        for n in 1..=2 {
            let mut req = server
                .recv_timeout(Duration::from_secs(10))
                .unwrap()
                .unwrap();
            assert_eq!(req.url(), "/responses");
            let data: Value = serde_json::from_reader(req.as_reader()).unwrap();
            assert!(data["tools"].is_null() || data["tools"] == json!([]));
            requests.push(data);
            if watching && (n == 1 || !dropping) {
                wait_for(&viewer.join(format!("pending-{n}")));
            }
            let response = json!({"status":"completed","output":[{"type":"message","role":"assistant","content":[{"type":"output_text","text":"private reply"}]}],"usage":{"input_tokens":40,"output_tokens":2,"input_tokens_details":{"cached_tokens":if n==1{0}else{8}}}});
            req.respond(
                tiny_http::Response::from_string(response.to_string()).with_header(
                    tiny_http::Header::from_bytes("Content-Type", "application/json").unwrap(),
                ),
            )
            .unwrap();
        }
        requests
    });
    let client = reqwest::blocking::Client::builder()
        .no_proxy()
        .build()
        .unwrap();
    let oauth = OpenAi::new(&client);
    for text in ["private prompt", "second prompt"] {
        control.begin();
        session
            .user(&store, &settings, &route, text, None, Delivery::Turn)
            .unwrap();
        let answer =
            crate::program::run_turn(&store, &settings, &route, &oauth, &mut session, 2, &control)
                .unwrap();
        assert_eq!(answer, "private reply");
    }
    drop(control);
    if mode == "on" {
        wait_for(&home.join("finished"));
    }
    assert_eq!(session.meter.known_cost(), None);
    let meta = session.meter.meta();
    let usage = json!([
        meta["model_calls"],
        meta["input_tokens"],
        meta["output_tokens"],
        meta["cached_tokens"],
        meta["cost_known"],
        meta["cost_usd"]
    ]);
    assert_eq!(usage, json!([2, 80, 4, 8, false, 0.0]));
    let mut requests = requests.join().unwrap();
    let key = session.extra["session_id"].as_str().unwrap();
    assert_eq!(key.len(), 32);
    for request in &mut requests {
        assert_eq!(request["prompt_cache_key"], key);
        request["prompt_cache_key"] = json!("SESSION");
    }
    (requests, usage)
}

#[test]
fn paired_turns_preserve_requests_and_usage() {
    if let Some(path) = env::var_os("CODER_TEST_CHILD_PAIR") {
        return read_child(Path::new(&path));
    }
    let baseline = run("off");
    for mode in ["on", "drop"] {
        assert_eq!(baseline, run(mode));
    }
}

#[test]
fn stalled_or_foreign_observers_lose_the_stream() {
    let (sender, _receiver) = UnixStream::pair().unwrap();
    sender.set_nonblocking(true).unwrap();
    let link = Arc::new(Link::default());
    let (_, exited) = mpsc::channel();
    link.start(
        17,
        Relay {
            socket: sender,
            exited,
        },
        |_| anyhow::bail!("stalled"),
    )
    .unwrap();
    for _ in 0..100_000 {
        link.send(Packet::Totals(Default::default()));
        if link.closed() {
            break;
        }
    }
    assert!(link.closed());
    let home = tempfile::tempdir().unwrap();
    let path = home.path().join("pair");
    let listener = UnixListener::bind(&path).unwrap();
    let mut client = UnixStream::connect(&path).unwrap();
    assert_eq!(
        pair::authorize(
            listener.accept().unwrap().0,
            std::process::id() + 1,
            crate::program::FULL_REVISION
        )
        .unwrap_err()
        .kind(),
        io::ErrorKind::PermissionDenied
    );
    assert_eq!(client.read(&mut [0]).unwrap(), 0);
    for change in ["session", "hook", "tool"] {
        let (link, mut reader) = paired_link();
        let tap = Tap {
            link,
            high: Cell::new(0),
            start: Instant::now(),
            session: "a".into(),
            bash_launch: false,
        };
        let store = Store(home.path().to_owned());
        store
            .write(
                "config.json",
                if change == "hook" {
                    br#"{"hooks":{}}"#
                } else {
                    b"{}"
                },
            )
            .unwrap();
        assert!(!tap.permits(
            if change == "session" { "b" } else { "a" },
            &store,
            false,
            if change == "tool" {
                text::ToolGrant::Workspace
            } else {
                text::ToolGrant::Denied
            }
        ));
        assert_eq!(reader.read(&mut [0]).unwrap(), 0);
    }
}

#[test]
fn observed_grants() {
    use text::ToolGrant::{Denied, Fixture, Workspace};
    const GRAPH: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl");
    let args = ["coder", "--terminal-program", GRAPH, "--scope", "on"];
    assert!(Cli::try_parse_from(args).is_err());
    let cli = Cli::try_parse_from(args.into_iter().chain(["--allow-bash"])).unwrap();
    assert!(
        cli.allow_bash
            && cli.terminal_program.is_some()
            && cli.scope == Some(super::super::Mode::On)
    );
    assert!(
        Cli::try_parse_from([
            "coder",
            "--session-program",
            GRAPH,
            "--allow-bash",
            "--scope",
            "on"
        ])
        .is_err()
    );
    let dir = tempfile::tempdir().unwrap();
    let store = Store(dir.path().to_owned());
    let make_tap = |bash_launch| {
        let (link, reader) = paired_link();
        (
            Tap {
                link,
                high: Cell::new(0),
                start: Instant::now(),
                session: "initial".into(),
                bash_launch,
            },
            reader,
        )
    };
    let mut rows = Vec::new();
    for launched in [false, true] {
        for bound in [false, true] {
            for (i, grant) in [Denied, Fixture, Workspace].into_iter().enumerate() {
                let (tap, _reader) = make_tap(launched);
                let allowed = tap.permits("initial", &store, bound, grant);
                rows.push([launched as usize, bound as usize, i, allowed as usize]);
            }
        }
    }
    assert_eq!(rows.iter().filter(|row| row[3] == 1).count(), 3);
    let (tap, mut reader) = make_tap(true);
    for grant in [Workspace, Denied, Workspace] {
        assert!(tap.permits("initial", &store, true, grant));
    }
    assert!(!tap.permits("replacement", &store, true, Workspace));
    assert_eq!(reader.read(&mut [0]).unwrap(), 0);
    assert!(!tap.permits("initial", &store, true, Workspace));
    crate::receipts::observe("scopeGrant.json", &rows);
}

fn paired_link() -> (Arc<Link>, UnixStream) {
    let (socket, reader) = UnixStream::pair().unwrap();
    reader
        .set_read_timeout(Some(Duration::from_secs(3)))
        .unwrap();
    let link = Arc::new(Link::default());
    let (_, exited) = mpsc::channel();
    link.start(17, Relay { socket, exited }, |_| anyhow::bail!("no retry"))
        .unwrap();
    (link, reader)
}

#[test]
fn late_attach_recovers_the_open_stack_after_relay_exit() {
    let link = Arc::new(Link::default());
    let record = |site, id, frame, phase| {
        link.send(Packet::Visit(
            Visit {
                site,
                id,
                frame,
                phase,
            },
            id,
        ))
    };
    record(1, 1, 0, Phase::Running);
    record(1, 1, 0, Phase::Returned);
    record(7, 2, 0, Phase::Running);
    record(32, 3, 2, Phase::Running);
    record(32, 3, 2, Phase::Returned);
    record(33, 4, 2, Phase::Running);
    let (socket, mut first) = UnixStream::pair().unwrap();
    let (exit, exited) = mpsc::channel();
    let (ready, replacement) = mpsc::sync_channel(1);
    link.start(17, Relay { socket, exited }, move |base| {
        let (socket, reader) = UnixStream::pair()?;
        ready.send((base, reader)).unwrap();
        let (_, exited) = mpsc::channel();
        Ok(Relay { socket, exited })
    })
    .unwrap();
    let read = |reader: &mut UnixStream| {
        reader
            .set_read_timeout(Some(Duration::from_secs(3)))
            .unwrap();
        let mut buf = [0; 64];
        reader.read_exact(&mut buf).unwrap();
        Packet::decode(buf).unwrap()
    };
    let prefix = [read(&mut first), read(&mut first)];
    drop(first);
    exit.send(()).unwrap();
    let (base, mut reader) = replacement.recv_timeout(Duration::from_secs(3)).unwrap();
    assert_eq!(base, 0);
    assert_eq!([read(&mut reader), read(&mut reader)], prefix);
    link.send(Packet::Visit(
        Visit {
            site: 33,
            id: 4,
            frame: 2,
            phase: Phase::Returned,
        },
        5,
    ));
    link.send(Packet::Visit(
        Visit {
            site: 7,
            id: 2,
            frame: 0,
            phase: Phase::Returned,
        },
        6,
    ));
    link.send(Packet::Visit(
        Visit {
            site: 8,
            id: 5,
            frame: 0,
            phase: Phase::Running,
        },
        7,
    ));
    let mut validator = Stream::default();
    let mut rows = Vec::new();
    for p in prefix.into_iter().chain((0..3).map(|_| read(&mut reader))) {
        assert!(validator.accept(p));
        let Packet::Visit(v, _) = p else {
            panic!("expected visit")
        };
        rows.push([
            v.site as u64,
            v.id,
            v.frame,
            u64::from(v.phase == Phase::Running),
        ]);
    }
    assert_eq!(rows[1], [33, 2, 1, 1]);
    assert_eq!(rows[4], [8, 3, 0, 1]);
    crate::receipts::observe("scopeLate.json", &rows);
}

// Real Full goal dispatch with headless Control and a socket pair in place of viewer launch.
use scope_window::packet::Totals;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Watch {
    Off,
    Live,
    Late,
    Drop,
}

#[derive(Default)]
struct ScopeFeed {
    stream: Stream,
    visits: Vec<(u32, Phase)>,
    totals: Option<Totals>,
    ended: bool,
}

impl ScopeFeed {
    fn next(&mut self, socket: &mut UnixStream) -> Packet {
        let mut bytes = [0; 64];
        socket.read_exact(&mut bytes).unwrap();
        let packet = Packet::decode(bytes).expect("invalid Scope record");
        assert!(self.stream.accept(packet));
        match packet {
            Packet::Visit(v, _) => {
                assert!(self.totals.is_none());
                self.visits.push((v.site, v.phase));
            }
            Packet::Totals(t) => assert!(self.totals.replace(t).is_none()),
            Packet::End => self.ended = true,
        }
        packet
    }

    fn evidence(&self) -> [u64; 5] {
        let starts = |site| {
            self.visits
                .iter()
                .filter(|&&v| v == (site, Phase::Running))
                .count() as u64
        };
        [
            starts(1),
            starts(12),
            self.totals.is_some().into(),
            self.totals.map_or(0, |t| t.calls),
            self.ended.into(),
        ]
    }
}

fn scope_exchange(
    server: Arc<tiny_http::Server>,
    watch: Watch,
    refuse: bool,
    mut reader: Option<UnixStream>,
    late: Option<Arc<Link>>,
) -> (Vec<Value>, ScopeFeed) {
    let mut wire = Vec::new();
    let mut feed = ScopeFeed::default();
    let wait = Duration::from_secs(5);
    for turn in 1..=2 {
        let mut req = server
            .recv_timeout(wait)
            .unwrap()
            .expect("missing goal request");
        assert_eq!(req.method(), &tiny_http::Method::Post);
        assert_eq!(req.url(), "/responses");
        let body: Value = serde_json::from_reader(req.as_reader()).unwrap();
        assert_eq!(body["stream"], false);
        let tools = body["tools"].as_array().unwrap();
        assert_eq!(tools.len(), 2);
        assert_eq!(tools[0]["name"], "get_goal");
        assert_eq!(tools[1]["name"], "update_goal");
        let header = req
            .headers()
            .iter()
            .find(|h| h.field.equiv("session_id"))
            .unwrap();
        let id = uuid::Uuid::parse_str(header.value.as_str()).unwrap();
        assert!(body["prompt_cache_key"] == id.simple().to_string());
        wire.push(body);

        // HTTP is still outstanding. Late opt-in must expose this open Send,
        // not the completed first request or a synthetic dispatch history.
        if turn == 2
            && let Some(link) = &late
        {
            let (socket, rx) = UnixStream::pair().unwrap();
            rx.set_read_timeout(Some(wait)).unwrap();
            let (_, exited) = mpsc::channel();
            link.start(17, Relay { socket, exited }, |_| {
                anyhow::bail!("no replacement")
            })
            .unwrap();
            reader = Some(rx);
        }
        if let Some(rx) = &mut reader {
            loop {
                let Packet::Visit(v, _) = feed.next(rx) else {
                    panic!("expected live Send")
                };
                if v.site == 12 && v.phase == Phase::Running {
                    assert_eq!(v.frame, 0);
                    break;
                }
            }
            if watch == Watch::Drop {
                drop(reader.take());
            }
        }
        let output = if turn == 1 {
            json!({"type":"message","role":"assistant","content":[{"type":"output_text","text":"first check done"}]})
        } else {
            json!({"type":"function_call","name":"update_goal","call_id":"finish","arguments":json!({"status":"complete"}).to_string()})
        };
        let mut reply = json!({"status":"completed","output":[output],"usage":{
            "input_tokens":100,"input_tokens_details":{"cached_tokens":80,"cache_write_tokens":5},
            "output_tokens":7,"cost_usd":0.01}});
        if turn == 2 && refuse {
            reply["refusal"] = json!({"category":"fixture"});
        }
        req.respond(
            tiny_http::Response::from_string(reply.to_string()).with_header(
                tiny_http::Header::from_bytes("Content-Type", "application/json").unwrap(),
            ),
        )
        .unwrap();
    }
    if let Some(mut rx) = reader {
        while !feed.ended {
            feed.next(&mut rx);
        }
        assert_eq!(rx.read(&mut [0]).unwrap(), 0);
        assert_eq!(
            feed.totals,
            Some(Totals {
                calls: 2,
                input: Some(200),
                output: Some(14),
                cached: Some(160),
                written: Some(10),
                usd: Some(0.02),
                plan: false,
            })
        );
    }
    (wire, feed)
}

fn scope_case(watch: Watch, refuse: bool) -> (Value, [u64; 8], ScopeFeed) {
    let temp = tempfile::tempdir().unwrap();
    let store = Store(temp.path().canonicalize().unwrap());
    fs::create_dir(store.sessions().unwrap()).unwrap();
    let server = Arc::new(tiny_http::Server::http("127.0.0.1:0").unwrap());
    let settings = json!({"api_base":format!("http://{}",server.server_addr()),"auth":"none",
        "provider":"openai-responses","model":"unpriced-local","stream":false,"request_max_retries":0,
        "session_titles":"off","project_instructions":false,"mid_turn_steering":false});
    store
        .write("config.json", settings.to_string().as_bytes())
        .unwrap();
    let mut args = vec![
        "coder",
        "--session-program",
        concat!(env!("CARGO_MANIFEST_DIR"), "/benchmarks/sigil/coder.sgl"),
        "--timeout-s",
        "15",
    ];
    match watch {
        Watch::Off => args.extend(["--scope", "off"]),
        Watch::Live | Watch::Drop => args.extend(["--scope", "on"]),
        Watch::Late => (),
    }
    let cli = Cli::try_parse_from(args).unwrap();
    let route = Route::new(&cli, &settings).unwrap();
    let mut record = Record::new(&route, false, store.0.clone(), "").unwrap();
    record.cwd = store.0.clone();
    record.info["interactive"] = json!(true);
    let mut s = Session::open(&store, &settings, record, OpenMode::New, false).unwrap();
    let mut control = Control::task(&cli).unwrap();
    control.interactive = true;
    control.configure(&cli, &s.record.config).unwrap();
    let mut reader = None;
    let mut late = None;
    if watch != Watch::Off {
        let link = if watch == Watch::Late {
            let link = Arc::new(Link::default());
            late = Some(link.clone());
            link
        } else {
            let (link, socket) = paired_link();
            reader = Some(socket);
            link
        };
        control.scope = Some(Tap {
            link,
            high: Cell::new(0),
            start: Instant::now(),
            session: s.record.id.clone(),
            bash_launch: false,
        });
    }
    let builder = reqwest::blocking::Client::builder().no_proxy();
    let client = builder.build().unwrap();
    let oauth = OpenAi::new(&client);
    let mut goal = crate::goal::Goal::new("verify the fixture", Some(100)).unwrap();
    goal.start().unwrap();
    let prompt = goal.prompt();
    s.goal = Some(goal);
    s.save_meta("idle").unwrap();
    control.begin();
    let command = Delivery::Command("/goal --budget 100 verify the fixture");
    s.user(&store, &settings, &route, &prompt, None, command)
        .unwrap();
    let local = server.clone();
    let peer = thread::spawn(move || scope_exchange(local, watch, refuse, reader, late));
    let answer = crate::program::run_turn(&store, &settings, &route, &oauth, &mut s, 2, &control);
    drop(control); // Tap::drop publishes End. Do not synthesize it in the reader.
    let (wire, feed) = peer.join().unwrap();
    assert!(server.try_recv().unwrap().is_none());
    let rejected = match answer {
        Ok(text) => {
            assert!(text.is_empty());
            false
        }
        Err(e) => {
            assert!(e.is::<crate::agent::Refusal>());
            true
        }
    };
    assert_eq!(rejected, refuse);
    assert_eq!(wire[0]["input"][0]["content"][0]["text"], prompt);
    let (work, effects) = scope_effects(&s, wire, rejected);
    (work, effects, feed)
}

// Compare work at run_turn return, before Console would park a refused goal.
fn scope_effects(s: &Session, mut wire: Vec<Value>, rejected: bool) -> (Value, [u64; 8]) {
    let meta = s.dir.read(".state/meta.json", Value::Null).unwrap();
    for body in &mut wire {
        assert!(body["prompt_cache_key"] == meta["session_id"]);
        body.as_object_mut().unwrap().remove("prompt_cache_key");
    }
    assert_eq!(wire[0]["input"].as_array().unwrap().len(), 1);
    let input = wire[1]["input"].as_array().unwrap();
    assert_eq!(input.len(), 3);
    assert!(input.starts_with(wire[0]["input"].as_array().unwrap()));
    assert_eq!(input[1]["content"][0]["text"], "first check done");
    assert_eq!(input[2]["role"], "developer");
    assert!(
        input[2]["content"][0]["text"]
            .as_str()
            .unwrap()
            .ends_with("remaining: 73.")
    );
    let mut items = s.dir.read("transcript.json", Value::Null).unwrap()["items"].take();
    assert!(items == json!(s.items));
    let mut goal = meta["thread_goal"].clone();
    goal.as_object_mut().unwrap().remove("elapsed_ms");
    assert_eq!(goal["tokens_used"], 54);
    assert_eq!(goal["status"], if rejected { "active" } else { "complete" });
    let len = items.as_array().unwrap().len();
    assert_eq!(len, if rejected { 3 } else { 5 });
    if !rejected {
        assert_eq!(items[3]["name"], "update_goal");
        assert_eq!(items[4]["type"], "function_call_output");
        assert!(items[4]["call_id"] == items[3]["call_id"]);
        let mut preview: Value =
            serde_json::from_str(items[4]["output"].as_str().unwrap()).unwrap();
        for key in ["elapsed_ms", "time_used_seconds"] {
            preview.as_object_mut().unwrap().remove(key);
        }
        assert_eq!(preview["status"], "complete");
        assert_eq!(preview["remaining_tokens"], 46);
        items[4]["output"] = preview;
    }
    let raw = fs::read_to_string(s.dir.0.join(crate::history::files::JOURNAL)).unwrap();
    let log: Vec<Value> = raw
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    let order: Vec<_> = log.iter().map(|e| e["type"].as_str().unwrap()).collect();
    let count = |kind: &str| order.iter().filter(|&&k| k == kind).count() as u64;
    assert_eq!(count("user"), 1);
    assert_eq!(count("model_call"), 2);
    assert_eq!(count("goal_continuation"), 1);
    assert_eq!(count("refusal"), u64::from(rejected));
    if let Some(r) = log.iter().find(|e| e["type"] == "refusal") {
        assert_eq!(r["discarded_blocks"], 1);
        assert_eq!(r["category"], "fixture");
    }
    assert_eq!(count("tool_start"), u64::from(!rejected));
    assert_eq!(count("tool_end"), count("tool_start"));
    assert_eq!(count("sigil_graph"), 1);
    let graph = log.iter().find(|e| e["type"] == "sigil_graph").unwrap();
    assert_eq!(graph["exit"], if rejected { "Refused" } else { "success" });
    let usage: Vec<_> = log.iter().filter(|e| e["type"] == "usage").collect();
    assert_eq!(usage.len(), 2);
    for (i, e) in usage.iter().enumerate() {
        assert_eq!(e["turn"], i + 1);
        assert!(e["billing_id"].as_str().is_some_and(|id| !id.is_empty()));
        assert_eq!(e["cost_usd"], 0.01);
    }
    assert!(
        usage[0]["billing_id"] != usage[1]["billing_id"]
            && usage[1]["billing_id"] == meta["last_billing_id"]
    );
    assert!(
        meta["billing_receipt"].is_null()
            && !s.dir.0.join(".state/pending.json").try_exists().unwrap()
    );
    assert_eq!(meta["bash_calls"], 0);
    assert_eq!(meta["tool_calls"], count("tool_end"));
    assert_eq!(meta["cost_known"], true);
    assert_eq!(meta["cost_usd"], 0.02);
    let ledger = [
        "model_calls",
        "input_tokens",
        "cached_tokens",
        "cache_write_tokens",
        "output_tokens",
    ]
    .map(|k| meta[k].as_u64().unwrap());
    assert_eq!(ledger, [2, 200, 160, 10, 14]);
    let effects = [
        rejected.into(),
        wire.len() as u64,
        count("goal_continuation"),
        count("tool_end"),
        count("usage"),
        goal["tokens_used"].as_u64().unwrap(),
        (goal["status"] == "complete").into(),
        len as u64,
    ];
    (json!([wire, items, order, goal, ledger, effects]), effects)
}

#[test]
fn scope_read_only() {
    let mut rows = Vec::new();
    let mut first_trace = None;
    for refuse in [false, true] {
        let mut baseline = None;
        let mut live = Vec::new();
        for watch in [Watch::Off, Watch::Live, Watch::Late, Watch::Drop] {
            let (work, effects, feed) = scope_case(watch, refuse);
            if watch == Watch::Off {
                baseline = Some(work);
            } else {
                assert!(
                    baseline.as_ref() == Some(&work),
                    "observer changed execution"
                );
            }
            let seen = feed.evidence();
            match watch {
                Watch::Off => assert_eq!(seen, [0; 5]),
                Watch::Live => {
                    assert_eq!(seen, [1, 2, 1, 2, 1]);
                    live = feed.visits;
                }
                Watch::Late => {
                    assert_eq!(seen, [0, 1, 1, 2, 1]);
                    let i = live
                        .iter()
                        .rposition(|v| *v == (12, Phase::Running))
                        .unwrap();
                    assert_eq!(feed.visits, live[i..]);
                }
                Watch::Drop => {
                    assert_eq!(seen, [1, 1, 0, 0, 0]);
                    assert!(live.starts_with(&feed.visits));
                }
            }
            let mut row = vec![watch as u64];
            row.extend(effects);
            row.extend(seen);
            rows.push(row);
        }
        if let Some(success) = first_trace.replace(live) {
            assert_ne!(first_trace.as_ref().unwrap(), &success);
        }
    }
    crate::receipts::observe("scopeReadOnly.json", &rows);
}
