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
