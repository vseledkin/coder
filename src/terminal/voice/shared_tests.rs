//! Cross-process service replay with the real transport and scripted audio events.

// Rust guideline compliant 2026-08-12

use super::{Event, Phase, Screen, Settings, client, link, service};
use link::{Packet, VERSION};
use serde_json::json;
use std::{
    io::{BufReader, Write},
    os::{
        fd::AsFd,
        unix::{fs::PermissionsExt, net::UnixStream},
    },
    path::Path,
    sync::{Arc, Barrier, atomic::AtomicBool, mpsc},
    time::{Duration, Instant},
};

fn until(mut condition: impl FnMut() -> bool) {
    let deadline = Instant::now() + Duration::from_secs(8);
    while !condition() {
        assert!(Instant::now() < deadline, "voice test timed out");
        std::thread::sleep(Duration::from_millis(5));
    }
}

// Re-exec this test under the production launcher's lock and bootstrap pair.
// The shell redirects libtest output away from the socket.
#[test]
fn worker() {
    let Some(home) = std::env::var_os("CODER_TEST_VOICE_WORKER") else {
        return;
    };
    let home = Path::new(&home);
    let first = UnixStream::from(std::io::stderr().as_fd().try_clone_to_owned().unwrap());
    let mut starts = std::fs::OpenOptions::new()
        .append(true)
        .create(true)
        .open(home.join("starts"))
        .unwrap();
    writeln!(starts, "{}", std::process::id()).unwrap();
    service::run(home, first, 750, |mut session, request| {
        let id = session.ticket.clone();
        let emit = |body| {
            link::send(
                session.reader.get_ref(),
                &Packet {
                    ticket: id.clone(),
                    body,
                },
            )
        };
        emit(json!({"type":"recording"}))?;
        emit(json!({"type":"partial","text":request.language,"stable":0}))?;
        let control = link::read::<Packet<link::Control>>(&mut session.reader);
        if let Ok(stop) = control {
            assert_eq!(stop.ticket, id);
            link::send(
                session.reader.get_ref(),
                &Packet {
                    ticket: id,
                    body: json!({"type":"final","text":request.language,"reason":"review"}),
                },
            )?;
        } else {
            std::fs::write(home.join("draining"), [])?;
            until(|| home.join("drained").exists());
        }
        Ok(())
    })
    .unwrap();
}

#[test]
fn shared_handoff() {
    let dir = tempfile::tempdir().unwrap();
    let home = dir.path();
    let helper = home.join("helper");
    let exe = std::env::current_exe().unwrap();
    std::fs::write(&helper, format!(
        "#!/bin/sh\nexport CODER_TEST_VOICE_WORKER=\"$2\"\nexec '{}' --exact terminal::voice::shared_tests::worker --nocapture 2>&1 >/dev/null\n",
        exe.display().to_string().replace('\'', "'\\''")
    )).unwrap();
    std::fs::set_permissions(&helper, std::fs::Permissions::from_mode(0o700)).unwrap();
    let mut settings = Settings {
        helper: Some(helper),
        language: "en".into(),
        ..Settings::default()
    };
    let endpoint = link::endpoint(home).unwrap();
    let outcomes = std::thread::scope(|scope| {
        let gate = Arc::new(Barrier::new(20));
        let jobs: Vec<_> = (0..20)
            .map(|_| {
                let gate = gate.clone();
                let s = &settings;
                scope.spawn(move || {
                    gate.wait();
                    client::Recording::start(home, s).unwrap()
                })
            })
            .collect();
        jobs.into_iter()
            .map(|job| job.join().unwrap())
            .collect::<Vec<_>>()
    });
    let mut owners = vec![];
    let mut busy = 0;
    let next = |r: &client::Recording| r.events.recv_timeout(Duration::from_secs(6)).unwrap();
    for attempt in outcomes {
        if let Some(r) = attempt {
            match next(&r) {
                Event::Recording => owners.push(r),
                Event::Busy => busy += 1,
                e => panic!("Unexpected first event: {e:?}"),
            }
        } else {
            busy += 1;
        }
    }
    assert_eq!(owners.len(), 1);
    let first = owners.pop().unwrap();
    assert!(matches!(next(&first), Event::Partial {text,..} if text == "en"));
    drop(first);
    until(|| home.join("draining").exists());
    let waiting = client::Recording::start(home, &settings).unwrap().unwrap();
    let result = next(&waiting);
    let blocked = result == Event::Busy;
    assert!(blocked, "expected busy during cleanup, saw {result:?}");
    std::fs::write(home.join("drained"), []).unwrap();
    settings.language = "ru".into();
    let mut screen = Screen::default();
    screen.voice.home = Some(home.into());
    screen.voice.settings = settings;
    screen.voice.phase = Phase::Ready;
    let (tx, rx) = mpsc::channel();
    let cancel = AtomicBool::new(false);
    until(|| {
        if screen.voice.phase == Phase::Ready {
            screen.voice_start();
        }
        screen.poll_voice(&tx, &cancel);
        screen.voice.phase == Phase::Recording
    });
    until(|| {
        screen.poll_voice(&tx, &cancel);
        screen.input == "ru"
    });
    screen.voice_stop();
    until(|| {
        screen.poll_voice(&tx, &cancel);
        screen.voice.phase == Phase::Ready
    });
    let private = screen.input == "ru" && rx.try_recv().is_err();
    let launches = std::fs::read_to_string(home.join("starts"))
        .unwrap()
        .lines()
        .count();
    until(|| !endpoint.exists());
    let lock = std::fs::File::open(home.join("voice.lock")).unwrap();
    until(|| lock.try_lock().is_ok());
    assert!(private && launches == 1);
    crate::receipts::observe(
        "voiceShared.json",
        &[[
            launches,
            20 - busy,
            busy,
            usize::from(blocked),
            usize::from(private),
            usize::from(!endpoint.exists()),
        ]],
    );
}

#[test]
fn stale_event_and_loading_cancel() {
    let dir = tempfile::tempdir().unwrap();
    let settings = Settings::default();
    let (client, server) = UnixStream::pair().unwrap();
    let r =
        client::Recording::attach(client, client::request(dir.path(), &settings).unwrap()).unwrap();
    link::send(
        &server,
        &link::Hello {
            version: VERSION,
            ticket: Some("new".into()),
        },
    )
    .unwrap();
    let _: Packet<link::Request> = link::read(&mut BufReader::new(&server)).unwrap();
    link::send(
        &server,
        &Packet {
            ticket: "old".into(),
            body: json!({"type":"final","text":"stale","reason":"submit"}),
        },
    )
    .unwrap();
    assert!(matches!(
        r.events.recv_timeout(Duration::from_secs(2)).unwrap(),
        Event::Error { fatal: true, .. }
    ));
    for code in [super::K::Esc, super::K::Enter] {
        let mut screen = Screen::default();
        screen.set_input("draft".into());
        screen.voice.phase = Phase::Loading;
        assert!(screen.voice_key(super::KeyEvent::new(code, super::M::NONE)));
        assert_eq!(screen.voice.phase, Phase::Ready);
        assert_eq!(screen.input, "draft");
    }
}

#[test]
fn busy_survives_immediate_peer_exit() {
    // Force delivery and close before the client even sets its read timeout.
    let dir = tempfile::tempdir().unwrap();
    let (peer, server) = UnixStream::pair().unwrap();
    link::send(
        &server,
        &link::Hello {
            version: VERSION,
            ticket: None,
        },
    )
    .unwrap();
    drop(server);
    let mut screen = Screen::default();
    screen.set_input("typed".into());
    screen.voice.phase = Phase::Loading;
    screen.voice.recording = Some(
        client::Recording::attach(
            peer,
            client::request(dir.path(), &screen.voice.settings).unwrap(),
        )
        .unwrap(),
    );
    let (tx, rx) = mpsc::channel();
    let cancel = AtomicBool::new(false);
    let event = screen
        .voice
        .recording
        .as_ref()
        .unwrap()
        .events
        .recv_timeout(Duration::from_secs(2))
        .unwrap();
    assert_eq!(event, Event::Busy);
    screen.voice_event(event, &tx, &cancel);
    assert_eq!(screen.voice.phase, Phase::Ready);
    assert!(screen.voice.recording.is_none());
    assert!(rx.try_recv().is_err());
    assert_eq!(screen.input, "typed");
}
