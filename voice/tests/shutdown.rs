//! Exercise normal process exit with both GGML backends alive.

// Rust guideline compliant 2026-08-12

use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};

#[test]
#[ignore = "requires CODER_TEST_ISOLATOR and CODER_TEST_WHISPER local weights"]
fn quit_releases_both_models() {
    let mut child = Command::new(env!("CARGO_BIN_EXE_coder-voice"))
        .args(["serve", "--model"])
        .arg(std::env::var_os("CODER_TEST_WHISPER").expect("Whisper model"))
        .arg("--isolate")
        .arg(std::env::var_os("CODER_TEST_ISOLATOR").expect("Inworld checkpoint"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut line = String::new();
    BufReader::new(child.stdout.take().unwrap())
        .read_line(&mut line)
        .unwrap();
    let event: serde_json::Value = serde_json::from_str(&line).unwrap();
    assert_eq!(event["type"], "ready");
    writeln!(child.stdin.take().unwrap(), "{{\"type\":\"quit\"}}").unwrap();
    assert!(child.wait().unwrap().success());
}

// Exercise the installed protocol at the actual executable boundary without
// linking a second copy of the helper's codecs or opening a microphone.
mod shared {
    use serde_json::{Value, json};
    use std::{
        fs::{self, File},
        io::{BufRead, BufReader, Write},
        os::{
            fd::OwnedFd,
            unix::{fs::DirBuilderExt, net::UnixStream},
        },
        path::PathBuf,
        process::{Child, Command, Stdio},
        time::Duration,
    };

    struct Fixture {
        home: PathBuf,
        child: Child,
    }

    impl Drop for Fixture {
        fn drop(&mut self) {
            let _ = self.child.kill();
            let _ = self.child.wait();
            let _ = fs::remove_dir_all(&self.home);
        }
    }

    fn start() -> (Fixture, BufReader<UnixStream>) {
        let home = PathBuf::from(format!(
            "/tmp/coder-voice-test-{:016x}",
            getrandom::u64().unwrap()
        ));
        fs::DirBuilder::new().mode(0o700).create(&home).unwrap();
        let lock = File::create(home.join("voice.lock")).unwrap();
        lock.try_lock().unwrap();
        let (peer, first) = UnixStream::pair().unwrap();
        peer.set_read_timeout(Some(Duration::from_secs(45)))
            .unwrap();
        let child = Command::new(env!("CARGO_BIN_EXE_coder-voice"))
            .arg("daemon")
            .arg(&home)
            .stdin(Stdio::from(lock))
            .stdout(Stdio::from(OwnedFd::from(first)))
            .stderr(Stdio::null())
            .spawn()
            .unwrap();
        (Fixture { home, child }, BufReader::new(peer))
    }

    fn read(stream: &mut BufReader<UnixStream>) -> Value {
        let mut line = String::new();
        stream.read_line(&mut line).unwrap();
        serde_json::from_str(&line).unwrap()
    }

    fn open(f: &Fixture) -> BufReader<UnixStream> {
        let peer = UnixStream::connect(f.home.join("voice/service.sock")).unwrap();
        peer.set_read_timeout(Some(Duration::from_secs(45)))
            .unwrap();
        BufReader::new(peer)
    }

    fn request(
        s: &mut BufReader<UnixStream>,
        hello: Value,
        f: &Fixture,
        model: PathBuf,
        isolate: PathBuf,
        hash: Option<&str>,
    ) -> String {
        assert_eq!(hello["version"], 1);
        let ticket = hello["ticket"].as_str().unwrap();
        let packet = json!({"ticket":ticket,"body":{"version":1,"model":model,"sha1":hash,
            "isolate":isolate,"language":"auto","partial_ms":0,"pause_ms":700,
            "silence_stop_ms":0,"bindings":{"commands":{}},"input_wav":f.home.join("silence.wav")}});
        writeln!(s.get_mut(), "{packet}").unwrap();
        ticket.to_owned()
    }

    #[test]
    fn daemon_reserves_bootstrap_and_reports_damage_to_its_owner() {
        let (f, mut first) = start();
        let model = f.home.join("damaged");
        fs::write(&model, b"damaged").unwrap();
        let hello = read(&mut first);
        let ticket = request(&mut first, hello, &f, model.clone(), model, Some("bad"));
        let result = read(&mut first);
        assert_eq!(result["ticket"], ticket);
        assert_eq!(result["body"]["type"], "model_damaged");
        assert!(
            File::open(f.home.join("voice.lock"))
                .unwrap()
                .try_lock()
                .is_err()
        );
    }

    #[test]
    #[ignore = "requires CODER_TEST_ISOLATOR and CODER_TEST_WHISPER local weights"]
    fn native_handoff_and_model_change() {
        let (f, mut first) = start();
        let spec = hound::WavSpec {
            channels: 1,
            sample_rate: 16000,
            bits_per_sample: 16,
            sample_format: hound::SampleFormat::Int,
        };
        let mut writer = hound::WavWriter::create(f.home.join("silence.wav"), spec).unwrap();
        for _ in 0..16000 {
            writer.write_sample(0i16).unwrap();
        }
        writer.finalize().unwrap();
        let model = PathBuf::from(std::env::var_os("CODER_TEST_WHISPER").unwrap());
        let isolate = PathBuf::from(std::env::var_os("CODER_TEST_ISOLATOR").unwrap());
        let hello = read(&mut first);
        let old = request(&mut first, hello, &f, model.clone(), isolate.clone(), None);
        assert_eq!(read(&mut first)["body"]["type"], "recording");
        assert_eq!(read(&mut open(&f)), json!({"version":1,"ticket":null}));
        drop(first);
        // Each attempt is fresh. Refusal never grants a delayed recording.
        let until = std::time::Instant::now() + Duration::from_secs(15);
        let (mut second, hello) = loop {
            assert!(std::time::Instant::now() < until, "cleanup did not finish");
            let mut peer = open(&f);
            let hello = read(&mut peer);
            if hello["ticket"].is_string() {
                break (peer, hello);
            }
            std::thread::sleep(Duration::from_millis(10));
        };
        let new = request(&mut second, hello, &f, model, isolate.clone(), None);
        assert_ne!(old, new);
        assert_eq!(read(&mut second)["body"]["type"], "recording");
        writeln!(second.get_mut(), "{}", json!({"ticket":old,"body":"Stop"})).unwrap();
        for _ in 0..2 {
            assert_eq!(read(&mut second)["body"]["type"], "level");
        }
        writeln!(second.get_mut(), "{}", json!({"ticket":new,"body":"Stop"})).unwrap();
        loop {
            let reply = read(&mut second);
            assert_eq!(reply["ticket"], new);
            if reply["body"]["type"] == "final" {
                break;
            }
            assert_eq!(reply["body"]["type"], "level");
        }
        let different = f.home.join("replacement");
        fs::write(&different, b"bad weights").unwrap();
        let mut third = open(&f);
        let hello = read(&mut third);
        request(&mut third, hello, &f, different, isolate, Some("bad"));
        assert_eq!(read(&mut third)["body"]["type"], "model_damaged");
    }
}
