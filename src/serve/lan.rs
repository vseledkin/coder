//! Authenticate local SDP with a one-use QR invitation and a device key.

// Rust guideline compliant 2026-08-12

mod dashboard;

use super::{Event, Store, SyncSender, peer};
use anyhow::{Context, Result, anyhow, ensure};
use base64::{Engine, engine::general_purpose::STANDARD};
use dashboard::{Action, Dashboard, Screen};
use qrcode::{QrCode, render::unicode::Dense1x2};
use ring::aead::{self, Aad, LessSafeKey, Nonce, UnboundKey};
use serde_json::json;
use std::{
    io::{self, IsTerminal},
    net::{Ipv4Addr, UdpSocket},
    thread,
    time::{Duration, Instant},
};
use tokio::{
    io::{AsyncReadExt, AsyncWriteExt},
    net::{TcpListener, TcpStream},
    sync::{mpsc, oneshot},
    time::timeout,
};
use uuid::Uuid;

// The port must survive a host restart so the phone can use its saved endpoint.
const PORT: u16 = 43873;
const QR_LIFETIME: Duration = Duration::from_secs(300);
const HANDSHAKE: Duration = Duration::from_secs(20);
const OFFER: &[u8] = b"coder.v2.offer";
const ANSWER: &[u8] = b"coder.v2.answer";
type Secret = [u8; 32];

fn random<const N: usize>() -> Result<[u8; N]> {
    let mut bytes = [0; N];
    getrandom::fill(&mut bytes).map_err(|_| anyhow!("Secure random source unavailable"))?;
    Ok(bytes)
}

fn hex_code(digest: &[u8]) -> String {
    digest.iter().take(4).map(|b| format!("{b:02x}")).collect()
}

fn key(secret: &Secret) -> Result<LessSafeKey> {
    Ok(LessSafeKey::new(
        UnboundKey::new(&aead::AES_256_GCM, secret).map_err(|_| anyhow!("Invalid key"))?,
    ))
}

// CryptoKit combined box: 12-byte random nonce, ciphertext and 16-byte tag.
fn seal(secret: &Secret, aad: &[u8], mut body: Vec<u8>) -> Result<Vec<u8>> {
    let nonce = random()?;
    key(secret)?
        .seal_in_place_append_tag(
            Nonce::assume_unique_for_key(nonce),
            Aad::from(aad),
            &mut body,
        )
        .map_err(|_| anyhow!("Cannot protect signaling"))?;
    Ok([nonce.as_slice(), &body].concat())
}

fn open(secret: &Secret, aad: &[u8], mut frame: Vec<u8>) -> Result<String> {
    ensure!(frame.len() >= 29, "Short envelope");
    let (nonce, bytes) = frame.split_at_mut(12);
    let plain = key(secret)?
        .open_in_place(
            Nonce::try_assume_unique_for_key(nonce).map_err(|_| anyhow!("Invalid nonce"))?,
            Aad::from(aad),
            bytes,
        )
        .map_err(|_| anyhow!("Invalid envelope"))?;
    Ok(std::str::from_utf8(plain)?.to_owned())
}

#[cfg(target_os = "macos")]
mod vault {
    use super::*;
    use security_framework::passwords::{
        delete_generic_password, get_generic_password, set_generic_password,
    };
    const SERVICE: &str = "coder.serve.lan.v2";
    pub(super) fn load(pair: &str) -> Result<Option<Secret>> {
        match get_generic_password(SERVICE, pair) {
            Ok(value) => Ok(Some(
                value.try_into().map_err(|_| anyhow!("Invalid pairing"))?,
            )),
            Err(e) if e.code() == -25300 => Ok(None), // errSecItemNotFound
            Err(_) => Err(anyhow!("Unlock the login Keychain to use Coder pairing")),
        }
    }
    pub(super) fn save(pair: &str, key: &Secret) -> Result<()> {
        Ok(set_generic_password(SERVICE, pair, key)?)
    }
    pub(super) fn revoke(pair: &str) -> Result<()> {
        Ok(delete_generic_password(SERVICE, pair)?)
    }
}

// Non-Apple hosts can test the link but never persist a device key to disk.
#[cfg(not(target_os = "macos"))]
mod vault {
    use super::*;
    pub(super) fn load(_: &str) -> Result<Option<Secret>> {
        Ok(None)
    }
    pub(super) fn save(_: &str, _: &Secret) -> Result<()> {
        Ok(())
    }
    pub(super) fn revoke(_: &str) -> Result<()> {
        Ok(())
    }
}

pub(super) enum Activity {
    Connection(bool),
    Message(&'static str),
}

pub(super) struct Console {
    pub(super) log: mpsc::Sender<Activity>,
    // Restore on every return from the host loop, including storage failures.
    _restore: dashboard::Restore,
}

struct Check {
    code: String,
    until: Instant,
    answer: oneshot::Sender<String>,
}

fn approved(input: &str, code: &str, until: Instant) -> bool {
    input == code && Instant::now() < until
}

struct HostKey {
    pair: String,
    device: Option<Secret>,
    invitation: Option<(Instant, Secret)>,
    address: Ipv4Addr,
}

impl HostKey {
    fn display(&mut self, manual: bool, board: &mut Dashboard) -> Result<()> {
        self.dismiss(board);
        board.paired = self.device.is_some();
        if board.paired && !manual {
            return Ok(());
        }
        let secret = random::<32>()?;
        let value = json!({"v":2,"pair":self.pair,"key":STANDARD.encode(secret),"host":self.address.to_string(),"port":PORT});
        let code = QrCode::new(serde_json::to_vec(&value)?)
            .map_err(|_| anyhow!("Cannot encode invitation"))?
            .render::<Dense1x2>()
            .module_dimensions(1, 1)
            .build();
        let now = Instant::now();
        self.invitation = Some((now, secret));
        board.qr = Some((code, now + QR_LIFETIME));
        Ok(())
    }

    fn dismiss(&mut self, board: &mut Dashboard) {
        self.invitation = None;
        board.home();
    }

    async fn negotiate(
        &mut self,
        mut socket: TcpStream,
        checks: &mpsc::Sender<Check>,
    ) -> Result<peer::Peer> {
        let challenge = random::<32>()?;
        let frame = timeout(HANDSHAKE, async {
            socket.write_all(&challenge).await?;
            let len = socket.read_u32().await? as usize;
            ensure!(
                (29..=super::FRAME + 28).contains(&len),
                "Invalid offer length"
            );
            let mut bytes = vec![0; len];
            socket.read_exact(&mut bytes).await?;
            Ok::<_, anyhow::Error>(bytes)
        })
        .await??;
        let aad = [OFFER, &challenge].concat();
        let (offer, request_key, next_key) = if let Some((device, sdp)) = self
            .device
            .and_then(|k| open(&k, &aad, frame.clone()).ok().map(|s| (k, s)))
        {
            (sdp, device, device)
        } else {
            let (created, invitation) = self.invitation.context("Not paired")?;
            ensure!(created.elapsed() < QR_LIFETIME, "Expired invitation");
            let sdp = open(&invitation, &aad, frame)?;
            self.invitation = None;
            // Bind the human confirmation to the exact phone offer, including
            // its ephemeral DTLS fingerprint. Never print a key or SDP.
            let digest = ring::digest::digest(&ring::digest::SHA256, sdp.as_bytes());
            let code = hex_code(digest.as_ref());
            let until = (Instant::now() + Duration::from_secs(45)).min(created + QR_LIFETIME);
            let (answer, reply) = oneshot::channel();
            checks
                .try_send(Check {
                    code: code.clone(),
                    until,
                    answer,
                })
                .map_err(|_| anyhow!("No pairing display"))?;
            let input = tokio::time::timeout_at(until.into(), reply).await??;
            ensure!(approved(&input, &code, until), "Pairing denied");
            (sdp, invitation, random()?)
        };
        // An existing phone can reconnect while a replacement QR is open.
        let peer = peer::answer(&offer).await?;
        let payload = serde_json::to_vec(
            &json!({"pair":self.pair,"key":STANDARD.encode(next_key),"sdp":peer.sdp}),
        )?;
        let answer = seal(&request_key, &[ANSWER, &challenge].concat(), payload)?;
        if self.device != Some(next_key) {
            vault::save(&self.pair, &next_key)?;
            self.device = Some(next_key);
        }
        timeout(HANDSHAKE, async {
            socket.write_u32(answer.len() as u32).await?;
            socket.write_all(&answer).await
        })
        .await??;
        self.invitation = None;
        Ok(peer)
    }
}

async fn relay(mut peer: peer::Peer, generation: u64, tx: SyncSender<Event>) {
    let (out, mut rx) = mpsc::channel(128);
    if tx.try_send(Event::Connected(generation, out)).is_err() {
        peer.close().await;
        return;
    }
    loop {
        tokio::select! {
            bytes=peer.incoming.recv()=>{
                let Some(bytes)=bytes else {break};
                if tx.try_send(Event::Input(generation,bytes)).is_err(){break;}
            }
            reply=rx.recv()=>{
                let Some(bytes)=reply else {break};
                if peer.send(bytes).await.is_err(){break;}
            }
        }
    }
    let _ = tx.try_send(Event::Disconnected(generation));
    peer.close().await;
}

enum Step {
    Control(Action),
    Expired,
    Peer(Option<peer::Peer>),
}

// Keep input, log updates and resizing live even while a TCP client stalls.
// A fresh one-shot reply channel ties confirmation to exactly one offer.
async fn next(
    listener: &TcpListener,
    host: &mut HostKey,
    activity: &mut mpsc::Receiver<Activity>,
    screen: &mut Screen,
    board: &mut Dashboard,
) -> Result<Step> {
    let expires = host.invitation.map(|(start, _)| start + QR_LIFETIME);
    let (checks, mut prompts) = mpsc::channel(1);
    let mut approval = None;
    let connection = async {
        let (socket, _) = listener.accept().await?;
        // Never expose signaling errors to the terminal or remote peers.
        Ok::<_, io::Error>(host.negotiate(socket, &checks).await.ok())
    };
    tokio::pin!(connection);
    let mut input = tokio::time::interval(Duration::from_millis(40));
    input.set_missed_tick_behavior(tokio::time::MissedTickBehavior::Skip);
    let mut clock = tokio::time::interval(Duration::from_secs(1));
    loop {
        tokio::select! {
            result = &mut connection => return Ok(Step::Peer(result?)),
            Some(check) = prompts.recv() => {
                board.confirm(check.code,check.until);
                approval = Some(check.answer);
            }
            Some(event) = activity.recv() => match event {
                Activity::Connection(online) => board.connection(online),
                Activity::Message(message) => board.record(message),
            },
            _ = input.tick() => {
                match screen.poll(board)? {
                    Some(Action::Verify(code)) => {
                        if let Some(answer) = approval.take() { let _ = answer.send(code); }
                    }
                    Some(action) => return Ok(Step::Control(action)),
                    None => continue,
                }
            }
            _ = clock.tick() => {
                if board.qr.is_some() && expires.is_some_and(|at| Instant::now() >= at) {
                    return Ok(Step::Expired);
                }
                if board.qr.is_none() && approval.is_none() { continue; }
            }
        }
        screen.draw(board)?;
    }
}

async fn listen(
    listener: std::net::TcpListener,
    host: &mut HostKey,
    tx: SyncSender<Event>,
    mut activity: mpsc::Receiver<Activity>,
    bash: bool,
) -> Result<Event> {
    let listener = TcpListener::from_std(listener)?;
    let mut screen = Screen::new()?;
    let mut board = Dashboard::new(host.device.is_some(), bash);
    host.display(false, &mut board)?;
    let mut generation = 0u64;
    loop {
        screen.draw(&board)?;
        let previous = host.device;
        let showing = host.invitation.is_some();
        let step = next(&listener, host, &mut activity, &mut screen, &mut board).await?;
        board.paired = host.device.is_some();
        match step {
            Step::Control(Action::Quit) => return Ok(Event::Exit),
            Step::Control(Action::Revoke) => {
                if host.device.is_some() {
                    vault::revoke(&host.pair)?;
                }
                return Ok(Event::Revoke);
            }
            Step::Control(Action::Pair) => {
                board.notice = None;
                host.display(true, &mut board)?;
            }
            Step::Control(Action::Hide) => host.dismiss(&mut board),
            Step::Expired => {
                board.notice = None;
                host.display(false, &mut board)?;
            }
            Step::Peer(Some(peer)) => {
                host.dismiss(&mut board);
                if previous != host.device {
                    board.record("iPhone paired.");
                }
                generation += 1;
                tokio::spawn(relay(peer, generation, tx.clone()));
            }
            Step::Peer(None) if !showing || host.invitation.is_some() => (),
            Step::Peer(None) | Step::Control(Action::Deny) => {
                let message = "Pairing not completed.";
                board.record(message);
                board.notice = Some(message);
                host.display(false, &mut board)?;
            }
            Step::Control(Action::Verify(_)) => {
                unreachable!("Verification is handled by the offer's private channel")
            }
        }
    }
}

fn lan_address() -> Result<Ipv4Addr> {
    // Ask the routing table for the local address. No datagram is sent.
    let socket = UdpSocket::bind((Ipv4Addr::UNSPECIFIED, 0))?;
    socket.connect((Ipv4Addr::new(192, 0, 2, 1), 9))?;
    match socket.local_addr()?.ip() {
        std::net::IpAddr::V4(ip) => Ok(ip),
        _ => anyhow::bail!("Use --bind LAN_IPV4"),
    }
}

pub(super) fn start(
    root: Store,
    bind: Option<Ipv4Addr>,
    bash: bool,
    tx: SyncSender<Event>,
) -> Result<Console> {
    ensure!(
        io::stdin().is_terminal() && io::stderr().is_terminal(),
        "LAN pairing requires a local terminal; use --stdio for a local protocol client"
    );
    let address = match bind {
        Some(ip) => ip,
        None => lan_address().context("Set --bind to a local IPv4 address")?,
    };
    ensure!(
        address.is_private() || address.is_loopback() || address.is_link_local(),
        "Select a private local interface with --bind"
    );
    let listener = std::net::TcpListener::bind((address, PORT))?;
    listener.set_nonblocking(true)?;
    let pair = match root.read::<Option<String>>("pair.json", None)? {
        Some(id) => Uuid::parse_str(&id)?.to_string(),
        None => {
            let id = Uuid::new_v4().to_string();
            root.write("pair.json", &serde_json::to_vec(&id)?)?;
            id
        }
    };
    let mut host = HostKey {
        device: vault::load(&pair)?,
        pair,
        invitation: None,
        address,
    };
    let runtime = tokio::runtime::Builder::new_multi_thread()
        .worker_threads(2)
        .enable_all()
        .build()?;
    let (log, activity) = mpsc::channel(64);
    // Restore the normal terminal on Ctrl-C, even during approval or signaling.
    let mut signals = signal_hook::iterator::Signals::new([
        signal_hook::consts::SIGINT,
        signal_hook::consts::SIGTERM,
        signal_hook::consts::SIGHUP,
    ])?;
    let restore = dashboard::Restore::enter()?;
    let (stop, stopped) = oneshot::channel();
    thread::spawn(move || {
        if signals.forever().next().is_some() {
            let _ = stop.send(());
        }
    });
    thread::spawn(move || {
        let result = runtime.block_on(async {
            tokio::select! {
                result = listen(listener, &mut host, tx.clone(), activity, bash) => result,
                _ = stopped => Ok(Event::Exit),
            }
        });
        let _ = tx.send(result.unwrap_or(Event::Failed));
    });
    Ok(Console {
        log,
        _restore: restore,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::{BufRead, Write};
    use std::process::{Command, Stdio};
    use wait_timeout::ChildExt;

    #[test]
    fn pairing_screen() -> Result<()> {
        let mut rows = Vec::new();
        for paired in [false, true] {
            for manual in [false, true] {
                let mut host = HostKey {
                    pair: Uuid::new_v4().to_string(),
                    device: paired.then_some(random()?),
                    invitation: None,
                    address: Ipv4Addr::LOCALHOST,
                };
                let mut board = Dashboard::new(paired, false);
                host.display(manual, &mut board)?;
                let mut screen =
                    ratatui::Terminal::new(ratatui::backend::TestBackend::new(120, 48))?;
                screen.draw(|frame| board.render(frame))?;
                let text = screen
                    .backend()
                    .buffer()
                    .content
                    .iter()
                    .map(|cell| cell.symbol())
                    .collect::<String>();
                let qr = text.contains("Private QR") && text.contains('█');
                let logs = text.contains("Activity") && text.contains("LAN host ready.");
                let offered = host.invitation.is_some();
                host.dismiss(&mut board);
                screen.draw(|frame| board.render(frame))?;
                let restored = qr
                    && !screen
                        .backend()
                        .buffer()
                        .content
                        .iter()
                        .any(|cell| matches!(cell.symbol(), "█" | "▄" | "▀"));
                rows.push(
                    [
                        paired,
                        manual,
                        qr,
                        logs,
                        offered,
                        restored,
                        host.invitation.is_some(),
                    ]
                    .map(u8::from),
                );
                ensure!(
                    qr == (!paired || manual)
                        && qr == offered
                        && logs
                        && restored == qr
                        && host.invitation.is_none(),
                    "Unexpected invitation lifecycle"
                );
            }
        }
        crate::receipts::observe("phoneDisplay.json", &rows);
        Ok(())
    }

    #[test]
    fn dashboard_controls() -> Result<()> {
        use crossterm::event::{
            KeyCode::{self, Char, End, Enter, Esc, Tab, Up},
            KeyEvent, KeyModifiers,
        };
        use ratatui::{Terminal, backend::TestBackend, layout::Rect};
        let full = Rect::new(0, 0, 80, 24);
        let small = Rect::new(0, 0, 80, 7);
        let key = |board: &mut Dashboard, c: KeyCode, area| {
            board.key(KeyEvent::new(c, KeyModifiers::NONE), area)
        };
        let mut rows = Vec::new();
        let mut board = Dashboard::new(true, false);
        // Start with six rows including the startup event. Three fit on screen.
        for msg in ["alpha", "bravo", "charlie", "delta", "echo"] {
            board.record(msg);
        }
        let mut term = Terminal::new(TestBackend::new(80, 7))?;
        for input in [None, Some(Up), None, Some(End)] {
            if let Some(c) = input {
                key(&mut board, c, small);
            } else if !rows.is_empty() {
                board.record("foxtrot");
            }
            term.draw(|f| board.render(f))?;
            let text = term
                .backend()
                .buffer()
                .content
                .iter()
                .map(|cell| cell.symbol())
                .collect::<String>();
            rows.push(
                [
                    "Activity", "PAUSED", "bravo", "charlie", "delta", "echo", "foxtrot",
                ]
                .map(|s| u8::from(text.contains(s)))
                .to_vec(),
            );
        }
        for paired in [false, true] {
            for confirm in [false, true] {
                let mut view = Dashboard::new(paired, false);
                let prompt = key(&mut view, Char('r'), full);
                let confirm_key = if confirm { Char('y') } else { Esc };
                let result = key(&mut view, confirm_key, full);
                rows.push(vec![
                    paired as u8,
                    confirm as u8,
                    matches!(prompt, Some(Action::Revoke)) as u8,
                    matches!(result, Some(Action::Revoke)) as u8,
                ]);
            }
        }
        for (input, expired) in [
            ("ABCD1234", false),
            ("abcd1235", false),
            ("abcd1234", true),
            ("abcd", false),
        ] {
            let code = "abcd1234";
            let until = Instant::now() + Duration::from_secs(if expired { 0 } else { 45 });
            board.confirm(code.into(), until);
            for c in input.chars() {
                key(&mut board, Char(c), full);
            }
            ensure!(
                key(&mut board, Enter, small).is_none(),
                "Approved without a visible prompt"
            );
            let sent = key(&mut board, Enter, full);
            let accepted =
                matches!(&sent,Some(Action::Verify(answer)) if approved(answer,code,until));
            rows.push(vec![sent.is_some() as u8, accepted as u8]);
        }
        ensure!(
            matches!(key(&mut board, Esc, full), Some(Action::Deny)),
            "Escape must deny"
        );
        board.home();
        key(&mut board, Tab, full);
        key(&mut board, Enter, full);
        ensure!(
            key(&mut board, Char('y'), small).is_none(),
            "Hidden revocation"
        );
        key(&mut board, Esc, full);
        ensure!(
            key(&mut board, Char('y'), full).is_none(),
            "Stale confirmation"
        );
        ensure!(
            matches!(key(&mut board, Char('p'), full), Some(Action::Pair)),
            "Missing Pair action"
        );
        ensure!(
            matches!(key(&mut board, Char('q'), full), Some(Action::Quit)),
            "Missing Quit action"
        );
        crate::receipts::observe("phoneDashboard.json", &rows);
        Ok(())
    }

    // Forward the real Swift client's frames to an isolated real CLI. The test
    // provider accepts only one request; neither credentials nor a Mac pairing
    // are needed. Keep the bridge out of production builds.
    async fn session(peer: &mut peer::Peer) -> Result<()> {
        use std::io::BufReader;
        let cli = std::env::var_os("CODER_PROBE_BINARY").context("Set CODER_PROBE_BINARY")?;
        let root = tempfile::tempdir()?;
        let work = root.path().join("project");
        std::fs::create_dir(&work)?;
        let server =
            tiny_http::Server::http("127.0.0.1:0").map_err(|_| anyhow!("Loopback unavailable"))?;
        let url = format!("http://{}", server.server_addr());
        let mut host = Command::new(cli)
            .env_clear()
            .env("PATH", "/usr/bin:/bin")
            .env("HOME", root.path())
            .env("CODER_HOME", root.path().join("fixture"))
            .env("CODER_AUTH_BASE", &url)
            .current_dir(work)
            .args(["--api-base", &url, "--auth", "none", "serve", "--stdio"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()?;
        let mut input = host.stdin.take().context("Missing CLI input")?;
        let output = host.stdout.take().context("Missing CLI output")?;
        let (tx, mut rx) = mpsc::channel(16);
        thread::spawn(move || {
            for line in BufReader::new(output).lines().map_while(Result::ok) {
                if tx.blocking_send(line.into_bytes()).is_err() {
                    break;
                }
            }
        });
        let provider = thread::spawn(move || -> Result<()> {
            let mut req = server
                .recv_timeout(IO_WAIT)?
                .context("Missing native model request")?;
            let body: serde_json::Value = serde_json::from_reader(req.as_reader())?;
            ensure!(
                body["input"].to_string().contains("Привет"),
                "Wrong model input"
            );
            let answer = json!({"status":"completed","output":[{"type":"message","role":"assistant","content":[{"type":"output_text","text":"Hello ✓"}]}]});
            req.respond(
                tiny_http::Response::from_string(answer.to_string()).with_header(
                    tiny_http::Header::from_bytes("Content-Type", "application/json")
                        .expect("static header"),
                ),
            )?;
            Ok(())
        });
        loop {
            tokio::select! {
                Some(frame) = peer.incoming.recv() => {
                    input.write_all(&frame)?;
                    input.write_all(b"\n")?;
                }
                Some(reply) = rx.recv() => {
                    let body:serde_json::Value=serde_json::from_slice(&reply)?;
                    peer.send(reply).await?;
                    if body["type"]=="seen" {break;}
                }
                else=>anyhow::bail!("Disconnected before receipt"),
            }
        }
        drop(input);
        ensure!(
            host.wait_timeout(IO_WAIT)?.is_some_and(|s| s.success()),
            "CLI shutdown failed"
        );
        provider.join().map_err(|_| anyhow!("Provider failed"))??;
        Ok(())
    }

    const IO_WAIT: Duration = Duration::from_secs(10);

    #[tokio::test]
    async fn authenticated_signaling() -> Result<()> {
        let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).await?;
        let addr = listener.local_addr()?;
        let key = random()?;
        let mut host = HostKey {
            pair: Uuid::new_v4().to_string(),
            device: Some(key),
            invitation: None,
            address: Ipv4Addr::LOCALHOST,
        };
        let (checks, _rx) = mpsc::channel(1);
        // A previous connection's valid frame must never authenticate a new offer.
        let replay = seal(
            &key,
            &[OFFER, &random::<32>()?].concat(),
            b"not an SDP".to_vec(),
        )?;
        let mut client = TcpStream::connect(addr).await?;
        let (socket, _) = listener.accept().await?;
        client.write_u32(u32::try_from(replay.len())?).await?;
        client.write_all(&replay).await?;
        let error = host
            .negotiate(socket, &checks)
            .await
            .err()
            .context("Accepted replay")?;
        ensure!(
            error.to_string() == "Not paired",
            "Reached SDP processing without authentication"
        );
        // Optional cross-repository check. The probe gets an ephemeral test key
        // through a private pipe, never through argv, a file, or the Keychain.
        if let Some(path) = std::env::var_os("CODER_SWIFT_PROBE") {
            let mut child = Command::new(path)
                .stdin(Stdio::piped())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .spawn()?;
            let config = json!({"v":2,"host":"127.0.0.1","port":addr.port(),"pair":host.pair,"key":STANDARD.encode(key)});
            child
                .stdin
                .take()
                .context("No probe input")?
                .write_all(&serde_json::to_vec(&config)?)?;
            let result = timeout(Duration::from_secs(35),async {
                let mut peer = host.negotiate(listener.accept().await?.0,&checks).await?;
                let hello = peer.incoming.recv().await.context("Missing Swift hello")?;
                let value:serde_json::Value=serde_json::from_slice(&hello)?;
                ensure!(value["type"]=="hello" && value["v"]==2,"Invalid hello");
                let mut reply=serde_json::to_vec(&json!({"v":2,"type":"hello","id":value["id"],"body":{"home":"/","launch":"/","capabilities":[]}}))?;
                reply.resize(super::super::FRAME,b' ');
                peer.send(reply).await?;
                ensure!(peer.incoming.recv().await.as_deref()==Some("Received · ✓".as_bytes()),"Missing acknowledgment");
                peer.send(b"ok".to_vec()).await?;
                session(&mut peer).await?;
                let _ = peer.incoming.recv().await;
                peer.close().await;
                Ok::<_,anyhow::Error>(())
            }).await;
            let status = child.wait_timeout(Duration::from_secs(2))?;
            if status.is_none() {
                let _ = child.kill();
                let _ = child.wait();
            }
            result??;
            ensure!(status.is_some_and(|s| s.success()), "Swift interop failed");
            eprintln!("Swift RemoteClient + CryptoKit + WebRTC + native CLI turn passed");
        }
        Ok(())
    }
}
