//! Answers authenticated phone offers with one reliable, ordered WebRTC data channel.

// Rust guideline compliant 2026-08-12

use std::sync::{Arc, OnceLock, Weak};
use std::time::Duration;

use anyhow::{Result, anyhow, ensure};
use tokio::sync::{Mutex, mpsc, watch};
use tokio::time::timeout;
use webrtc::api::{APIBuilder, setting_engine::SettingEngine};
use webrtc::data_channel::RTCDataChannel;
use webrtc::peer_connection::RTCPeerConnection;
use webrtc::peer_connection::peer_connection_state::RTCPeerConnectionState;
use webrtc::peer_connection::sdp::session_description::RTCSessionDescription;

const LABEL: &str = "coder.v2";
const FRAME_LIMIT: usize = 65_536;
// Limit each direction to 2 MiB of pending application payloads.
const QUEUE_DEPTH: usize = 32;
// LAN signaling and writes should not depend on external servers. Allow extra
// time for the answer to reach the phone and for ICE, DTLS, SCTP and hello.
const IO_TIMEOUT: Duration = Duration::from_secs(10);
const HELLO_TIMEOUT: Duration = Duration::from_secs(30);

#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    Waiting,
    Ready,
    Closed,
}

struct Link {
    phase: watch::Sender<Phase>,
    // The connection owns the channel, whose callbacks hold the link.
    channel: OnceLock<Weak<RTCDataChannel>>,
    incoming: mpsc::WeakSender<Vec<u8>>,
}

impl Link {
    fn stop(&self) {
        self.phase.send_replace(Phase::Closed);
    }

    fn accept(self: &Arc<Self>, channel: &Arc<RTCDataChannel>) {
        if channel.label() != LABEL
            || !channel.ordered()
            || channel.max_packet_lifetime().is_some()
            || channel.max_retransmits().is_some()
            || self.channel.set(Arc::downgrade(channel)).is_err()
        {
            self.stop();
            return;
        }
        let link = Arc::clone(self);
        channel.on_close(Box::new(move || {
            link.stop();
            Box::pin(async {})
        }));
        let link = Arc::clone(self);
        channel.on_error(Box::new(move |_| {
            link.stop();
            Box::pin(async {})
        }));
        let link = Arc::clone(self);
        channel.on_message(Box::new(move |message| {
            if message.is_string || !valid_frame(&message.data) {
                link.stop();
            } else {
                link.receive(&message.data);
            }
            Box::pin(async {})
        }));
    }

    fn receive(&self, bytes: &[u8]) {
        // Only recognize the opening message type here. The host validates the
        // full envelope and authorizes requests before calling Peer::send.
        if *self.phase.borrow() == Phase::Waiting {
            let hello = serde_json::from_slice::<serde_json::Value>(bytes)
                .is_ok_and(|value| value["type"] == "hello" && value["v"] == 2);
            if !hello {
                self.stop();
                return;
            }
        }
        self.phase.send_if_modified(|phase| {
            if *phase == Phase::Closed {
                return false;
            }
            let previous = *phase;
            // Publish readiness before waking a receiver that might reply immediately.
            *phase = Phase::Ready;
            if !self
                .incoming
                .upgrade()
                .is_some_and(|tx| tx.try_send(bytes.to_vec()).is_ok())
            {
                *phase = Phase::Closed;
            }
            *phase != previous
        });
    }
}

fn valid_frame(bytes: &[u8]) -> bool {
    !bytes.is_empty() && bytes.len() <= FRAME_LIMIT && std::str::from_utf8(bytes).is_ok()
}

/// A complete answer and the corresponding phone transport.
pub(super) struct Peer {
    pub(super) sdp: String,
    pub(super) incoming: mpsc::Receiver<Vec<u8>>,
    link: Arc<Link>,
    writer: Mutex<()>,
}

impl Peer {
    /// Sends one binary frame after the phone's hello.
    ///
    /// # Errors
    /// Returns an error for invalid frames, unavailable channels or stalled writes.
    pub(super) async fn send(&self, bytes: Vec<u8>) -> Result<()> {
        ensure!(valid_frame(&bytes), "invalid phone frame");
        let result = timeout(IO_TIMEOUT, async {
            let _writer = self.writer.lock().await;
            ensure!(
                *self.link.phase.borrow() == Phase::Ready,
                "phone channel not ready"
            );
            let channel = self
                .link
                .channel
                .get()
                .and_then(Weak::upgrade)
                .ok_or_else(|| anyhow!("phone channel unavailable"))?;
            let len = bytes.len();
            ensure!(
                channel.buffered_amount().await <= QUEUE_DEPTH * FRAME_LIMIT - len,
                "phone send buffer full"
            );
            let written = channel
                .send(&bytes.into())
                .await
                .map_err(|_| anyhow!("phone send failed"))?;
            ensure!(written == len, "incomplete phone frame");
            Ok(())
        })
        .await
        .unwrap_or_else(|_| Err(anyhow!("phone send timed out")));
        if result.is_err() {
            self.link.stop();
        }
        result
    }

    /// Stops delivery and waits for bounded transport cleanup.
    pub(super) async fn close(&self) {
        self.link.stop();
        self.link.phase.closed().await;
    }
}

async fn connection() -> Result<RTCPeerConnection> {
    let mut settings = SettingEngine::default();
    // webrtc checks the actual leaf certificate against the SDP SHA-256
    // fingerprint before starting SCTP. Signaling authenticates the SDP itself.
    settings.disable_certificate_fingerprint_verification(false);
    settings.set_sctp_max_message_size_can_receive(FRAME_LIMIT as u32);
    #[cfg(test)]
    {
        settings.set_include_loopback_candidate(true);
        settings.set_ip_filter(Box::new(|ip| ip == std::net::Ipv4Addr::LOCALHOST));
        settings.set_ice_multicast_dns_mode(webrtc::ice::mdns::MulticastDnsMode::Disabled);
    }
    APIBuilder::new()
        .with_setting_engine(settings)
        .build()
        .new_peer_connection(Default::default())
        .await
        .map_err(|_| anyhow!("phone transport unavailable"))
}

fn validate(description: &RTCSessionDescription) -> Result<()> {
    let parsed = description
        .unmarshal()
        .map_err(|_| anyhow!("invalid phone SDP"))?;
    let [media] = parsed.media_descriptions.as_slice() else {
        anyhow::bail!("expected one phone media section");
    };
    let name = &media.media_name;
    ensure!(
        name.media == "application"
            && name.port.value > 0
            && name.protos == ["UDP", "DTLS", "SCTP"]
            && name.formats == ["webrtc-datachannel"],
        "expected a WebRTC data channel"
    );
    let mut fingerprints = parsed
        .attributes
        .iter()
        .chain(&media.attributes)
        .filter(|attribute| attribute.key == "fingerprint");
    let digest = fingerprints
        .next()
        .and_then(|attribute| attribute.value.as_deref())
        .and_then(|value| value.strip_prefix("sha-256 "))
        .ok_or_else(|| anyhow!("missing phone fingerprint"))?;
    ensure!(
        fingerprints.next().is_none()
            && digest.split(':').count() == 32
            && digest
                .split(':')
                .all(|octet| octet.len() == 2 && octet.bytes().all(|b| b.is_ascii_hexdigit())),
        "invalid phone fingerprint"
    );
    Ok(())
}

async fn gather(pc: &RTCPeerConnection, local: RTCSessionDescription) -> Result<String> {
    let mut gathered = pc.gathering_complete_promise().await;
    pc.set_local_description(local)
        .await
        .map_err(|_| anyhow!("cannot set local phone SDP"))?;
    let _ = gathered.recv().await;
    let local = pc
        .local_description()
        .await
        .ok_or_else(|| anyhow!("missing local phone SDP"))?;
    validate(&local)?;
    ensure!(
        local
            .sdp
            .lines()
            .any(|line| line.starts_with("a=candidate:"))
            && local.sdp.lines().any(|line| line == "a=end-of-candidates"),
        "incomplete phone ICE gathering"
    );
    Ok(local.sdp)
}

/// Answers a signaling-authenticated, data-only phone offer without trickle ICE.
///
/// # Errors
/// Rejects unsupported SDP, negotiation failures and incomplete or timed-out gathering.
pub(super) async fn answer(offer: &str) -> Result<Peer> {
    ensure!(offer.len() <= FRAME_LIMIT, "phone offer too large");
    let remote = RTCSessionDescription::offer(offer.to_owned())
        .map_err(|_| anyhow!("invalid phone offer"))?;
    validate(&remote)?;
    let pc = Arc::new(timeout(IO_TIMEOUT, connection()).await??);
    let (tx, incoming) = mpsc::channel(QUEUE_DEPTH);
    let (phase, mut status) = watch::channel(Phase::Waiting);
    let link = Arc::new(Link {
        phase,
        channel: OnceLock::new(),
        incoming: tx.downgrade(),
    });
    let state = Arc::clone(&link);
    pc.on_peer_connection_state_change(Box::new(move |next| {
        if matches!(
            next,
            RTCPeerConnectionState::Disconnected
                | RTCPeerConnectionState::Failed
                | RTCPeerConnectionState::Closed
        ) {
            state.stop();
        }
        Box::pin(async {})
    }));
    let state = Arc::clone(&link);
    pc.on_data_channel(Box::new(move |channel| {
        state.accept(&channel);
        Box::pin(async {})
    }));

    // This task owns the only persistent sender. Closing outside the callbacks
    // avoids waiting on WebRTC's own locks, including on negotiation cancellation.
    let transport = Arc::clone(&pc);
    let state = Arc::clone(&link);
    tokio::spawn(async move {
        tokio::select! {
            _ = tx.closed() => {},
            _ = async {
                let opened = status.wait_for(|phase| *phase != Phase::Waiting);
                let timed_out = timeout(HELLO_TIMEOUT, opened).await.is_err();
                if !timed_out {
                    let _ = status.wait_for(|phase| *phase == Phase::Closed).await;
                }
            } => {},
        }
        state.stop();
        drop(tx);
        let _ = timeout(IO_TIMEOUT, transport.close()).await;
        drop(status);
    });
    let sdp = timeout(IO_TIMEOUT, async {
        pc.set_remote_description(remote)
            .await
            .map_err(|_| anyhow!("unsupported phone offer"))?;
        let local = pc
            .create_answer(None)
            .await
            .map_err(|_| anyhow!("cannot answer phone offer"))?;
        gather(&pc, local).await
    })
    .await??;
    Ok(Peer {
        sdp,
        incoming,
        link,
        writer: Mutex::new(()),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use tokio::sync::oneshot;

    const HELLO: &[u8] =
        br#"{"v":2,"type":"hello","id":"00000000-0000-4000-8000-000000000001","body":{}}"#;

    async fn loopback_offer() -> Result<(RTCPeerConnection, Arc<RTCDataChannel>, String)> {
        let phone = connection().await?;
        let channel = phone.create_data_channel(LABEL, None).await?;
        let offer = gather(&phone, phone.create_offer(None).await?).await?;
        Ok((phone, channel, offer))
    }

    async fn apply_answer(phone: &RTCPeerConnection, peer: &Peer) -> Result<()> {
        let answer = RTCSessionDescription::answer(peer.sdp.clone())
            .map_err(|_| anyhow!("invalid loopback answer"))?;
        phone
            .set_remote_description(answer)
            .await
            .map_err(|_| anyhow!("loopback answer rejected"))
    }

    #[tokio::test]
    async fn webrtc_loopback_binary_hello_and_close() -> Result<()> {
        timeout(IO_TIMEOUT, async {
            let (phone, channel, offer) = loopback_offer().await?;
            let (opened, ready) = oneshot::channel();
            channel.on_open(Box::new(move || Box::pin(async move {
                let _ = opened.send(());
            })));
            let (reply, mut replies) = mpsc::channel(1);
            channel.on_message(Box::new(move |message| {
                let _ = reply.try_send(message);
                Box::pin(async {})
            }));
            let mut peer = answer(&offer).await?;
            apply_answer(&phone, &peer).await?;
            ready.await?;
            channel.send(&HELLO.into()).await?;
            assert_eq!(peer.incoming.recv().await.as_deref(), Some(HELLO));

            let mut response = br#"{"v":2,"type":"hello","id":"00000000-0000-4000-8000-000000000001","body":{"home":"/","launch":"/","capabilities":[]}}"#.to_vec();
            response.resize(FRAME_LIMIT, b' ');
            peer.send(response.clone()).await?;
            let received = replies.recv().await.ok_or_else(|| anyhow!("missing reply"))?;
            assert!(!received.is_string);
            assert!(received.data.as_ref() == response.as_slice());

            channel.send_text("{}").await?;
            assert!(peer.incoming.recv().await.is_none());
            peer.close().await;
            phone.close().await?;
            Ok(())
        }).await?
    }

    #[tokio::test]
    async fn webrtc_loopback_rejects_mismatched_fingerprint() -> Result<()> {
        // Finish before the hello deadline: lack of application traffic alone
        // must not pass this test if certificate verification is disabled.
        timeout(IO_TIMEOUT, async {
            let (phone, _channel, mut offer) = loopback_offer().await?;
            let prefix = "a=fingerprint:sha-256 ";
            let start = offer
                .find(prefix)
                .ok_or_else(|| anyhow!("missing fingerprint"))?
                + prefix.len();
            let replacement = if offer.as_bytes()[start] == b'0' {
                "1"
            } else {
                "0"
            };
            offer.replace_range(start..start + 1, replacement);
            let mut peer = answer(&offer).await?;
            apply_answer(&phone, &peer).await?;
            assert!(peer.incoming.recv().await.is_none());
            peer.close().await;
            phone.close().await?;
            Ok(())
        })
        .await?
    }
}
