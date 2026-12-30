//! Private, single-recording connections shared by Coder and its voice service.

// Rust guideline compliant 2026-08-12

use anyhow::{Result, ensure};
use nix::unistd::Uid;
use serde::{Deserialize, Serialize, de::DeserializeOwned};
use std::{
    fs,
    io::{BufRead, Read, Write},
    os::unix::{
        fs::{DirBuilderExt, FileTypeExt, MetadataExt},
        net::UnixStream,
    },
    path::{Path, PathBuf},
    time::Duration,
};

pub const VERSION: u32 = 1;
pub const HANDSHAKE: Duration = Duration::from_secs(5);
// Includes the entire replacement transcript and the configured command map.
const MAX_FRAME: u64 = 4 * 1024 * 1024;

#[derive(Debug, Serialize, Deserialize)]
pub struct Hello {
    pub version: u32,
    /// A missing ticket means this attempt lost contention. Never enqueue it.
    pub ticket: Option<String>,
}

#[derive(Serialize, Deserialize)]
pub struct Packet<T> {
    pub ticket: String,
    pub body: T,
}

#[derive(Serialize, Deserialize)]
pub struct Request {
    pub version: u32,
    pub model: PathBuf,
    pub sha1: Option<String>,
    pub isolate: PathBuf,
    pub language: String,
    pub partial_ms: u64,
    pub pause_ms: u64,
    pub silence_stop_ms: u64,
    pub bindings: serde_json::Value,
    pub input_wav: Option<PathBuf>,
}

#[derive(Debug, Serialize, Deserialize)]
pub enum Control {
    Stop,
}

pub fn send<T: Serialize>(mut socket: &UnixStream, value: &T) -> Result<()> {
    let mut bytes = serde_json::to_vec(value)?;
    bytes.push(b'\n');
    ensure!(bytes.len() as u64 <= MAX_FRAME, "Voice message too large");
    socket.write_all(&bytes)?;
    Ok(())
}

pub fn read<T: DeserializeOwned>(reader: &mut impl BufRead) -> Result<T> {
    let mut bytes = Vec::new();
    reader.take(MAX_FRAME).read_until(b'\n', &mut bytes)?;
    ensure!(
        bytes.last() == Some(&b'\n'),
        "Voice connection closed or message too large"
    );
    Ok(serde_json::from_slice(&bytes)?)
}

pub fn authenticate(socket: &UnixStream) -> Result<()> {
    #[cfg(target_os = "macos")]
    let uid = nix::unistd::getpeereid(socket)?.0.as_raw();
    #[cfg(target_os = "linux")]
    let uid =
        nix::sys::socket::getsockopt(socket, nix::sys::socket::sockopt::PeerCredentials)?.uid();
    ensure!(
        uid == Uid::effective().as_raw(),
        "Unexpected voice socket owner"
    );
    socket.set_nonblocking(false)?;
    // Only admitted connections exchange more than one small hello.
    Ok(())
}

pub fn endpoint(home: &Path) -> Result<PathBuf> {
    use sha2::{Digest, Sha256};
    let root = home.canonicalize()?;
    let mut dir = root.join("voice");
    // Leave room for the terminator in macOS sockaddr_un.
    if dir.join("service.sock").as_os_str().len() > 96 {
        let key = Sha256::digest(root.as_os_str().as_encoded_bytes())
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect::<String>();
        dir = PathBuf::from(format!(
            "/tmp/coder-voice-{}-{}",
            Uid::effective(),
            &key[..32]
        ));
    }
    match fs::DirBuilder::new().mode(0o700).create(&dir) {
        Err(e) if e.kind() != std::io::ErrorKind::AlreadyExists => return Err(e.into()),
        _ => {}
    }
    let meta = dir.symlink_metadata()?;
    ensure!(
        meta.is_dir() && meta.uid() == Uid::effective().as_raw() && meta.mode() & 0o077 == 0,
        "Voice socket directory must be private"
    );
    Ok(dir.join("service.sock"))
}

pub fn identity(path: &Path) -> Result<Option<(u64, u64)>> {
    let meta = match path.symlink_metadata() {
        Ok(meta) => meta,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(e.into()),
    };
    ensure!(
        meta.file_type().is_socket() && meta.uid() == Uid::effective().as_raw(),
        "Refusing unexpected voice socket path"
    );
    Ok(Some((meta.dev(), meta.ino())))
}
