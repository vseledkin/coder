//! Offers one picker shortcut to the existing LAN host, never a command channel.

// Rust guideline compliant 2026-08-12

use super::{Event, directory::Folder};
use crate::auth::Store;
use anyhow::{Context, Result, ensure};
use nix::unistd::Uid;
use std::{
    fs,
    io::ErrorKind,
    os::unix::fs::{FileTypeExt, MetadataExt, PermissionsExt, symlink},
    path::{Path, PathBuf},
    sync::mpsc::SyncSender,
    time::Duration,
};
use tokio::{
    io::{AsyncReadExt, AsyncWriteExt},
    net::{UnixListener, UnixStream},
    runtime::{Builder, Runtime},
    time::{sleep, timeout},
};

// Match the picker limit. EOF frames exactly one UTF-8 path; no options or handles.
const MAX_PATH: usize = 4096;
const ACK: &[u8; 2] = b"OK";
// Bound a stalled peer independently of the initial host startup window.
const EXCHANGE: Duration = Duration::from_secs(1);
const STARTUP: Duration = Duration::from_secs(3);
const RETRY: Duration = Duration::from_millis(40);
const SOCKET: &str = "join";

fn private_dir(path: &Path) -> Result<PathBuf> {
    let meta = path.symlink_metadata()?;
    let canonical = path.canonicalize()?;
    let resolved = canonical.symlink_metadata()?;
    ensure!(
        meta.is_dir()
            && resolved.is_dir()
            && (meta.dev(), meta.ino()) == (resolved.dev(), resolved.ino())
            && resolved.uid() == Uid::effective().as_raw()
            && resolved.mode() & 0o077 == 0,
        "Expected a private, owner-only phone directory"
    );
    Ok(canonical)
}

// Darwin's sun_path has 104 bytes including the terminator. Shorten only the
// spelling passed to the kernel, never move the socket or change process cwd.
fn address(dir: &Path) -> Result<(PathBuf, Option<tempfile::TempDir>)> {
    let path = dir.join(SOCKET);
    if path.as_os_str().len() < 104 {
        return Ok((path, None));
    }
    let temp = tempfile::Builder::new()
        .permissions(fs::Permissions::from_mode(0o700))
        .tempdir_in("/tmp")?;
    let alias = private_dir(temp.path())?.join("d");
    symlink(dir, &alias)?;
    Ok((alias.join(SOCKET), Some(temp)))
}

fn identity(path: &Path) -> Result<Option<(u64, u64)>> {
    match path.symlink_metadata() {
        Ok(meta) => {
            ensure!(
                meta.file_type().is_socket() && meta.uid() == Uid::effective().as_raw(),
                "Unexpected phone coordinator endpoint"
            );
            Ok(Some((meta.dev(), meta.ino())))
        }
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e.into()),
    }
}

pub(super) struct Guard {
    // Dropping the dedicated runtime cancels the accept loop and any pending read.
    runtime: Runtime,
    path: PathBuf,
    original: (u64, u64),
}

impl Drop for Guard {
    fn drop(&mut self) {
        if matches!(identity(&self.path), Ok(Some(id)) if id == self.original) {
            let _ = fs::remove_file(&self.path);
        }
    }
}

/// Starts the shortcut listener while the caller holds the exclusive host lock.
///
/// # Errors
/// Refuses unsafe endpoints, live listeners, and unconfirmed stale sockets.
pub(super) fn listen(root: &Store, sender: SyncSender<Event>) -> Result<Guard> {
    let dir = private_dir(&root.0)?;
    let path = dir.join(SOCKET);
    let (addr, _alias) = address(&dir)?;
    let runtime = Builder::new_multi_thread()
        .worker_threads(1)
        .enable_all()
        .build()?;
    let listener = runtime.block_on(async {
        if let Some(old) = identity(&path)? {
            let probe = timeout(EXCHANGE, UnixStream::connect(&addr)).await?;
            ensure!(
                matches!(probe, Err(e) if e.kind() == ErrorKind::ConnectionRefused)
                    && identity(&path)? == Some(old),
                "Cannot safely replace phone coordinator"
            );
            fs::remove_file(&path)?;
        }
        Ok::<_, anyhow::Error>(UnixListener::bind(&addr)?)
    })?;
    let guard = Guard {
        runtime,
        original: identity(&path)?.context("Missing phone coordinator socket")?,
        path,
    };
    fs::set_permissions(&guard.path, fs::Permissions::from_mode(0o600))?;
    guard.runtime.spawn(async move {
        loop {
            match listener.accept().await {
                Ok((stream, _)) => {
                    // Serialize small requests so stalled clients cannot accumulate tasks.
                    let _ = timeout(EXCHANGE, receive(stream, &sender)).await;
                }
                Err(_) => sleep(RETRY).await,
            }
        }
    });
    Ok(guard)
}

fn check_peer(stream: &UnixStream) -> Result<()> {
    ensure!(
        stream.peer_cred()?.uid() == Uid::effective().as_raw(),
        "Unexpected phone coordinator user"
    );
    Ok(())
}

async fn receive(mut stream: UnixStream, sender: &SyncSender<Event>) -> Result<()> {
    check_peer(&stream)?;
    let mut text = String::new();
    (&mut stream)
        .take((MAX_PATH + 1) as u64)
        .read_to_string(&mut text)
        .await?;
    ensure!(text.len() <= MAX_PATH, "Picker path too long");
    let path = PathBuf::from(text);
    ensure!(path.is_absolute(), "Expected an absolute picker path");
    let meta = path.symlink_metadata()?;
    // Apply the picker's own text, access, canonical path and identity checks.
    let folder = Folder {
        path,
        dev: meta.dev(),
        ino: meta.ino(),
    };
    folder.verify()?;
    sender
        .try_send(Event::Shortcut(folder.path))
        .map_err(|_| anyhow::anyhow!("Phone host busy"))?;
    stream.write_all(ACK).await?;
    Ok(())
}

async fn connect(path: &Path, addr: &Path) -> Result<UnixStream> {
    loop {
        if identity(path)?.is_some() {
            match UnixStream::connect(addr).await {
                Ok(stream) => return Ok(stream),
                Err(e)
                    if matches!(
                        e.kind(),
                        ErrorKind::NotFound | ErrorKind::ConnectionRefused | ErrorKind::WouldBlock
                    ) => {}
                Err(e) => return Err(e.into()),
            }
        }
        sleep(RETRY).await;
    }
}

/// Contributes a picker shortcut without transferring session or launch options.
///
/// # Errors
/// Fails if the local host cannot be authenticated or does not acknowledge enqueueing.
pub(super) fn join(root: &Store, launch: &Path) -> Result<()> {
    let text = launch.to_str().context("Invalid picker path")?;
    ensure!(
        launch.is_absolute() && text.len() <= MAX_PATH,
        "Invalid picker path"
    );
    let dir = private_dir(&root.0)?;
    let (addr, _alias) = address(&dir)?;
    Builder::new_current_thread()
        .enable_all()
        .build()?
        .block_on(async {
            let mut stream = timeout(STARTUP, connect(&dir.join(SOCKET), &addr))
                .await
                .context("No LAN phone coordinator available")??;
            check_peer(&stream)?;
            timeout(EXCHANGE, async {
                stream.write_all(text.as_bytes()).await?;
                stream.shutdown().await?;
                let mut reply = [0; ACK.len()];
                stream.read_exact(&mut reply).await?;
                ensure!(&reply == ACK, "Phone host rejected shortcut");
                Ok(())
            })
            .await
            .context("Phone coordinator did not respond")?
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{os::unix::net::UnixListener as LocalListener, sync::mpsc, thread};

    fn fixture() -> Result<(tempfile::TempDir, Store)> {
        let tmp = tempfile::Builder::new()
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir_in("/tmp")?;
        let root = Store(tmp.path().canonicalize()?);
        Ok((tmp, root))
    }

    #[test]
    fn startup_and_long_home_contribute_only_a_shortcut() -> Result<()> {
        let (_tmp, base) = fixture()?;
        let root = Store(base.0.join("a".repeat(110)));
        fs::create_dir(&root.0)?;
        fs::set_permissions(&root.0, fs::Permissions::from_mode(0o700))?;
        let (tx, rx) = mpsc::sync_channel(1);
        let guard = thread::scope(|scope| -> Result<_> {
            let joining = scope.spawn(|| join(&root, &base.0));
            thread::sleep(RETRY);
            let guard = listen(&root, tx)?;
            joining.join().expect("joining thread panicked")?;
            Ok(guard)
        })?;
        assert!(matches!(rx.try_recv(), Ok(Event::Shortcut(path)) if path == base.0));
        assert!(rx.try_recv().is_err());
        drop(guard);
        assert!(!root.0.join(SOCKET).try_exists()?);
        Ok(())
    }

    #[test]
    fn only_stale_sockets_are_replaced() -> Result<()> {
        let (_tmp, root) = fixture()?;
        let path = root.0.join(SOCKET);
        let (tx, _rx) = mpsc::sync_channel(1);
        let live = LocalListener::bind(&path)?;
        let original = identity(&path)?;
        assert!(listen(&root, tx.clone()).is_err());
        assert_eq!(identity(&path)?, original);
        drop(live);
        let guard = listen(&root, tx.clone())?;
        join(&root, &root.0)?;
        fs::remove_file(&path)?;
        fs::write(&path, b"keep")?;
        drop(guard);
        assert!(listen(&root, tx).is_err());
        assert_eq!(fs::read(path)?, b"keep");
        Ok(())
    }

    #[test]
    fn unsafe_directory_and_endpoint_are_refused() -> Result<()> {
        let (_tmp, root) = fixture()?;
        let (tx, _rx) = mpsc::sync_channel(1);
        let path = root.0.join(SOCKET);
        symlink(&root.0, &path)?;
        assert!(listen(&root, tx.clone()).is_err());
        assert!(join(&root, &root.0).is_err());
        assert!(path.is_symlink());
        fs::remove_file(path)?;
        fs::set_permissions(&root.0, fs::Permissions::from_mode(0o750))?;
        assert!(listen(&root, tx).is_err());
        assert!(join(&root, &root.0).is_err());
        Ok(())
    }

    #[test]
    fn invalid_or_unqueued_shortcuts_are_not_acknowledged() -> Result<()> {
        let (_tmp, root) = fixture()?;
        let (tx, rx) = mpsc::sync_channel(1);
        let _guard = listen(&root, tx)?;
        let alias = root.0.join("alias");
        symlink(&root.0, &alias)?;
        assert!(join(&root, &alias).is_err());
        assert!(join(&root, &root.0.join(SOCKET)).is_err());
        assert!(rx.try_recv().is_err());
        join(&root, &root.0)?;
        assert!(join(&root, &root.0).is_err());
        assert!(matches!(rx.try_recv(), Ok(Event::Shortcut(path)) if path == root.0));
        assert!(rx.try_recv().is_err());
        Ok(())
    }
}
