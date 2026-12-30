//! Download a model file with resume, progress events and checksum check.

// Rust guideline compliant 2026-08-12

use crate::protocol::Event;
use anyhow::{Context, Result, bail};
use sha1::{Digest, Sha1};
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Write};
use std::path::Path;

/// Try each URL in turn until one delivers a file with the expected SHA-1 or SHA-256.
/// The file is written to `dest.part`, resumed with an HTTP range request
/// when a partial file exists, and renamed only after the checksum matches.
pub fn fetch(urls: &[String], dest: &Path, expected: &str, emit: &dyn Fn(Event)) -> Result<()> {
    if let Some(parent) = dest.parent() {
        fs::create_dir_all(parent)
            .with_context(|| format!("Could not create {}", parent.display()))?;
    }
    let part = dest.with_extension("bin.part");
    // A second terminal must never append to the same partial download.
    let lock = OpenOptions::new()
        .create(true)
        .append(true)
        .open(part.with_extension("part.lock"))?;
    lock.try_lock()
        .context("Another download may already be in progress")?;
    let mut errors = vec![];
    for url in urls {
        match fetch_one(url, &part, emit) {
            Ok(()) => {
                let got = if expected.len() == 64 {
                    sha256(&part)?
                } else {
                    digest(&part)?
                };
                if got.eq_ignore_ascii_case(expected) {
                    fs::rename(&part, dest).with_context(|| {
                        format!("Could not move the model to {}", dest.display())
                    })?;
                    return Ok(());
                }
                // A corrupt or different file must not be resumed from.
                let _ = fs::remove_file(&part);
                errors.push(format!("{url}: checksum {got} does not match {expected}"));
            }
            Err(error) => errors.push(format!("{url}: {error:#}")),
        }
    }
    bail!("Could not download the model. {}", errors.join("; "))
}

fn fetch_one(url: &str, part: &Path, emit: &dyn Fn(Event)) -> Result<()> {
    let have = fs::metadata(part).map(|m| m.len()).unwrap_or(0);
    let client = reqwest::blocking::Client::builder()
        .timeout(None)
        .connect_timeout(std::time::Duration::from_secs(20))
        .user_agent("coder-voice")
        .build()?;
    let mut request = client.get(url);
    if have > 0 {
        request = request.header(reqwest::header::RANGE, format!("bytes={have}-"));
    }
    let mut response = request.send().context("request failed")?;
    let status = response.status();
    let resumed = status == reqwest::StatusCode::PARTIAL_CONTENT;
    if !status.is_success() {
        bail!("HTTP {status}");
    }
    let mut done = if resumed { have } else { 0 };
    let total = response.content_length().map_or(0, |n| n + done);
    let mut file = if resumed {
        OpenOptions::new().append(true).open(part)?
    } else {
        File::create(part)?
    };
    let mut buffer = vec![0; 1 << 16];
    let mut reported = 0u64;
    loop {
        let n = response.read(&mut buffer).context("download interrupted")?;
        if n == 0 {
            break;
        }
        file.write_all(&buffer[..n])?;
        done += n as u64;
        if done - reported >= 4 << 20 || done == total {
            reported = done;
            emit(Event::Progress { done, total });
        }
    }
    file.sync_all()?;
    if total > 0 && done != total {
        bail!("download ended at {done} of {total} bytes");
    }
    Ok(())
}

/// Hex SHA-1 of a file.
pub fn digest(path: &Path) -> Result<String> {
    hash::<Sha1>(path)
}

fn sha256(path: &Path) -> Result<String> {
    hash::<sha2::Sha256>(path)
}

fn hash<D: Digest>(path: &Path) -> Result<String> {
    let mut file =
        File::open(path).with_context(|| format!("Could not read {}", path.display()))?;
    let mut hasher = D::new();
    let mut buffer = vec![0; 1 << 20];
    loop {
        let n = file.read(&mut buffer)?;
        if n == 0 {
            break;
        }
        hasher.update(&buffer[..n]);
    }
    Ok(hasher
        .finalize()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repair_only_replaces_the_installed_file_after_verification() {
        use std::net::TcpListener;
        let dir = std::env::temp_dir().join(format!("coder-voice-repair-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let dest = dir.join("model.bin");
        fs::write(&dest, b"old").unwrap();
        let expected = "a9993e364706816aba3e25717850c26c9cd0d89d";
        let options = crate::Options {
            model: Some(dest.to_string_lossy().into_owned()),
            sha1: Some(expected.into()),
            ..Default::default()
        };
        // Even damage that preserves file size must not reach Whisper.
        assert!(crate::serve_model(&options).unwrap().is_none());
        for (body, valid) in [("bad", false), ("abc", true)] {
            let server = TcpListener::bind("127.0.0.1:0").unwrap();
            let url = format!("http://{}/model", server.local_addr().unwrap());
            let reply = std::thread::spawn(move || {
                let (mut stream, _) = server.accept().unwrap();
                let mut request = [0; 1024];
                assert!(stream.read(&mut request).unwrap() > 0);
                write!(stream, "HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\n{body}").unwrap();
            });
            let result = fetch(&[url], &dest, expected, &|_| {
                assert_eq!(fs::read(&dest).unwrap(), b"old");
            });
            assert_eq!(result.is_ok(), valid);
            reply.join().unwrap();
            assert_eq!(
                fs::read(&dest).unwrap(),
                if valid { b"abc" } else { b"old" }
            );
        }
        fs::remove_dir_all(dir).unwrap();
        assert!(
            crate::serve_model(&options).is_err(),
            "missing file is not a checksum mismatch"
        );
    }

    #[test]
    fn hashes_files() {
        let dir = std::env::temp_dir().join(format!("coder-voice-{}", std::process::id()));
        fs::create_dir_all(&dir).expect("temp dir");
        let path = dir.join("abc.txt");
        fs::write(&path, b"abc").expect("write");
        assert_eq!(
            digest(&path).expect("digest"),
            "a9993e364706816aba3e25717850c26c9cd0d89d"
        );
        let _ = fs::remove_dir_all(dir);
    }
}
