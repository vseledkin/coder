//! Send one newline-delimited request and read the reply, even if the peer closed.

// Rust guideline compliant 2026-08-12

use super::read_line;
use anyhow::Result;
use serde_json::Value;
use std::{
    io::{BufReader, Read, Write},
    os::unix::net::UnixStream,
    time::Duration,
};

pub(super) fn exchange(stream: UnixStream, request: &Value, timeout: Duration) -> Result<Value> {
    // Allow the worker's deadline to deliver a diagnostic before ours fires.
    stream.set_read_timeout(Some(timeout + Duration::from_millis(500)))?;
    stream.set_write_timeout(Some(timeout))?;
    transfer(stream, request)
}

pub(super) fn transfer(mut stream: impl Read + Write, request: &Value) -> Result<Value> {
    // A write shutdown can fail on macOS after a fast reply is already queued.
    writeln!(stream, "{request}")?;
    read_line(&mut BufReader::new(stream))
}
