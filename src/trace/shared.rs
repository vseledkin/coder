//! Append and reconstruct Freehand request frames, shared items, and context edits.

// Rust guideline compliant 2026-08-12

use super::{Store, Value, hex, run_folder, wire};
use anyhow::{Context, Result, ensure};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{
    collections::{HashMap, HashSet},
    fs::{self, File},
    io::{BufRead, BufReader, Write},
    os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt},
    sync::Mutex,
    time::Instant,
};

fn log(dir: &Store, name: &str, writer: bool) -> std::io::Result<File> {
    let file = fs::OpenOptions::new()
        .read(true)
        .create(writer)
        .append(writer)
        .mode(0o600)
        .custom_flags(nix::libc::O_NOFOLLOW | nix::libc::O_NONBLOCK)
        .open(dir.0.join(name))?;
    let meta = file.metadata()?;
    if !meta.is_file() || meta.nlink() != 1 {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "Invalid trace file",
        ));
    }
    Ok(file)
}

pub(super) fn read_blob(dir: &Store, name: &str) -> Result<Vec<u8>> {
    use std::io::Read;
    let mut data = Vec::new();
    log(dir, name, false)?.read_to_end(&mut data)?;
    Ok(data)
}

// A crash can leave just the last record incomplete. The read-only CLI can
// inspect all prior records. Only the writer holding the session lock repairs
// the tail before appending, and never discards a newline-terminated record.
fn records(file: File, repair: bool) -> impl Iterator<Item = Result<String>> {
    let mut reader = BufReader::new(file);
    let mut offset = 0u64;
    std::iter::from_fn(move || {
        let mut bytes = Vec::new();
        match reader.read_until(b'\n', &mut bytes) {
            Ok(0) => return None,
            Err(e) => return Some(Err(e.into())),
            Ok(n) if bytes.last() == Some(&b'\n') => {
                offset += n as u64;
                bytes.pop();
            }
            Ok(_) => match serde_json::from_slice::<Value>(&bytes) {
                Ok(_) => {
                    if repair && let Err(e) = reader.get_ref().write_all(b"\n") {
                        return Some(Err(e.into()));
                    }
                }
                Err(e) if e.is_eof() => {
                    if repair && let Err(e) = reader.get_ref().set_len(offset) {
                        return Some(Err(e.into()));
                    }
                    return None;
                }
                Err(e) => return Some(Err(e.into())),
            },
        }
        Some(String::from_utf8(bytes).map_err(Into::into))
    })
}

pub(super) fn lines(dir: &Store, name: &str) -> Result<impl Iterator<Item = Result<String>>> {
    let file = match log(dir, name, false) {
        Ok(file) => Some(file),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        Err(e) => return Err(e.into()),
    };
    Ok(file.into_iter().flat_map(|file| records(file, false)))
}

fn append(file: &File, value: Value) -> Result<()> {
    let mut line = serde_json::to_vec(&value)?;
    line.push(b'\n');
    (&*file).write_all(&line)?;
    Ok(())
}

#[derive(Default)]
struct Prefix {
    n: u64,
    items: Vec<String>,
}

impl Prefix {
    fn apply(&mut self, event: &Value) -> Result<()> {
        let n = event["n"].as_u64().context("Missing request number")?;
        let keep = usize::try_from(event["keep"].as_u64().context("Invalid trace prefix")?)?;
        let added = event["add"].as_array().context("Missing trace items")?;
        let items = usize::try_from(event["items"].as_u64().context("Invalid trace length")?)?;
        ensure!(
            super::delta::valid(self.n, self.items.len(), n, keep, added.len(), items),
            "Invalid request sequence"
        );
        self.items.truncate(keep);
        for h in added {
            self.items
                .push(h.as_str().context("Invalid trace item")?.to_owned());
        }
        self.n = n;
        Ok(())
    }
}

struct Writer {
    blobs: File,
    requests: File,
    seen: HashSet<String>,
    last: Prefix,
    turn: u64,
}

// Claude's automatic breakpoints move between calls. Only detach markers
// that replay can put back byte for byte, including their object key order.
fn detach_cache_points(items: &mut [Value]) -> Vec<usize> {
    let mut points = Vec::new();
    let marker = json!({"type":"ephemeral"});
    for (index, item) in items.iter_mut().enumerate() {
        if let Some(block) = item
            .get_mut("content")
            .and_then(Value::as_array_mut)
            .and_then(|blocks| blocks.last_mut())
            .and_then(Value::as_object_mut)
            && block
                .keys()
                .next_back()
                .is_some_and(|k| k == "cache_control")
            && block.get("cache_control") == Some(&marker)
        {
            block.shift_remove("cache_control");
            points.push(index);
        }
    }
    points
}

// Match each occurrence once. Identical messages can appear multiple times.
fn difference<'a>(a: &'a [String], b: &[String]) -> Vec<&'a str> {
    let mut remaining = HashMap::<&str, usize>::new();
    for key in b {
        *remaining.entry(key).or_default() += 1;
    }
    let mut unmatched = Vec::new();
    for key in a {
        if let Some(count) = remaining.get_mut(key.as_str()).filter(|n| **n > 0) {
            *count -= 1;
        } else {
            unmatched.push(key.as_str());
        }
    }
    unmatched
}

impl Writer {
    fn put(&mut self, value: &Value) -> Result<String> {
        let h = hex(&Sha256::digest(serde_json::to_vec(value)?));
        if !self.seen.contains(&h) {
            append(&self.blobs, json!({"h":h,"v":value}))?;
            self.seen.insert(h.clone());
        }
        Ok(h)
    }

    fn items(&mut self, items: &[Value]) -> Result<Vec<String>> {
        items.iter().map(|item| self.put(item)).collect()
    }

    fn request(&mut self, body: &Value) -> Result<u64> {
        let key = ["input", "messages", "items"]
            .into_iter()
            .find(|k| body[*k].is_array())
            .context("Missing trace input")?;
        let mut frame = body.clone();
        let mut input = frame[key].take();
        frame[key] = json!("<items>");
        let items = input.as_array_mut().context("Invalid trace input")?;
        let points = if key == "messages" && body.get("cache_control").is_some() {
            detach_cache_points(items)
        } else {
            Vec::new()
        };
        let ids = self.items(items)?;
        let keep = super::delta::common(&self.last.items, &ids);
        let raw = wire::bytes(body)?;
        let n = self.last.n.checked_add(1).context("Too many requests")?;
        let frame = self.put(&frame)?;
        let mut event = json!({"n":n,"kind":"request","ts":crate::auth::now(),"turn":self.turn,
            "frame":frame,"key":key,"keep":keep,"add":&ids[keep..],"items":ids.len(),
            "sha":hex(&Sha256::digest(&raw)),"bytes":raw.len()});
        if !points.is_empty() {
            event["cache_points"] = json!(points);
        }
        append(&self.requests, event)?;
        self.last = Prefix { n, items: ids };
        Ok(n)
    }

    fn finish(&mut self, n: u64, start: Instant, outcome: &Result<Value>) -> Result<()> {
        let mut entry = json!({"n":n,"kind":"response","ts":crate::auth::now(),
            "latency_s":start.elapsed().as_secs_f64(),"ok":outcome.is_ok()});
        match outcome {
            Ok(data) => {
                entry["usage"] = data["usage"].clone();
                entry["response"] = json!(self.put(data)?);
                for k in ["output", "content", "choices"] {
                    if let Some(items) = data[k].as_array() {
                        entry["output"] = json!(self.items(items)?);
                        break;
                    }
                }
            }
            Err(error) => {
                entry["error"] = json!(crate::transport::safe_message(&error.to_string(), None));
                entry["status"] = json!(crate::transport::failure_status(error));
            }
        }
        append(&self.requests, entry)
    }
}

pub(crate) struct Trace(Mutex<Writer>);

impl Trace {
    pub(crate) fn open(root: &std::path::Path, turn: u64) -> Result<Self> {
        let dir = run_folder(root)?;
        fs::DirBuilder::new()
            .mode(0o700)
            .recursive(true)
            .create(&dir.0)?;
        let requests = log(&dir, "requests.jsonl", true)?;
        let blobs = log(&dir, "blobs.jsonl", true)?;
        let mut last = Prefix::default();
        for line in records(requests.try_clone()?, true) {
            let event: Value = serde_json::from_str(&line?)?;
            if event["kind"] == "request" {
                last.apply(&event)?;
            }
        }
        let mut seen = HashSet::new();
        for line in records(blobs.try_clone()?, true) {
            if let Some(key) = line?.strip_prefix("{\"h\":\"").and_then(|s| s.get(..64)) {
                seen.insert(key.to_owned());
            }
        }
        Ok(Self(Mutex::new(Writer {
            blobs,
            requests,
            last,
            seen,
            turn,
        })))
    }

    fn writer(&self) -> std::sync::MutexGuard<'_, Writer> {
        self.0.lock().expect("call trace lock poisoned")
    }

    pub(crate) fn account(&self, turn: u64) -> u64 {
        let mut writer = self.writer();
        writer.turn = turn.saturating_add(1);
        writer.last.n
    }

    pub(crate) fn summary(&self, text: &str) -> Result<()> {
        let writer = self.writer();
        append(
            &writer.requests,
            json!({"kind":"summary","n":writer.last.n,"ts":crate::auth::now(),"text":text}),
        )
    }

    pub(crate) fn refusal(&self, category: Option<&str>, discarded: usize) -> Result<()> {
        let writer = self.writer();
        append(
            &writer.requests,
            json!({
                "kind":"refusal", "n":writer.last.n, "ts":crate::auth::now(),
                "category":category, "discarded_blocks":discarded,
            }),
        )
    }

    pub(crate) fn edit(&self, when: &str, old: &[Value], new: &[Value]) -> Result<()> {
        let mut writer = self.writer();
        let before = writer.items(old)?;
        let after = writer.items(new)?;
        // account() has already advanced past the completed turn. A summary
        // request and the following model call share the same turn.
        let turn = writer.turn.saturating_sub(u64::from(when != "compaction"));
        append(
            &writer.requests,
            json!({"kind":"edit","ts":crate::auth::now(),"turn":turn,"when":when,
            "removed":difference(&before,&after),"added":difference(&after,&before),"after":after}),
        )
    }

    pub(crate) fn record(
        &self,
        body: &Value,
        send: impl FnOnce() -> Result<Value>,
    ) -> Result<Value> {
        let n = self.writer().request(body);
        let start = Instant::now();
        let result = send();
        if let Err(error) = n.and_then(|n| self.writer().finish(n, start, &result)) {
            ui_eprintln!("Could not record call trace: {error}");
        }
        result
    }
}

#[derive(Default)]
pub(super) struct Reader {
    blobs: HashMap<String, Value>,
    last: Prefix,
    pub edits: Vec<(usize, Value)>,
}

impl Reader {
    pub fn load(
        &mut self,
        dir: &Store,
        calls: &mut Vec<(Value, Option<Value>)>,
        need_body: bool,
    ) -> Result<()> {
        if need_body {
            for line in lines(dir, "blobs.jsonl")? {
                let mut blob: Value = serde_json::from_str(&line?)?;
                let key = blob["h"].as_str().context("Missing blob key")?.to_owned();
                self.blobs.insert(key, blob["v"].take());
            }
        }
        let mut positions = HashMap::new();
        for line in lines(dir, "requests.jsonl")? {
            let mut event: Value = serde_json::from_str(&line?)?;
            match event["kind"].as_str() {
                Some("request") => {
                    self.last.apply(&event)?;
                    positions.insert(self.last.n, calls.len());
                    if need_body {
                        event["parts"] = json!(self.last.items);
                    }
                    calls.push((event, None));
                }
                Some("response") => {
                    if let Some(index) = event["n"].as_u64().and_then(|n| positions.get(&n)) {
                        calls[*index].1 = Some(event);
                    }
                }
                Some("edit") => {
                    event["turn"].as_u64().context("Invalid edit turn")?;
                    self.edits.push((calls.len(), event));
                }
                _ => {}
            }
        }
        Ok(())
    }

    pub fn rebuild(&self, event: &Value) -> Result<Value> {
        let read = |key: &Value| {
            self.blobs
                .get(key.as_str().context("Invalid trace hash")?)
                .cloned()
                .context("Missing trace data")
        };
        let mut body = read(&event["frame"])?;
        let key = event["key"].as_str().context("Missing trace key")?;
        ensure!(body[key] == "<items>", "Invalid trace frame");
        let mut items = event["parts"]
            .as_array()
            .context("Missing parts")?
            .iter()
            .map(read)
            .collect::<Result<Vec<_>>>()?;
        let points = event
            .get("cache_points")
            .map(|v| v.as_array().context("Invalid cache points"))
            .transpose()?;
        for pos in points.into_iter().flatten() {
            let index = usize::try_from(pos.as_u64().context("Invalid cache point")?)?;
            let block = items
                .get_mut(index)
                .and_then(|item| item.get_mut("content"))
                .and_then(Value::as_array_mut)
                .and_then(|v| v.last_mut())
                .context("Missing cache block")?;
            ensure!(block.is_object(), "Invalid cache block");
            block["cache_control"] = json!({"type":"ephemeral"});
        }
        body[key] = Value::Array(items);
        ensure!(
            event["sha"] == hex(&Sha256::digest(wire::bytes(&body)?))
                || event["sha"] == hex(&Sha256::digest(wire::legacy_bytes(&body)?)),
            "Request hash mismatch"
        );
        Ok(body)
    }
}
