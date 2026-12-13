//! Keep model request bodies and outcomes outside editable session history.

// Rust guideline compliant 2026-08-12

use crate::{auth::Store, history, session::hex};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    fs,
    io::{BufRead, BufReader, Write},
    os::unix::fs::{DirBuilderExt, OpenOptionsExt},
    path::PathBuf,
};

#[derive(clap::Args)]
pub(crate) struct Options {
    /// Session ID or prefix. Defaults to the latest session here.
    id: Option<String>,
    #[arg(long, conflicts_with = "verify")]
    request: Option<usize>,
    #[arg(long)]
    verify: bool,
    #[arg(short, long, requires = "request")]
    output: Option<PathBuf>,
}

fn folder(store: &Store, id: &str) -> Result<Store> {
    let root = store.0.join("trace");
    let path = root.join(id);
    ensure!(
        !root.is_symlink() && !path.is_symlink(),
        "Invalid trace directory"
    );
    Ok(Store(path))
}

fn hash(value: &Value) -> Result<String> {
    Ok(hex(&Sha256::digest(serde_json::to_vec(value)?)))
}

pub(crate) struct Trace {
    dir: Store,
    log: fs::File,
}

impl Trace {
    pub(crate) fn open(store: &Store, id: &str) -> Result<Self> {
        let dir = folder(store, id)?;
        fs::DirBuilder::new()
            .mode(0o700)
            .recursive(true)
            .create(&dir.0)?;
        let log = fs::OpenOptions::new()
            .create(true)
            .append(true)
            .mode(0o600)
            .custom_flags(nix::libc::O_NOFOLLOW)
            .open(dir.0.join("calls.jsonl"))?;
        Ok(Self { dir, log })
    }
    fn blob(&self, value: &Value) -> Result<String> {
        let data = serde_json::to_vec(value)?;
        let key = hex(&Sha256::digest(&data));
        if !self.dir.0.join(&key).is_file() {
            self.dir.write(&key, &data)?;
        }
        Ok(key)
    }
    fn append(&self, entry: Value) -> Result<()> {
        let mut line = serde_json::to_vec(&entry)?;
        line.push(b'\n');
        (&self.log).write_all(&line)?;
        Ok(())
    }
    fn start(&self, body: &Value) -> Result<()> {
        let mut frame = body.clone();
        let mut parts = Vec::new();
        let key = ["input", "messages", "items"]
            .into_iter()
            .find(|k| frame[*k].is_array());
        if let Some(k) = key {
            for item in frame[k]
                .as_array_mut()
                .context("Invalid request")?
                .drain(..)
            {
                parts.push(self.blob(&item)?);
            }
        }
        self.append(json!({"kind":"request","time":crate::auth::now(),"frame":self.blob(&frame)?,"key":key,"parts":parts,"sha":hash(body)?}))
    }
    fn finish(&self, result: &Result<Value>) -> Result<()> {
        let response = result
            .as_ref()
            .ok()
            .map(|data| self.blob(data))
            .transpose()?;
        let usage = result.as_ref().ok().and_then(|v| v.get("usage"));
        self.append(json!({"kind":"response","time":crate::auth::now(),"ok":result.is_ok(),"response":response,"usage":usage}))
    }
    pub(crate) fn record(
        &self,
        body: &Value,
        send: impl FnOnce() -> Result<Value>,
    ) -> Result<Value> {
        if let Err(e) = self.start(body) {
            ui_eprintln!("Could not record request: {e}");
            return send();
        }
        let result = send();
        if let Err(e) = self.finish(&result) {
            ui_eprintln!("Could not record outcome: {e}");
        }
        result
    }
}

fn read(dir: &Store, key: &Value) -> Result<Value> {
    let name = key.as_str().context("Missing trace hash")?;
    ensure!(
        name.len() == 64
            && name.bytes().all(|c| c.is_ascii_hexdigit())
            && !dir.0.join(name).is_symlink(),
        "Invalid trace hash"
    );
    let data = fs::read(dir.0.join(name))?;
    let data = data.strip_suffix(b"\n").unwrap_or(&data);
    ensure!(
        hex(&Sha256::digest(data)) == name,
        "Trace data failed verification"
    );
    Ok(serde_json::from_slice(data)?)
}

fn rebuild(dir: &Store, event: &Value) -> Result<Value> {
    let mut frame = read(dir, &event["frame"])?;
    if let Some(key) = event["key"].as_str() {
        let items = event["parts"]
            .as_array()
            .context("Missing trace items")?
            .iter()
            .map(|p| read(dir, p))
            .collect::<Result<Vec<_>>>()?;
        ensure!(
            frame.get(key).is_some_and(Value::is_array),
            "Missing input array"
        );
        frame[key] = Value::Array(items);
    }
    ensure!(hash(&frame)? == event["sha"], "Request hash mismatch");
    Ok(frame)
}

pub(crate) fn show(store: &Store, args: Options) -> Result<()> {
    let record = history::find(store, args.id.as_deref())?.context("No session here")?;
    let dir = folder(store, &record.id)?;
    let file = fs::File::open(dir.0.join("calls.jsonl"))
        .context("No Coder call trace for this session")?;
    let mut calls = Vec::new();
    for line in BufReader::new(file).lines() {
        let event: Value = serde_json::from_str(&line?)?;
        if event["kind"] == "request" {
            calls.push((event, None));
        } else if let Some((_, out)) = calls.last_mut() {
            *out = Some(event);
        }
    }
    ensure!(!calls.is_empty(), "Empty trace");
    if let Some(n) = args.request {
        let (entry, _) = n
            .checked_sub(1)
            .and_then(|i| calls.get(i))
            .context("No such request")?;
        let body = rebuild(&dir, entry)?;
        if let Some(path) = args.output {
            let mut file = fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .mode(0o600)
                .open(path)?;
            serde_json::to_writer(&mut file, &body)?;
        } else {
            ui_println!("{body}");
        }
    } else if args.verify {
        for (index, (event, _)) in calls.iter().enumerate() {
            rebuild(&dir, event)
                .with_context(|| format!("Request {} failed verification", index + 1))?;
        }
        ui_println!(
            "{} of {} requests rebuild exactly as sent",
            calls.len(),
            calls.len()
        );
    } else {
        let failed = calls
            .iter()
            .filter(|(_, v)| v.as_ref().is_some_and(|v| v["ok"] == false))
            .count();
        ui_println!("{} · {} requests ({failed} failed)", record.id, calls.len());
        for (i, (request, out)) in calls.iter().enumerate() {
            let status = match out.as_ref().and_then(|o| o["ok"].as_bool()) {
                Some(true) => {
                    let usage = &out.as_ref().context("Missing response")?["usage"];
                    let count = |key: &str, alt: &str| {
                        usage[key]
                            .as_u64()
                            .or_else(|| usage[alt].as_u64())
                            .unwrap_or_default()
                    };
                    format!(
                        "ok · {} in · {} out",
                        count("input_tokens", "prompt_tokens"),
                        count("output_tokens", "completion_tokens")
                    )
                }
                Some(false) => "failed".into(),
                None => "unfinished".into(),
            };
            ui_println!(
                "{} · {} items · {status}",
                i + 1,
                request["parts"].as_array().map_or(0, Vec::len)
            );
        }
    }
    Ok(())
}
