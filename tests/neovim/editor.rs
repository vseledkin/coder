//! MessagePack-RPC over a private `nvim --embed` pipe. Keep plugin callback
//! notifications even when they arrive before a synchronous RPC returns.

use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::VecDeque,
    io::{BufReader, Write},
    process::{Child, Command, Stdio},
    sync::mpsc::{self, Receiver},
    thread,
    time::{Duration, Instant},
};
use wait_timeout::ChildExt;

pub struct Editor {
    child: Child,
    messages: Receiver<Result<Value, rmp_serde::decode::Error>>,
    events: VecDeque<Value>,
    deadline: Instant,
    id: u64,
}

impl Editor {
    pub fn launch(mut command: Command) -> Result<Self> {
        let mut child = command
            .args(["--headless", "--embed", "-u", "NONE", "-i", "NONE", "-n"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .context("launch Neovim")?;
        let mut reader = BufReader::new(child.stdout.take().expect("piped editor stdout"));
        let (tx, messages) = mpsc::channel();
        thread::spawn(move || {
            loop {
                let msg = rmp_serde::from_read(&mut reader);
                let failed = msg.is_err();
                if tx.send(msg).is_err() || failed {
                    break;
                }
            }
        });
        Ok(Self {
            child,
            messages,
            events: VecDeque::new(),
            id: 0,
            deadline: Instant::now() + Duration::from_secs(40),
        })
    }

    fn send(&mut self, frame: Value) -> Result<()> {
        let bytes = rmp_serde::to_vec(&frame)?;
        self.child
            .stdin
            .as_mut()
            .context("editor stdin closed")?
            .write_all(&bytes)?;
        Ok(())
    }

    fn receive(&self, until: Instant) -> Result<Value> {
        let remaining = self
            .deadline
            .min(until)
            .saturating_duration_since(Instant::now());
        Ok(self
            .messages
            .recv_timeout(remaining)
            .context("waiting for Neovim RPC")??)
    }

    pub fn lua(&mut self, code: &str, args: Value) -> Result<Value> {
        self.id += 1;
        self.send(json!([0, self.id, "nvim_exec_lua", [code, args]]))?;
        loop {
            let mut reply = self.receive(self.deadline)?;
            if reply[0] == 2 {
                self.events.push_back(reply);
                continue;
            }
            ensure!(
                reply[0] == 1 && reply[1] == self.id,
                "unexpected RPC reply: {reply}"
            );
            ensure!(reply[2].is_null(), "Neovim RPC failed: {}", reply[2]);
            return Ok(reply[3].take());
        }
    }

    pub fn event(&mut self, until: Instant) -> Result<Value> {
        let event = match self.events.pop_front() {
            Some(event) => event,
            None => self.receive(until)?,
        };
        ensure!(
            event[0] == 2,
            "expected an editor notification, got {event}"
        );
        Ok(event)
    }

    pub fn wait_for(&mut self, query: &str, expected: Value) -> Result<()> {
        let until = Instant::now() + Duration::from_secs(5);
        while self.lua(query, json!([]))? != expected {
            if Instant::now() >= until {
                bail!("Neovim timeout: {query} did not return {expected}");
            }
            thread::sleep(Duration::from_millis(20));
        }
        Ok(())
    }

    pub fn quit(mut self) -> Result<()> {
        self.send(json!([2, "nvim_command", ["qa!"]]))?;
        let status = self
            .child
            .wait_timeout(Duration::from_secs(2))?
            .context("Neovim did not exit")?;
        ensure!(status.success(), "Neovim exited with {status}");
        Ok(())
    }
}

impl Drop for Editor {
    fn drop(&mut self) {
        if !matches!(self.child.try_wait(), Ok(Some(_))) {
            // Give Neovim a chance to stop the agent before forcing exit.
            let _ = self.send(json!([2, "nvim_command", ["qa!"]]));
            if matches!(self.child.wait_timeout(Duration::from_secs(1)), Ok(Some(_))) {
                return;
            }
            let _ = self.child.kill();
            let _ = self.child.wait();
        }
    }
}
