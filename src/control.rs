//! Cancellation, time limits, streaming display, and queued terminal input.

// Rust guideline compliant 2026-08-12

use crate::Cli;
use anyhow::{Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    cell::{Cell, RefCell},
    collections::VecDeque,
    io::{self, BufRead, IsTerminal, Write},
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
        mpsc,
    },
    time::{Duration, Instant},
};

pub struct Control {
    pub interactive: bool,
    pub allow_bash: bool,
    pub json: bool,
    pub cancelled: Arc<AtomicBool>,
    pub cost_limit: Option<f64>,
    pub retries: u64,
    pub stream_retries: u64,
    pub budget: Option<f64>,
    pub idle: Duration,
    pub bash_timeout: u64,
    timeout: Option<Duration>,
    deadline: Cell<Option<Instant>>,
    input: Option<mpsc::Receiver<String>>,
    pending: RefCell<VecDeque<String>>,
    text: RefCell<String>,
    tty: bool,
    _screen: Option<crate::terminal::Guard>,
}

impl Control {
    pub fn new(cli: &Cli) -> Result<Self> {
        let cancelled = Arc::new(AtomicBool::new(false));
        signal_hook::flag::register(signal_hook::consts::SIGINT, Arc::clone(&cancelled))?;
        let interactive = cli.prompt.is_none();
        let mut screen = None;
        let input = if interactive {
            let (tx, rx) = mpsc::channel();
            if !cli.plain
                && io::stdin().is_terminal()
                && io::stdout().is_terminal()
                && io::stderr().is_terminal()
                && std::env::var("TERM").as_deref() != Ok("dumb")
            {
                screen = Some(crate::terminal::Guard::start(tx, cancelled.clone())?);
            } else {
                std::thread::spawn(move || {
                    for line in io::stdin().lock().lines().map_while(Result::ok) {
                        if tx.send(line).is_err() {
                            break;
                        }
                    }
                });
            }
            Some(rx)
        } else {
            None
        };
        let mut control = Self {
            interactive,
            _screen: screen,
            allow_bash: cli.allow_bash,
            json: cli.json,
            cancelled,
            cost_limit: cli.max_cost_usd,
            retries: 4,
            stream_retries: 5,
            budget: None,
            idle: Duration::from_secs(300),
            bash_timeout: 120,
            timeout: cli.timeout_s.map(Duration::from_secs),
            deadline: Cell::new(None),
            input,
            pending: RefCell::default(),
            text: RefCell::default(),
            tty: io::stdin().is_terminal(),
        };
        control.configure(cli, &Value::Null)?;
        Ok(control)
    }

    pub fn configure(&mut self, cli: &Cli, settings: &Value) -> Result<()> {
        let cost_limit = cli
            .max_cost_usd
            .or_else(|| settings["max_cost_usd"].as_f64());
        ensure!(
            cost_limit.is_none_or(|n| n.is_finite() && n > 0.0),
            "Set a positive cost limit"
        );
        self.cost_limit = cost_limit;
        self.retries = settings["request_max_retries"]
            .as_u64()
            .unwrap_or(4)
            .min(100);
        self.stream_retries = settings["stream_max_retries"]
            .as_u64()
            .unwrap_or(5)
            .min(100);
        self.budget = settings["retry_budget_s"].as_f64();
        self.idle = Duration::from_millis(
            settings["stream_idle_timeout_ms"]
                .as_u64()
                .unwrap_or(300000)
                .clamp(1, 3600000),
        );
        self.bash_timeout = settings["bash_timeout_s"].as_u64().unwrap_or(120);
        Ok(())
    }

    pub fn begin(&self) {
        crate::terminal::active(true);
        self.cancelled.store(false, Ordering::Relaxed);
        self.deadline
            .set(self.timeout.and_then(|d| Instant::now().checked_add(d)));
        self.reset_stream();
    }
    pub fn check(&self) -> Result<()> {
        if self.cancelled.load(Ordering::Relaxed) {
            bail!("Interrupted");
        }
        if self.deadline.get().is_some_and(|t| Instant::now() >= t) {
            bail!("Task time limit reached");
        }
        Ok(())
    }
    pub fn line(&self) -> Option<String> {
        crate::terminal::active(false);
        if let Some(line) = self.pending.borrow_mut().pop_front() {
            return Some(line);
        }
        loop {
            if self.cancelled.swap(false, Ordering::Relaxed) && !crate::terminal::enabled() {
                ui_eprint!("\ncoder> ");
            }
            match self
                .input
                .as_ref()?
                .recv_timeout(Duration::from_millis(100))
            {
                Ok(s) => return Some(s),
                Err(mpsc::RecvTimeoutError::Disconnected) => return None,
                Err(_) => {}
            }
        }
    }
    pub fn steering(&self) -> Vec<String> {
        let mut lines = Vec::new();
        if self.tty
            && let Some(input) = &self.input
        {
            for line in input.try_iter() {
                if line.starts_with(['/', '!']) || !self.pending.borrow().is_empty() {
                    self.pending.borrow_mut().push_back(line);
                } else if !line.trim().is_empty() {
                    lines.push(line);
                }
            }
        }
        lines
    }
    pub fn delta(&self, text: &str) {
        self.text.borrow_mut().push_str(text);
        if self.json {
            ui_println!("{}", json!({"type":"text","delta":text}));
        }
        if crate::terminal::enabled() {
            crate::terminal::delta(text);
        } else if self.interactive {
            ui_print!("{text}");
            let _ = io::stdout().flush();
        }
    }
    pub fn reset_stream(&self) {
        if crate::terminal::enabled() {
            crate::terminal::end();
        } else if self.interactive && !self.text.borrow().is_empty() {
            ui_println!("");
        }
        self.text.borrow_mut().clear();
    }
    pub fn complete(&self, text: &str) {
        let suffix = text.strip_prefix(self.text.borrow().as_str());
        if let Some(rest) = suffix.filter(|s| !s.is_empty()) {
            self.delta(rest);
        }
        self.reset_stream();
    }
    pub fn partial(&self) -> String {
        self.text.borrow().clone()
    }
    pub fn wait(&self, duration: Duration) -> Result<()> {
        let start = Instant::now();
        while start.elapsed() < duration {
            self.check()?;
            std::thread::sleep(
                duration
                    .saturating_sub(start.elapsed())
                    .min(Duration::from_millis(50)),
            );
        }
        self.check()
    }
}
