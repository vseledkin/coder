//! Cancellation, time limits, streaming display, and queued terminal input.

// Rust guideline compliant 2026-08-12

mod retries;

use crate::{Cli, terminal::Input};
use anyhow::{Context, Result, bail, ensure};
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

// One continue_goal call, explicitly armed only by the decision fixture.
// No extra poll, queue lock, clock read or cancellation load for observation.
#[cfg(test)]
#[derive(Clone, Copy, Default)]
pub(crate) struct GoalProbe {
    pub queue: Option<[u64; 5]>,
    pub active: Option<bool>,
    pub check: u64,
    pub price: Option<(u64, Option<f64>, Option<f64>)>,
    pub saved: Option<bool>,
}

pub struct Control {
    #[cfg(test)]
    pub(crate) goal_probe: Cell<Option<GoalProbe>>,
    pub(crate) scope: Option<crate::coderscope::terminal::Tap>,
    pub(crate) session_program: Option<crate::program::SessionProgram>,
    pub(crate) context_policy: crate::agent::context::Policy,
    pub(crate) task: Option<crate::session::task::Runtime>,
    pub check_stream: Cell<usize>,
    pub check_tool: Cell<bool>,
    pub check_dir: Option<std::path::PathBuf>,
    pub acp: Option<crate::acp::Sink>,
    pub interactive: bool,
    pub allow_bash: bool,
    pub json: bool,
    pub cancelled: Arc<AtomicBool>,
    disconnected: Arc<AtomicBool>,
    pub cost_limit: Option<f64>,
    pub retries: u64,
    pub stream_retries: u64,
    pub budget: Option<Duration>,
    pub reconnect: bool,
    pub idle: Duration,
    pub bash_timeout: Value,
    pub output_chars: usize,
    pub shell_policy: Value,
    timeout: Option<Duration>,
    deadline: Cell<Option<Instant>>,
    input: Option<mpsc::Receiver<Input>>,
    pending: RefCell<VecDeque<Input>>,
    text: RefCell<String>,
    pub(crate) print_summaries: crate::reasoning::Print,
    pub(crate) summaries: RefCell<VecDeque<Vec<String>>>,
    tty: bool,
    pub ws_off: Cell<bool>,
    fixture_steering: bool,
    _screen: Option<crate::terminal::Guard>,
}

/// The shell worker inherits only the current invocation's Bash grant and
/// execution limits. Its cancellation flag and deadline belong to it alone.
#[derive(Clone)]
pub(crate) struct Manual {
    program: Option<crate::program::SessionProgram>,
    timeout: Option<Duration>,
    bash_timeout: Value,
    output_chars: usize,
    policy: Value,
}

impl Manual {
    pub(crate) fn start(self, cancelled: Arc<AtomicBool>) -> Control {
        let control = Control {
            interactive: self.program.is_some(),
            session_program: self.program,
            allow_bash: true,
            bash_timeout: self.bash_timeout,
            output_chars: self.output_chars,
            shell_policy: self.policy,
            ..Control::base(cancelled)
        };
        control
            .deadline
            .set(self.timeout.and_then(|d| Instant::now().checked_add(d)));
        control
    }
}

pub(crate) fn full_screen(cli: &Cli) -> bool {
    cli.prompt.is_none()
        && !cli.plain
        && io::stdin().is_terminal()
        && io::stdout().is_terminal()
        && io::stderr().is_terminal()
        && std::env::var("TERM").as_deref() != Ok("dumb")
}

impl Control {
    pub fn new(cli: &Cli) -> Result<Self> {
        let cancelled = Arc::new(AtomicBool::new(false));
        let disconnected = Arc::new(AtomicBool::new(false));
        signal_hook::flag::register(signal_hook::consts::SIGINT, Arc::clone(&cancelled))?;
        let interactive = cli.prompt.is_none();
        let mut screen = None;
        let input = if interactive {
            let (tx, rx) = mpsc::channel();
            if full_screen(cli) {
                screen = Some(crate::terminal::Guard::start(
                    tx,
                    cancelled.clone(),
                    disconnected.clone(),
                )?);
            } else {
                let tty = io::stdin().is_terminal();
                let closed = disconnected.clone();
                let cancel = cancelled.clone();
                std::thread::spawn(move || {
                    for line in io::stdin().lock().lines().map_while(Result::ok) {
                        if tx.send(line.into()).is_err() {
                            return;
                        }
                    }
                    // Pipe EOF and an explicit Ctrl+D still permit already
                    // submitted work to finish. A vanished PTY must stop it.
                    if tty && crate::terminal::hung_up(io::stdin()) {
                        closed.store(true, Ordering::Relaxed);
                        cancel.store(true, Ordering::Relaxed);
                    }
                });
            }
            Some(rx)
        } else {
            None
        };
        let mut control = Self::build(cli, cancelled, screen, input, interactive)?;
        control.disconnected = disconnected;
        Ok(control)
    }

    pub fn detached(cli: &Cli, sink: crate::acp::Sink, cancelled: Arc<AtomicBool>) -> Result<Self> {
        let mut c = Self::build(cli, cancelled, None, None, false)?;
        c.acp = Some(sink);
        Ok(c)
    }
    pub(crate) fn task(cli: &Cli) -> Result<Self> {
        let cancelled = Arc::new(AtomicBool::new(false));
        signal_hook::flag::register(signal_hook::consts::SIGINT, Arc::clone(&cancelled))?;
        Self::build(cli, cancelled, None, None, false)
    }
    pub(crate) fn preview(cancelled: Arc<AtomicBool>, deadline: Instant) -> Self {
        Self {
            deadline: Cell::new(Some(deadline)),
            ..Self::base(cancelled)
        }
    }
    fn build(
        cli: &Cli,
        cancelled: Arc<AtomicBool>,
        screen: Option<crate::terminal::Guard>,
        input: Option<mpsc::Receiver<Input>>,
        interactive: bool,
    ) -> Result<Self> {
        let mut control = Self {
            session_program: cli.session_program.clone(),
            interactive,
            _screen: screen,
            // A terminal template cannot start a manual worker during setup.
            allow_bash: cli.allow_bash && !(interactive && cli.session_program.is_some()),
            json: cli.json,
            timeout: cli.timeout_s.map(Duration::from_secs),
            input,
            ..Self::base(cancelled)
        };
        control.configure(cli, &Value::Null)?;
        Ok(control)
    }

    fn base(cancelled: Arc<AtomicBool>) -> Self {
        Self {
            #[cfg(test)]
            goal_probe: Cell::new(None),
            scope: None,
            task: None,
            session_program: None,
            context_policy: Default::default(),
            check_stream: Cell::new(0),
            check_tool: Cell::new(false),
            check_dir: None,
            acp: None,
            interactive: false,
            _screen: None,
            allow_bash: false,
            json: false,
            cancelled,
            disconnected: Arc::default(),
            cost_limit: None,
            retries: 4,
            stream_retries: 5,
            budget: None,
            reconnect: true,
            idle: Duration::from_secs(300),
            bash_timeout: Value::Null,
            output_chars: 40_000,
            shell_policy: Value::Null,
            timeout: None,
            deadline: Cell::new(None),
            input: None,
            pending: RefCell::default(),
            text: RefCell::default(),
            print_summaries: crate::reasoning::Print::Hidden,
            summaries: RefCell::default(),
            tty: io::stdin().is_terminal(),
            ws_off: Cell::new(false),
            fixture_steering: false,
        }
    }

    pub(crate) fn policy(cli: &Cli, settings: &Value) -> Result<crate::agent::context::Policy> {
        Ok(match (cli.context_policy, &settings["context_policy"]) {
            (Some(policy), _) => policy,
            (None, Value::Null) => Default::default(),
            (None, value) => {
                serde_json::from_value(value.clone()).context("Invalid context_policy")?
            }
        })
    }

    pub fn configure(&mut self, cli: &Cli, settings: &Value) -> Result<()> {
        self.context_policy = Self::policy(cli, settings)?;
        let cost_limit = match (cli.max_cost_usd, &settings["max_cost_usd"]) {
            (Some(cap), _) => Some(cap),
            (_, Value::Null) => None,
            (_, value) => Some(
                value
                    .as_f64()
                    .or_else(|| value.as_str()?.trim().parse().ok())
                    .context("Set a positive cost limit")?,
            ),
        };
        ensure!(
            cost_limit.is_none_or(|n| n.is_finite() && n > 0.0),
            "Set a positive cost limit"
        );
        self.cost_limit = cost_limit;
        retries::configure(self, settings)?;
        self.shell_policy = settings["shell_environment_policy"].clone();
        // Only commands without an explicit timeout depend on this setting.
        self.bash_timeout = settings["bash_timeout_s"].clone();
        let limit = &settings["tool_output_max_chars"];
        // Numeric zero selects the default. The string "0" is an explicit
        // request to disable character clipping, just like a negative limit.
        self.output_chars = limit
            .as_str()
            .and_then(|s| s.trim().parse::<i64>().ok())
            .or_else(|| limit.as_i64().filter(|&n| n != 0))
            .map_or(40_000, |n| n.max(0) as usize);
        self.set_bash(self.allow_bash);
        Ok(())
    }

    pub(crate) fn set_bash(&mut self, enabled: bool) {
        self.allow_bash = enabled;
        if self._screen.is_some() {
            crate::terminal::manual_settings(enabled.then(|| Manual {
                program: self.session_program.clone(),
                timeout: self.timeout,
                bash_timeout: self.bash_timeout.clone(),
                output_chars: self.output_chars,
                policy: self.shell_policy.clone(),
            }));
        }
    }

    fn stopping(&self) -> bool {
        self.disconnected.load(Ordering::Relaxed)
            || self
                ._screen
                .as_ref()
                .is_some_and(crate::terminal::Guard::stopping)
    }

    pub fn begin(&self) {
        self.cancelled.store(self.stopping(), Ordering::Relaxed);
        crate::terminal::active(true);
        self.deadline
            .set(self.timeout.and_then(|d| Instant::now().checked_add(d)));
        self.reset_stream();
    }
    pub(crate) async fn cancellable<T>(
        control: Option<&Self>,
        operation: impl Future<Output = Result<T>>,
    ) -> Result<T> {
        let Some(control) = control else {
            return operation.await;
        };
        let cancel = async {
            loop {
                control.check()?;
                tokio::time::sleep(Duration::from_millis(50)).await;
            }
        };
        tokio::select! {
            value = operation => value,
            value = cancel => value,
        }
    }

    #[cfg(test)]
    pub(crate) fn observe_goal(&self, update: impl FnOnce(&mut GoalProbe)) {
        if let Some(mut p) = self.goal_probe.get() {
            update(&mut p);
            self.goal_probe.set(Some(p));
        }
    }

    pub fn check(&self) -> Result<()> {
        #[cfg(test)]
        let record = |code| {
            self.observe_goal(|p| {
                assert_eq!(p.check, 0);
                p.check = code;
            })
        };
        let cancelled = self.cancelled.load(Ordering::Relaxed);
        if cancelled || self.stopping() {
            #[cfg(test)]
            record(if cancelled { 2 } else { 3 });
            bail!("Interrupted");
        }
        if self.deadline.get().is_some_and(|t| Instant::now() >= t) {
            #[cfg(test)]
            record(4);
            bail!("Task time limit reached");
        }
        #[cfg(test)]
        record(1);
        Ok(())
    }
    pub fn line(&self) -> Option<String> {
        self.line_with(|| {}).map(|line| line.text)
    }
    pub(crate) fn line_with(&self, mut poll: impl FnMut()) -> Option<Input> {
        crate::terminal::active(false);
        if self.stopping() {
            return None;
        }
        if let Some(line) = self.pending.borrow_mut().pop_front() {
            return Some(line);
        }
        loop {
            poll();
            if self.cancelled.swap(false, Ordering::Relaxed) && !crate::terminal::enabled() {
                ui_eprint!("\ncoder> ");
            }
            match self
                .input
                .as_ref()?
                .recv_timeout(Duration::from_millis(100))
            {
                Ok(s) => return (!self.stopping()).then_some(s),
                Err(mpsc::RecvTimeoutError::Disconnected) => return None,
                Err(_) if self.stopping() => return None,
                Err(_) => {}
            }
        }
    }
    pub fn queue(&self) -> Option<&crate::terminal::Queue> {
        self._screen.as_ref().map(|guard| &guard.1)
    }
    /// A dedicated localhost fixture has no terminal input channel. Do not
    /// interpret instructions from the graph or provider as queued input.
    pub(crate) fn fixture_notes(&mut self) {
        self.fixture_steering = true;
        self.unreserve(
            ["fixture note A", "fixture note B", "fixture note A"]
                .into_iter()
                .map(|note| Input::from(note.to_owned())),
        );
    }
    /// Yield to queued user input before another autonomous continuation.
    pub(crate) fn goal_waiting(&self) -> bool {
        if let Some(q) = self.queue() {
            let lines = q.lines();
            let waiting = !lines.is_empty();
            #[cfg(test)]
            let len = lines.len() as u64;
            drop(lines);
            #[cfg(test)]
            self.observe_goal(|p| {
                assert!(
                    p.queue
                        .replace([1, len, len, 0, 1 + u64::from(waiting)])
                        .is_none()
                );
            });
            return waiting;
        }
        let mut pending = self.pending.borrow_mut();
        #[cfg(test)]
        let before = pending.len() as u64;
        #[cfg(test)]
        let mut stashed = false;
        if pending.is_empty()
            && let Some(input) = self.input.as_ref().and_then(|rx| rx.try_recv().ok())
        {
            pending.push_back(input);
            #[cfg(test)]
            {
                stashed = true;
            }
        }
        let waiting = !pending.is_empty();
        #[cfg(test)]
        self.observe_goal(|p| {
            let values = [
                2,
                before,
                pending.len() as u64,
                stashed.into(),
                1 + u64::from(waiting),
            ];
            assert!(p.queue.replace(values).is_none());
        });
        waiting
    }

    pub fn can_steer(&self) -> bool {
        (self.fixture_steering
            || self.tty && self.interactive
            || self.task.as_ref().is_some_and(|task| task.message))
            && !self.ws_off.get()
            && self.cost_limit.is_none()
    }
    pub fn reserve(&self) -> Option<Input> {
        let eligible = |line: &Input| {
            if line.queued_text() {
                return !line.prompt().trim().is_empty();
            }
            let s = &line.text;
            !s.trim().is_empty()
                && !s.trim_start().starts_with(['!', '/'])
                && crate::images::references(s).next().is_none()
                && crate::images::mentioned(s).next().is_none()
        };
        if let Some(q) = self.queue() {
            let mut q = q.lines();
            return if q.front().is_some_and(eligible) {
                q.pop_front()
            } else {
                None
            };
        }
        let mut q = self.pending.borrow_mut();
        if q.is_empty() {
            q.push_back(self.input.as_ref()?.try_recv().ok()?);
        }
        if q.front().is_some_and(eligible) {
            q.pop_front()
        } else {
            None
        }
    }
    /// Restore one ordered batch ahead of later arrivals. A concurrent Up key
    /// must see either the entire returned batch or none of it.
    pub fn unreserve(&self, lines: impl DoubleEndedIterator<Item = Input>) {
        let restore = |q: &mut VecDeque<Input>| {
            for line in lines.rev() {
                q.push_front(line);
            }
        };
        if let Some(q) = self.queue() {
            restore(&mut q.lines())
        } else {
            restore(&mut self.pending.borrow_mut())
        }
    }
    pub fn steering(&self) -> Vec<Input> {
        if let Some(queue) = self.queue() {
            let mut q = queue.lines();
            let n = q
                .iter()
                .take_while(|s| {
                    s.expanded.is_some()
                        || (!s.text.starts_with('!') && !crate::console::is_command(&s.text))
                })
                .count();
            return q.drain(..n).collect();
        }
        let mut lines = Vec::new();
        while self
            .pending
            .borrow()
            .front()
            .is_some_and(|s| !s.text.trim_start().starts_with(['!', '/']))
        {
            if let Some(s) = self.pending.borrow_mut().pop_front() {
                lines.push(s)
            }
        }
        if self.tty
            && let Some(input) = &self.input
        {
            for line in input.try_iter() {
                if line.text.starts_with(['/', '!']) || !self.pending.borrow().is_empty() {
                    self.pending.borrow_mut().push_back(line);
                } else if !line.text.trim().is_empty() {
                    lines.push(line);
                }
            }
        }
        lines
    }
    pub fn delta(&self, text: &str) {
        self.text.borrow_mut().push_str(text);
        if let Some(s) = &self.acp {
            s.text("agent_message_chunk", text)
        }
        if self.json {
            ui_println!("{}", json!({"type":"text","delta":text}));
        }
        if crate::terminal::enabled() {
            crate::terminal::delta(text);
        } else if self.interactive {
            ui_print!("{}", crate::terminal::clean(text));
            let _ = io::stdout().flush();
        }
    }
    pub fn discard_stream(&self) {
        self.summaries.borrow_mut().clear();
        if crate::terminal::enabled() {
            crate::terminal::retry();
            self.text.borrow_mut().clear();
        } else {
            self.reset_stream();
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
    fn finish_text(&self, text: &str) {
        let suffix = text.strip_prefix(self.text.borrow().as_str());
        if let Some(rest) = suffix.filter(|s| !s.is_empty()) {
            self.delta(rest);
        }
    }
    pub(crate) fn continue_response<'a>(
        &self,
        text: &str,
        messages: impl Iterator<Item = &'a str>,
    ) {
        self.finish_text(text);
        if crate::terminal::enabled() {
            crate::terminal::continuation(messages);
            self.text.borrow_mut().clear();
        } else {
            self.reset_stream();
        }
    }
    pub fn complete(&self, text: &str) {
        self.finish_text(text);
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

// Isolated sanity controls for nonempty and interrupted paths. No reader
// thread, terminal input, extra probe on the live controller or receipt rows.
#[cfg(test)]
pub(crate) fn verify_goal_probe() {
    let mut c = Control::base(Arc::new(AtomicBool::new(false)));
    let (tx, rx) = mpsc::channel();
    tx.send(Input::from(String::from("first"))).unwrap();
    tx.send(Input::from(String::from("second"))).unwrap();
    drop(tx);
    c.input = Some(rx);
    for expected in [[2, 0, 1, 1, 2], [2, 1, 1, 0, 2]] {
        c.goal_probe.set(Some(GoalProbe::default()));
        assert!(c.goal_waiting());
        let p = c.goal_probe.take().unwrap();
        assert_eq!(p.queue, Some(expected));
        assert_eq!(p.check, 0);
    }
    // Consume each occurrence once to expose any extra receive by the tap.
    assert!(c.pending.get_mut().pop_front().unwrap().text == "first");
    assert!(c.pending.get_mut().is_empty());
    assert!(c.input.take().unwrap().try_recv().unwrap().text == "second");
    c.cancelled.store(true, Ordering::Relaxed);
    c.goal_probe.set(Some(GoalProbe::default()));
    assert!(c.check().is_err());
    assert_eq!(c.goal_probe.take().unwrap().check, 2);
    assert!(c.cancelled.load(Ordering::Relaxed));
}

#[test]
fn channel_sample() {
    let cases: &[(&[u64], &[u64])] = &[
        (&[], &[]),
        (&[], &[7, 9]),
        (&[4, 5], &[7, 9]),
        (&[], &[7, 7, 9]),
        (&[4], &[]),
    ];
    let mut rows = Vec::new();
    for (case, &(pending, channel)) in cases.iter().enumerate() {
        let mut control = Control::base(Arc::new(AtomicBool::new(false)));
        let (tx, rx) = mpsc::channel();
        control.input = Some(rx);
        control
            .pending
            .get_mut()
            .extend(pending.iter().map(|n| Input::from(n.to_string())));
        for n in channel {
            tx.send(Input::from(n.to_string())).unwrap();
        }
        drop(tx);

        let mut row = vec![case as u64];
        let buffered = pending.len().max(usize::from(!channel.is_empty()));
        for _ in 0..2 {
            let waiting = control.goal_waiting();
            let len = control.pending.borrow().len();
            assert_eq!((waiting, len), (buffered != 0, buffered));
            row.extend([u64::from(waiting), len as u64]);
        }
        // Bound the drain by the supplied occurrences, including duplicates.
        for (i, expected) in pending.iter().chain(channel).enumerate() {
            let mut polls = 0;
            let input = control.line_with(|| polls += 1).expect("early EOF");
            assert_eq!(polls, usize::from(i >= buffered));
            assert_eq!(
                control.pending.borrow().len(),
                buffered.saturating_sub(i + 1)
            );
            assert_eq!(input.text, expected.to_string());
            row.push(input.text.parse::<u64>().unwrap());
        }
        assert_eq!(control.line(), None);
        let waiting = control.goal_waiting();
        let len = control.pending.borrow().len();
        assert_eq!((waiting, len), (false, 0));
        row.extend([u64::from(waiting), len as u64]);
        rows.push(row);
    }
    crate::receipts::observe("channelSample.json", &rows);
}

#[cfg(test)]
impl Control {
    pub(crate) fn prebusy_fixture(
        guard: crate::terminal::Guard,
        input: mpsc::Receiver<Input>,
    ) -> Self {
        Self {
            interactive: true,
            input: Some(input),
            _screen: Some(guard),
            ..Self::base(Arc::default())
        }
    }
}
