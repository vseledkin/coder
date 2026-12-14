//! Keep request, stream and network recovery budgets separate for each model call.

// Rust guideline compliant 2026-08-12

mod plan;

use super::Control;
use anyhow::{Result, bail};
use plan::Step;
use serde_json::json;
use std::{error::Error, io::ErrorKind, time::Duration};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Cause {
    Server,
    Stream,
    Malformed,
    Network,
    LocalRefusal,
    Disconnected,
}

#[derive(Debug)]
pub(super) struct Retry {
    pub cause: Cause,
    pub delay: Option<f64>,
    pub status: Option<u16>,
    pub reason: String,
}

impl std::fmt::Display for Retry {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.reason)
    }
}
impl Error for Retry {}

pub(super) fn interrupted() -> anyhow::Error {
    Retry::new(Cause::Stream, "Stream ended without a completed response").into()
}

pub(super) fn retry_after(raw: &str, now: f64) -> Option<f64> {
    let seconds = raw.trim().parse::<f64>().ok().or_else(|| {
        let date = chrono::DateTime::parse_from_rfc2822(raw).ok()?;
        Some(date.timestamp() as f64 - now)
    })?;
    seconds.is_finite().then_some(seconds.max(0.0))
}

impl Retry {
    pub fn new(cause: Cause, reason: impl Into<String>) -> Self {
        Self {
            cause,
            reason: reason.into(),
            delay: None,
            status: None,
        }
    }

    pub fn network(error: reqwest::Error) -> anyhow::Error {
        if error.is_builder() {
            return error.without_url().into();
        }
        let host = error
            .url()
            .and_then(reqwest::Url::host_str)
            .unwrap_or("provider");
        let local = super::proxy::local(host);
        let mut cause = Cause::Network;
        let mut description = "the network request failed";
        let mut source = error.source();
        while let Some(e) = source {
            let message = e.to_string().to_ascii_lowercase();
            if message.contains("certificate") || message.contains("unknownissuer") {
                return anyhow::anyhow!(
                    "No answer from {host}. TLS certificate verification failed."
                );
            }
            if message.contains("dns error") || message.contains("failed to lookup address") {
                cause = Cause::Disconnected;
                description = "the host name could not be resolved";
            }
            if let Some(io) = e.downcast_ref::<std::io::Error>() {
                match io.kind() {
                    ErrorKind::ConnectionRefused => {
                        cause = if local {
                            Cause::LocalRefusal
                        } else {
                            Cause::Disconnected
                        };
                        description = "the connection was refused";
                    }
                    ErrorKind::ConnectionAborted
                    | ErrorKind::ConnectionReset
                    | ErrorKind::BrokenPipe
                    | ErrorKind::NetworkDown
                    | ErrorKind::NetworkUnreachable
                    | ErrorKind::HostUnreachable => {
                        cause = Cause::Disconnected;
                        description = "the network connection was lost";
                    }
                    _ => {}
                }
            }
            source = e.source();
        }
        if error.is_timeout() {
            cause = Cause::Network;
            description = "the request timed out";
        }
        Retry::new(cause, format!("No answer from {host}. {description}.")).into()
    }
}

fn reconnect_delay(failures: u64) -> f64 {
    [5., 10., 20., 40., 60.][failures.min(4) as usize]
}

fn backoff(n: u64) -> f64 {
    let jitter = getrandom::u32().map_or(1.0, |x| 0.9 + 0.2 * f64::from(x) / f64::from(u32::MAX));
    0.2 * 2f64.powi(n.min(32) as i32) * jitter
}

#[derive(Default)]
pub(super) struct Recovery {
    requests: u64,
    streams: u64,
    connections: u64,
    malformed: bool,
    waited: Duration,
}

impl Recovery {
    /// Return the completed backoff, distinguishing a zero wait from immediate fallback.
    pub fn retry(
        &mut self,
        control: &Control,
        err: &Retry,
        websocket: bool,
    ) -> Result<Option<f64>> {
        let fallback = websocket && !control.ws_off.get();
        let request_limit = if err.cause == Cause::LocalRefusal {
            control.retries.min(2)
        } else {
            control.retries
        };
        if err.cause == Cause::Malformed && std::mem::replace(&mut self.malformed, true) {
            return self.exhausted(err);
        }
        let step = plan::next(
            err.cause,
            self.requests < request_limit,
            control.reconnect,
            err.delay.is_some(),
            self.streams < control.stream_retries,
            fallback,
        );
        if step != Step::Request {
            self.requests = 0;
        }
        let (layer, attempt, limit, delay) = match step {
            Step::Stop => return self.exhausted(err),
            Step::Request => {
                let seconds = err.delay.unwrap_or_else(|| backoff(self.requests));
                ("request", &mut self.requests, Some(request_limit), seconds)
            }
            Step::Reconnect => {
                let seconds = reconnect_delay(self.connections);
                ("connection", &mut self.connections, None, seconds)
            }
            Step::Fallback if err.delay.is_none() => {
                self.fallback(control);
                return Ok(None);
            }
            Step::Stream | Step::Fallback => {
                let seconds = err.delay.unwrap_or_else(|| backoff(self.streams));
                (
                    "stream",
                    &mut self.streams,
                    Some(control.stream_retries),
                    seconds,
                )
            }
        };
        // Compare elapsed and requested waits at the same precision used for
        // sleeping. Floating point addition can reject an exact 0.1 + 0.2 s cap.
        let duration = Duration::try_from_secs_f64(delay)?;
        let Some(total) = self.waited.checked_add(duration) else {
            return self.exhausted(err);
        };
        if control.budget.is_some_and(|cap| total > cap) {
            return self.exhausted(err);
        }
        *attempt += 1;
        if let Some(task) = &control.task {
            task.log(format_args!(
                "model call failed; retrying in {delay}s ({layer} retry {attempt})"
            ))?;
        }
        control.discard_stream();
        if let Some(s) = &control.acp {
            s.retry();
        }
        let suffix = limit.map(|n| format!("/{n}")).unwrap_or_default();
        if crate::terminal::enabled() {
            crate::terminal::retry_wait(Some((
                duration,
                format!("{err} · {layer} {attempt}{suffix}"),
            )));
        } else {
            ui_eprintln!("{layer} retry {attempt}{suffix} in {delay:.1}s ({err})");
        }
        if control.json {
            ui_println!(
                "{}",
                json!({"type":"retry","layer":layer,"status":err.status,"reason":err.reason,
                "attempt":attempt,"max_retries":limit,"wait_s":delay,"retry_at":crate::auth::now()+delay,
                "waiting_for_network":layer=="connection"})
            );
        }
        let waited = control.wait(duration);
        crate::terminal::retry_wait(None);
        waited?;
        self.waited = total;
        if step == Step::Fallback {
            self.fallback(control);
        }
        Ok(Some(delay))
    }

    fn fallback(&mut self, control: &Control) {
        control.discard_stream();
        control.ws_off.set(true);
        self.streams = 0;
        super::notice_fallback(control);
    }

    fn exhausted(&self, err: &Retry) -> Result<Option<f64>> {
        if !self.waited.is_zero() {
            bail!(
                "{err} Gave up after retrying for {:.1}s.",
                self.waited.as_secs_f64()
            );
        }
        bail!("{err}");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reconnection_waits_level_off_after_a_minute() {
        assert_eq!(
            [0, 1, 2, 3, 4, 5, u64::MAX].map(reconnect_delay),
            [5., 10., 20., 40., 60., 60., 60.]
        );
    }

    #[test]
    fn delay_parses_dates_and_finite_seconds() {
        assert_eq!(
            retry_after("Thu, 01 Jan 1970 00:26:40 GMT", 1000.0),
            Some(600.0)
        );
        assert_eq!(
            retry_after("Thu, 01 Jan 1970 00:00:00 GMT", 1000.0),
            Some(0.0)
        );
        assert_eq!(retry_after("0.5", 0.0), Some(0.5));
        for s in ["NaN", "infinity", "not an HTTP date"] {
            assert_eq!(retry_after(s, 1000.0), None);
        }
        for n in 0..8 {
            let ratio = backoff(n) / (0.2 * 2f64.powi(n as i32));
            assert!((0.9..=1.1).contains(&ratio));
        }
    }
}
