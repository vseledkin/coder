//! Trusted local fixture only: two independent Sigil runs and a read-only viewer.
//! Closing the window drops both readers. The runner still joins both hosts.

// Rust guideline compliant 2026-08-12

use coder_observe::stream::State;
use coder_scope::live::{self, Recorder};
use sigil_runtime::text::{self, Action, Adapter, Observation, SummaryOp, ToolGrant, VisitPhase};
use std::{thread, time::Duration};

struct Host {
    delay: Duration,
    fail: bool,
    sends: u32,
}

impl Adapter for Host {
    fn perform(&mut self, action: Action<'_>) -> Result<Observation, &'static str> {
        // Synthetic latency belongs to the host, never the observer.
        if !self.delay.is_zero() {
            thread::sleep(self.delay);
        }
        Ok(match action {
            Action::Summary(SummaryOp::Measure) => Observation::Blocked,
            Action::Send {
                grant: ToolGrant::Denied,
            } => {
                self.sends += 1;
                if !self.delay.is_zero() {
                    thread::sleep(self.delay * 8);
                }
                if self.fail && self.sends == 2 {
                    return Err("FixtureStop");
                }
                Observation::Ready
            }
            Action::Send { .. } | Action::Perform { .. } | Action::Reserve { .. } => {
                return Err("UnexpectedGrant");
            }
            Action::Decode if self.sends == 1 => Observation::Cutoff,
            Action::Decode => Observation::Final,
            Action::Finish if self.sends == 2 => Observation::Answer("fixture output".into()),
            _ => Observation::Ready,
        })
    }
}

fn observe<'a>(
    program: &'a sigil_lang::Program,
    host: &mut dyn Adapter,
    mut recorder: Recorder,
) -> sigil_runtime::Report<'a> {
    let report = text::execute_observed(
        program,
        "Coder",
        "fixture input".into(),
        2,
        host,
        &mut |agent, site, id, frame, phase| {
            recorder.dispatch(
                agent,
                site,
                id,
                frame,
                match phase {
                    VisitPhase::Running => State::Running,
                    VisitPhase::Returned => State::Returned,
                    VisitPhase::Failed => State::Failed,
                },
            )
        },
    );
    recorder.finish();
    report
}

fn execute(recorder: Option<Recorder>, fail: bool, delay: Duration) -> Vec<u8> {
    let program = sigil_lang::load(live::SOURCE).unwrap();
    let mut host = Host {
        fail,
        delay,
        sends: 0,
    };
    let report = if let Some(recorder) = recorder {
        observe(&program, &mut host, recorder)
    } else {
        text::execute(&program, "Coder", "fixture input".into(), 2, &mut host)
    };
    assert_eq!(report.exit(), if fail { "FixtureStop" } else { "success" });
    assert_eq!(host.sends, 2);
    serde_json::to_vec(&report).unwrap()
}

// No window or clock input to this receipt. The report comparison is performed
// before projecting the reader's independently decoded, atomic observations.
fn receipt(links: bool) {
    let mut edges = Vec::new();
    let mut rows = Vec::new();
    for fail in [false, true] {
        let run = 1 + u64::from(fail);
        let baseline = execute(None, fail, Duration::ZERO);
        let (writer, mut feed) = live::channel(run, 128).unwrap();
        assert_eq!(execute(Some(writer), fail, Duration::ZERO), baseline);
        feed.poll();
        for (seq, event) in feed.batch() {
            if event.phase == State::Running {
                use live::Link;
                let (from, kind) = match feed.incoming(event.id) {
                    None => (0, 0),
                    Some(Link::Control(id)) => (id, 1),
                    Some(Link::Call(id)) => (id, 2),
                };
                edges.push([run, event.id, from, kind]);
            }
            let code = match event.phase {
                State::Running => 1,
                State::Returned => 2,
                State::Failed => 3,
                _ => panic!("unexpected dispatch state"),
            };
            rows.push([
                run,
                seq,
                event.id,
                event.site.into(),
                code,
                event.lane.into(),
            ]);
        }
        let (writer, feed) = live::channel(run + 2, 1).unwrap();
        drop(feed);
        assert_eq!(execute(Some(writer), fail, Duration::ZERO), baseline);
        let (writer, mut feed) = live::channel(run + 4, 1).unwrap();
        assert_eq!(execute(Some(writer), fail, Duration::ZERO), baseline);
        feed.poll();
        assert!(feed.batch().next().is_none());
    }
    if links {
        println!("{}", serde_json::to_string(&edges).unwrap());
    } else {
        println!("{}", serde_json::to_string(&rows).unwrap());
    }
}

fn main() -> eframe::Result {
    if let Some(arg) = std::env::args().nth(1)
        && matches!(arg.as_str(), "--receipt" | "--edges")
    {
        receipt(arg == "--edges");
        return Ok(());
    }
    let mut feeds = Vec::new();
    let mut jobs = Vec::new();
    for fail in [false, true] {
        // A paused second view can expire before the failed send returns.
        let retention = if fail { 48 } else { 128 };
        let (writer, feed) = live::channel(getrandom::u64().unwrap(), retention).unwrap();
        feeds.push(feed);
        jobs.push(thread::spawn(move || {
            execute(Some(writer), fail, Duration::from_millis(175))
        }));
    }
    let result = coder_scope::run(feeds);
    for job in jobs {
        job.join().expect("fixture host failed");
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::mpsc;

    // Only the synthetic provider waits. The observer never waits for an
    // acknowledgment and has no handle to release or cancel the request.
    struct DelayedReply {
        host: Host,
        pending: mpsc::Sender<()>,
        reply: mpsc::Receiver<()>,
    }

    impl Adapter for DelayedReply {
        fn perform(&mut self, action: Action<'_>) -> Result<Observation, &'static str> {
            if matches!(action, Action::Send { .. }) && self.host.sends == 0 {
                self.pending.send(()).unwrap();
                self.reply.recv_timeout(Duration::from_secs(10)).unwrap();
            }
            self.host.perform(action)
        }
    }

    #[test]
    fn pending_send_is_visible_and_dropping_the_viewer_cannot_cancel_it() {
        let expected = execute(None, false, Duration::ZERO);
        let (writer, mut feed) = live::channel(7, 128).unwrap();
        let (pending, ready) = mpsc::channel();
        let (release, reply) = mpsc::channel();
        let job = thread::spawn(move || {
            let mut host = DelayedReply {
                host: Host {
                    delay: Duration::ZERO,
                    fail: false,
                    sends: 0,
                },
                pending,
                reply,
            };
            let program = sigil_lang::load(live::SOURCE).unwrap();
            let report = observe(&program, &mut host, writer);
            serde_json::to_vec(&report).unwrap()
        });
        ready.recv_timeout(Duration::from_secs(10)).unwrap();
        feed.poll();
        let (seq, last) = feed.batch().last().unwrap();
        assert_eq!((seq, last.site, last.phase), (25, 12, State::Running));
        drop(feed);
        release.send(()).unwrap();
        assert_eq!(job.join().unwrap(), expected);
    }
}
