//! Test-only foreground delivery observer. No changes to sigil-runtime or to provider routing.

// Rust guideline compliant 2026-08-12

use super::{
    Action, Adapter, Binding, Local, Observation, Phase, Program, Session, ToolGrant, text,
};
use clap::Parser;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use sigil_runtime::text::VisitPhase;
use std::{
    cell::RefCell,
    env, fs,
    io::Write,
    os::unix::fs::MetadataExt,
    path::PathBuf,
    process::{Command, ExitCode, Stdio},
    sync::atomic::{AtomicU64, Ordering},
    thread,
    time::{Duration, Instant},
};
use tiny_http::{Header, Request, Response, Server};
use wait_timeout::ChildExt;

// The child owns exactly one dispatch. The only cross-thread trace state is a clock;
// increment on the peer *before* replying, never on the basis of a send count.
static CLOCK: AtomicU64 = AtomicU64::new(0);
thread_local! {
    static LOG: RefCell<Option<Trace>> = const { RefCell::new(None) };
}
#[derive(Default)]
struct Trace {
    evidence: bool,
    paid: Option<Paid>,
    slot: Option<SlotLog>,
    cuts: Option<Vec<StampCut>>,
    events: Vec<Event>,
    report: Option<Value>,
    admission: Option<Vec<Sample>>,
    decisions: Option<Vec<(u64, crate::control::GoalProbe)>>,
}

// Aliases of reviewed sites. In particular 'final' is not 'finish', and 'auto'
// calls a child agent. Unrecognized names are rejected outside the callback.
const SITES: &[(&str, &str)] = &[
    ("Coder", "open"),
    ("Coder", "turn"),
    ("Coder", "edit"),
    ("Coder", "budget"),
    ("Coder", "drain"),
    ("Coder", "gate"),
    ("Coder", "auto"),
    ("CompactContext", "measure"),
    ("Coder", "recheck"),
    ("Coder", "progress"),
    ("Coder", "context"),
    ("Coder", "fit"),
    ("Coder", "ask"),
    ("Coder", "prior"),
    ("Coder", "decode"),
    ("Coder", "accept"),
    ("Coder", "classify"),
    ("Coder", "reserve"),
    ("Coder", "tools"),
    ("Coder", "finish"),
    ("Coder", "final"),
    ("Coder", "queue"),
];
fn site(agent: &str, name: &str) -> u64 {
    SITES
        .iter()
        .position(|&(a, n)| a == agent && n == name)
        .map_or(0, |i| i as u64 + 1)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u64)]
pub(in crate::agent) enum Point {
    Running = 1,
    Returned,
    Failed,
    Open,
    Begin,
    Prepared,
    Send,
    Received,
    Settled,
    Checked,
    Deliver,
    Delivered,
    Skipped,
    Consider,
    Declined,
    Saved,
    NativeStop,
    Peer,
    GraphExit,
    DispatchExit,
}
use Point::*;

struct Event {
    reply: Option<Value>,
    seq: u64,
    point: Point,
    site: u64,
    id: usize,
    frame: usize,
    result: u64,
    state: Option<State>,
    wire_bound: bool,
}
impl Event {
    fn new(point: Point, result: u64) -> Self {
        Self {
            reply: None,
            seq: CLOCK.fetch_add(1, Ordering::SeqCst) + 1,
            point,
            site: 0,
            id: 0,
            frame: 0,
            result,
            state: None,
            wire_bound: false,
        }
    }
}

// Keep raw identities within this one process. No identity, path, content or hash
// is serialized to the child output. Keep directory identity across file rewrites.
struct State {
    dir: PathBuf,
    directory: (u64, u64),
    record: String,
    cwd: PathBuf,
    provider: uuid::Uuid,
    meta: Value,
    items: Vec<Value>,
    journal: Vec<Value>,
    transport: Vec<Value>,
}
impl State {
    fn read() -> Self {
        let mut state = Self::snapshot();
        state.transport = fs::read_to_string(
            PathBuf::from("trace")
                .join(&state.record)
                .join("requests.jsonl"),
        )
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
        state
    }
    // Cost and user submission precede Transport::configure_session. Do not
    // initialize the trace on behalf of the controller to observe those cuts.
    fn snapshot() -> Self {
        let mut dirs = fs::read_dir("sessions").unwrap();
        let dir = dirs.next().unwrap().unwrap().path().canonicalize().unwrap();
        assert!(dirs.next().is_none());
        let stat = fs::metadata(&dir).unwrap();
        let read = |file: &str| {
            serde_json::from_slice::<Value>(&fs::read(dir.join(file)).unwrap()).unwrap()
        };
        let info = read("session.json");
        let record = info["id"].as_str().unwrap().to_owned();
        let cwd = PathBuf::from(info["cwd"].as_str().unwrap());
        assert!(dir.file_name().unwrap() == record.as_str());
        let meta = read(".state/meta.json");
        let provider = uuid::Uuid::parse_str(meta["session_id"].as_str().unwrap()).unwrap();
        assert!(!provider.is_nil());
        let items = read("transcript.json")["items"].as_array().unwrap().clone();
        let journal = fs::read_to_string(dir.join("log/journal.jsonl"))
            .unwrap()
            .lines()
            .map(|s| serde_json::from_str(s).unwrap())
            .collect::<Vec<Value>>();
        assert!(journal[0]["type"] == "session" && journal[0]["id"] == record);
        assert!(!dir.join(".state/pending.json").try_exists().unwrap());
        assert!(meta["billing_receipt"].is_null());
        Self {
            dir,
            directory: (stat.dev(), stat.ino()),
            record,
            cwd,
            provider,
            meta,
            items,
            journal,
            transport: Vec::new(),
        }
    }
    fn live(s: &Session) -> Self {
        let d = Self::read();
        assert!(s.dir.0.canonicalize().unwrap() == d.dir && s.record.id == d.record);
        assert!(s.extra["session_id"] == d.meta["session_id"] && s.items == d.items);
        let g = s.goal.as_ref().unwrap();
        assert!(json!(g) == d.meta["thread_goal"]);
        assert_eq!(g.active(), d.meta["thread_goal"]["status"] == "active");
        let live = s.meta(d.meta["status"].as_str().unwrap());
        for k in [
            "generation",
            "last_billing_id",
            "model_calls",
            "turn",
            "transcript_sha",
        ] {
            assert!(live[k] == d.meta[k], "live/durable mismatch: {k}");
        }
        d
    }
    fn count(&self, kind: &str) -> u64 {
        self.journal.iter().filter(|v| v["type"] == kind).count() as u64
    }
}

pub(super) fn armed() -> bool {
    LOG.with_borrow(Option::is_some)
}

// Never perform I/O, inspect the host, assert, or block from the interpreter callback.
fn observe(agent: &str, name: &str, id: usize, frame: usize, phase: VisitPhase) {
    let mut e = Event::new(
        match phase {
            VisitPhase::Running => Running,
            VisitPhase::Returned => Returned,
            VisitPhase::Failed => Failed,
        },
        0,
    );
    e.site = site(agent, name);
    e.id = id;
    e.frame = frame;
    LOG.with_borrow_mut(|slot| {
        if let Some(log) = slot {
            log.events.push(e)
        }
    });
}

pub(in crate::agent) fn mark(s: &Session, point: Point, result: u64) {
    if !armed() {
        return;
    }
    let mut e = Event::new(point, result);
    e.state = Some(State::live(s));
    if point == Settled {
        sample(s, Stage::Settlement, result, [false; 2], || false);
    }
    LOG.with_borrow_mut(|slot| slot.as_mut().unwrap().events.push(e));
}

// No synthetic observations: delegate the grant and every operation, including
// unselected ones. Capture only successful returns on the path under test.
struct Bound<'a, 's>(&'a mut Local<'s>);
impl Bound<'_, '_> {
    fn session(&self) -> &Session {
        let Binding::Borrowed(s) = &self.0.binding else {
            panic!("not the terminal session")
        };
        assert!(self.0.control.interactive && self.0.control.acp.is_none());
        assert_eq!(
            self.0.control.context_policy,
            crate::agent::context::Policy::Full
        );
        assert_eq!(self.0.grant, ToolGrant::Goal);
        assert!(
            self.0.http.session_id.simple().to_string() == s.extra["session_id"].as_str().unwrap()
        );
        s
    }
}
impl Adapter for Bound<'_, '_> {
    fn tool_grant(&self) -> ToolGrant {
        self.0.tool_grant()
    }
    fn perform(&mut self, action: Action<'_>) -> Result<Observation, &'static str> {
        let point = match &action {
            Action::Open(_) => Some(Open),
            Action::Begin => Some(Begin),
            Action::Prepare => Some(Prepared),
            Action::Send { grant } => {
                assert_eq!(*grant, ToolGrant::Goal);
                mark(self.session(), Send, 0);
                Some(Received)
            }
            Action::Finish => Some(Settled),
            Action::FinishView => Some(Checked),
            Action::DeliverNext => {
                assert!(self.0.phase == Phase::Closed && self.0.answer.is_some());
                mark(self.session(), Deliver, 0);
                Some(Deliver)
            }
            _ => None,
        };
        let observed = self.0.perform(action)?;
        if let Some(p) = point {
            assert!(self.0.view.is_none() && self.0.finalization.is_none());
            let (p, outcome) = match (p, &observed) {
                (Deliver, Observation::Delivered) => {
                    assert!(self.0.phase == Phase::Idle && self.0.answer.is_none());
                    (Delivered, 0)
                }
                (Deliver, Observation::Skip) => {
                    assert!(self.0.phase == Phase::Closed && self.0.answer.is_some());
                    (Skipped, 0)
                }
                (Settled, Observation::Answer(_)) => (Settled, 1),
                (Settled, Observation::GoalStopped(_)) => (Settled, 2),
                (Received, Observation::Ready) => {
                    assert!(
                        self.0.phase == Phase::Received
                            && self.0.received.is_some()
                            && self.0.usage.is_some()
                    );
                    (p, 0)
                }
                (Checked, Observation::Ready) => {
                    assert!(self.0.phase == Phase::Closed && self.0.answer.is_some());
                    (p, 0)
                }
                (Open | Begin | Prepared, Observation::Ready) => (p, 0),
                _ => panic!("unexpected foreground host outcome"),
            };
            mark(self.session(), p, outcome);
            if p == Received {
                LOG.with_borrow_mut(|slot| {
                    let log = slot.as_mut().unwrap();
                    if log.cuts.is_some() {
                        let Some(crate::agent::ProviderReply::Responses(body)) = &self.0.received
                        else {
                            panic!("missing native Responses reply")
                        };
                        assert!(self.0.usage.as_ref() == body.get("usage"));
                        let event = log.events.last_mut().unwrap();
                        assert_eq!(event.point, Received);
                        event.reply = Some(body.clone());
                    }
                });
            }
        }
        Ok(observed)
    }
}

pub(super) fn execute<'p>(
    program: &'p Program,
    limit: u32,
    local: &mut Local<'_>,
) -> sigil_runtime::Report<'p> {
    let mut bound = Bound(local);
    let report = text::execute_observed(
        program,
        "Coder",
        String::new(),
        limit,
        &mut bound,
        &mut observe,
    );
    mark(bound.session(), GraphExit, u64::from(report.succeeded()));
    LOG.with_borrow_mut(|slot| {
        let log = slot.as_mut().unwrap();
        assert!(
            log.report
                .replace(serde_json::to_value(&report).unwrap())
                .is_none()
        );
    });
    report
}

#[derive(Clone, Copy)]
struct Case {
    cap: u64,
    limit: u32,
    replies: usize,
    retry: bool,
    complete: bool,
    usd: Option<&'static str>,
}
fn scenario(n: u64) -> Case {
    let (cap, limit, replies, retry, complete) = match n {
        0 => (54, 3, 2, false, false),
        1 => (27, 3, 1, false, false),
        2 => (100, 1, 1, false, false),
        3 => (54, 3, 2, true, false),
        4 => (100, 3, 2, false, true),
        5 => (100, 3, 1, false, true),
        6 => (100, 3, 2, false, true),
        7 => (100, 3, 1, false, false),
        _ => panic!("unknown schedule"),
    };
    Case {
        cap,
        limit,
        replies,
        retry,
        complete,
        usd: match n {
            6 => Some("0.04"),
            7 => Some("0.03"),
            _ => None,
        },
    }
}
fn command(c: Case) -> String {
    format!("/goal --budget {} verify the ledger", c.cap)
}
fn message(n: usize) -> Value {
    json!({"type":"message","role":"assistant","content":[{"type":"output_text","text":format!("section {n} checked")} ]})
}
fn completion() -> Value {
    json!({"type":"function_call","name":"update_goal","call_id":"finish","arguments":json!({"status":"complete"}).to_string()})
}
fn wire_items(s: &State) -> Vec<Value> {
    let mut items = s.items.clone();
    for item in &mut items {
        if item["type"] == "message"
            && let Some(id) = item.as_object_mut().unwrap().remove("id")
        {
            assert!(id.is_null());
        }
    }
    items
}

struct Wire {
    evidence: Option<u64>,
    decision: bool,
    events: Vec<Event>,
    first: Option<Value>,
    replies: usize,
}
impl Wire {
    fn attempt(&mut self, mut req: Request, c: Case) {
        assert_eq!(req.method(), &tiny_http::Method::Post);
        assert_eq!(req.url(), "/responses");
        assert!(self.replies < c.replies, "unexpected extra POST");
        let key = req
            .headers()
            .iter()
            .find(|h| h.field.equiv("session_id"))
            .unwrap();
        let id = uuid::Uuid::parse_str(key.value.as_str()).unwrap();
        if self.evidence.is_some() {
            assert_eq!(
                req.headers()
                    .iter()
                    .filter(|h| h.field.equiv("session_id"))
                    .count(),
                1
            );
            assert!(key.value.as_str() == id.to_string());
        }
        assert!(!req.headers().iter().any(|h| h.field.equiv("authorization")));
        let mut raw = Vec::new();
        req.as_reader().read_to_end(&mut raw).unwrap();
        let body: Value = serde_json::from_slice(&raw).unwrap();
        let mut e = Event::new(Peer, 0);
        let s = State::read();
        // The trace appends before transport. The peer still holds this POST,
        // so its response cannot already be present. Bind bytes, not just counts.
        let request = s.transport.last().unwrap();
        assert_eq!(request["kind"], "request");
        assert_eq!(request["n"], self.events.len() + 1);
        assert_eq!(request["turn"], self.replies + 1);
        assert_eq!(request["bytes"], raw.len());
        assert!(request["sha"] == crate::session::hex(&Sha256::digest(&raw)));
        e.wire_bound = id == s.provider
            && body["prompt_cache_key"] == s.meta["session_id"]
            && body["input"].as_array().unwrap() == &wire_items(&s);
        assert!(id == s.provider && body["prompt_cache_key"] == s.meta["session_id"]);
        assert_eq!(body["stream"], false);
        assert_eq!(
            body["tools"]
                .as_array()
                .unwrap()
                .iter()
                .map(|t| t["name"].as_str().unwrap())
                .collect::<Vec<_>>(),
            ["get_goal", "update_goal"]
        );
        assert!(body["input"].as_array().unwrap() == &wire_items(&s));
        let input = body["input"].as_array().unwrap();
        assert_eq!(input.len(), 1 + 2 * self.replies);
        assert_eq!(input[0]["role"], "user");
        let prompt = input[0]["content"][0]["text"].as_str().unwrap();
        assert!(
            prompt.contains("verify the ledger")
                && prompt.ends_with(&format!("Token budget: {}; remaining: {}.", c.cap, c.cap))
        );
        if self.decision {
            assert!(body["model"] == "local" && body["store"] == false);
            assert!(body["tools"] == json!(crate::goal::tools()));
            let exact = |role: &str, text: String| json!({"type":"message","role":role,"content":[{"type":"input_text","text":text}]});
            let opening = format!(
                "Pursue this session goal: verify the ledger\n\nKeep the full objective intact. Verify each requirement against current evidence before calling update_goal with status complete. Report concrete progress; unfinished work continues automatically. Use get_goal after compaction. Only use blocked after the same unavoidable blocker persists for three consecutive goal turns. Explain the outcome before updating status. Token budget: {}; remaining: {}.",
                c.cap, c.cap
            );
            assert!(input[0] == exact("user", opening));
            if self.replies != 0 {
                let note = format!(
                    "[harness] Goal turn 2. Continue the user's active goal. Recover the objective with get_goal if needed. Take the next concrete step, verify results and use update_goal when complete or genuinely blocked. Token budget: {}; remaining: {}.",
                    c.cap,
                    c.cap - 27
                );
                assert!(input[2] == exact("developer", note));
            }
        }
        if let Some(first) = &self.first {
            assert!(input.starts_with(first["input"].as_array().unwrap()));
            assert!(
                body["instructions"] == first["instructions"] && body["tools"] == first["tools"]
            );
            if self.replies == 0 {
                assert!(body == *first, "retry changed request");
            } else {
                assert!(input[1] == message(1));
                assert_eq!(input[2]["role"], "developer");
                let note = input[2]["content"][0]["text"].as_str().unwrap();
                assert!(note.starts_with("[harness] Goal turn 2. "));
                assert!(note.ends_with(&format!(
                    "Token budget: {}; remaining: {}.",
                    c.cap,
                    c.cap - 27
                )));
            }
        } else {
            self.first = Some(body);
        }
        assert_eq!(s.count("model_call"), self.replies as u64 + 1);
        assert_eq!(s.count("usage"), self.replies as u64);
        assert_eq!(s.count("goal_continuation"), self.replies as u64);
        assert_eq!(s.meta["thread_goal"]["status"], "active");
        assert_eq!(s.meta["thread_goal"]["tokens_used"], 27 * self.replies);
        e.state = Some(s);
        let busy = c.retry && self.events.is_empty();
        let mut response = if busy {
            json!({"error":{"message":"busy"}})
        } else {
            self.replies += 1;
            let output = if c.complete && self.replies == c.replies {
                completion()
            } else {
                message(self.replies)
            };
            json!({"status":"completed","output":[output],"usage":{"input_tokens":100,"input_tokens_details":{"cached_tokens":80,"cache_write_tokens":5},"output_tokens":7}})
        };
        if let Some(case) = self.evidence {
            // Cap and quote are independent. Remove the field, not just its contents.
            assert!(!busy && self.replies == 1 && case < 2);
            if case == 0 {
                response.as_object_mut().unwrap().remove("usage").unwrap();
            }
        } else if c.usd.is_some() {
            assert!(!busy);
            response["usage"]["cost_usd"] = json!(if self.replies == 1 { 0.03 } else { 0.01 });
        }
        let status: u16 = if busy { 503 } else { 200 };
        let mut reply = Response::from_string(response.to_string())
            .with_status_code(status)
            .with_header(Header::from_bytes("Content-Type", "application/json").unwrap());
        if busy {
            reply = reply.with_header(Header::from_bytes("Retry-After", "0.01").unwrap());
        }
        // Snapshot and stamp before releasing the synchronous request. Only publish
        // an attempt on successful respond, not a timer or a client-side counter.
        e.result = u64::from(status);
        req.respond(reply).unwrap();
        e.reply = Some(response);
        self.events.push(e);
    }
}

// Report labels are actual returned outcomes, not inferred from the next site.
const OUTCOMES: &[&str] = &[
    "ready",
    "allowed",
    "probe",
    "fits",
    "done",
    "returned",
    "drained",
    "valid",
    "final",
    "tools",
    "durable",
    "completed",
    "delivered",
];
fn join_visits(trace: &mut Trace, graph: bool, c: Case) {
    let visits = if graph {
        let report = trace.report.as_ref().unwrap();
        assert_eq!(report["exit"], "success");
        assert_eq!(report["calls"], c.replies);
        assert_eq!(report["summary"]["sent"], 0);
        report["visits"].as_array().unwrap().as_slice()
    } else {
        assert!(trace.report.is_none());
        &[][..]
    };
    let mut stack = Vec::<(u64, usize, usize)>::new();
    let mut opened = 0;
    for e in &mut trace.events {
        match e.point {
            Running | Returned | Failed => {
                assert_ne!(e.point, Failed);
                assert_ne!(e.site, 0, "unreviewed visit");
                let v = &visits[e.id - 1];
                assert_eq!(v["id"], e.id);
                assert_eq!(v["frame"], e.frame);
                assert_eq!(
                    site(v["agent"].as_str().unwrap(), v["site"].as_str().unwrap()),
                    e.site
                );
                let handle = (e.site, e.id, e.frame);
                if e.point == Running {
                    opened += 1;
                    assert_eq!(e.id, opened);
                    assert_eq!(e.frame, stack.last().map_or(0, |p| p.1));
                    if e.frame != 0 {
                        assert_eq!(stack.last().unwrap().0, site("Coder", "auto"));
                    }
                    stack.push(handle);
                } else {
                    assert_eq!(stack.pop(), Some(handle));
                    let outcome = v["outcome"].as_str().unwrap();
                    e.result = OUTCOMES
                        .iter()
                        .position(|&s| s == outcome)
                        .expect("unknown outcome") as u64
                        + 1;
                }
            }
            DispatchExit | GraphExit => assert!(stack.is_empty()),
            _ if graph => {
                (e.site, e.id, e.frame) = *stack.last().expect("host or wire outside dispatch");
                let expected = match e.point {
                    Open => "open",
                    Begin => "turn",
                    Prepared => "context",
                    Send | Peer | Received => "ask",
                    Settled => "finish",
                    Checked => "final",
                    Deliver | Consider | Saved | Declined | Delivered | Skipped => "queue",
                    _ => panic!("unexpected Sigil event"),
                };
                assert_eq!((e.site, e.frame), (site("Coder", expected), 0));
            }
            _ => assert!(stack.is_empty()),
        }
    }
    assert_eq!(
        opened,
        visits.len(),
        "disabled or incomplete visit observer"
    );
    assert!(stack.is_empty());
}

// Compare recorded visits, including auto/measure nesting, to this exact schedule.
// The expected path is never used to populate a receipt or manufacture an ID.
fn check_path(events: &[Event], graph: bool, c: Case) {
    let mut expected = vec![];
    let mut nodes = vec![];
    if graph {
        expected.push((Open, 0));
        nodes.push(("open", "ready"));
    }
    for i in 1..=c.replies {
        let last = i == c.replies;
        let tool = c.complete && last;
        expected.extend([
            (Begin, if graph { 0 } else { i as u64 }),
            (Prepared, 0),
            (Send, 0),
        ]);
        if c.retry && i == 1 {
            expected.push((Peer, 503));
        }
        expected.extend([
            (Peer, 200),
            (Received, 0),
            (Settled, if tool { 2 } else { 1 }),
            (Checked, 0),
        ]);
        if graph {
            nodes.extend([
                ("turn", "ready"),
                ("edit", "ready"),
                ("budget", "allowed"),
                ("drain", "ready"),
                ("gate", "probe"),
                ("auto", "done"),
                ("measure", "fits"),
                ("recheck", "allowed"),
                ("progress", "ready"),
                ("context", "ready"),
                ("fit", "ready"),
                ("ask", "returned"),
                ("prior", "drained"),
                ("decode", "valid"),
                ("accept", "ready"),
                ("classify", if tool { "tools" } else { "final" }),
            ]);
            if tool {
                nodes.extend([("reserve", "durable"), ("tools", "completed")]);
            }
            nodes.extend([
                ("finish", "final"),
                ("final", "ready"),
                ("queue", if last { "done" } else { "delivered" }),
            ]);
            if i < c.limit as usize {
                expected.extend([(Deliver, 0), (Consider, 0)]);
                if last {
                    expected.extend([(Declined, 0), (Skipped, 0)]);
                } else {
                    expected.extend([(Saved, 0), (Delivered, 0)]);
                }
            }
        } else if last {
            expected.push((NativeStop, 0));
        } else {
            expected.extend([(Consider, 0), (Saved, 0)]);
        }
    }
    if graph {
        expected.push((GraphExit, 1));
    }
    expected.push((DispatchExit, 1));
    assert_eq!(
        events
            .iter()
            .filter(|e| e.state.is_some())
            .map(|e| (e.point, e.result))
            .collect::<Vec<_>>(),
        expected
    );
    let actual = events
        .iter()
        .filter(|e| e.point == Running)
        .map(|e| {
            let end = events
                .iter()
                .find(|other| other.point == Returned && other.id == e.id)
                .unwrap();
            let (_, name) = SITES[e.site as usize - 1];
            assert_eq!(e.frame != 0, name == "measure");
            (name, OUTCOMES[end.result as usize - 1])
        })
        .collect::<Vec<_>>();
    assert_eq!(actual, nodes);
}

// Compare every host/peer boundary against the actual durable prefix at that
// instant. In particular this does not reconstruct the trace from the final log.
fn project(mut log: Trace, graph: bool, n: u64, c: Case) -> Vec<Vec<u64>> {
    log.events.sort_unstable_by_key(|e| e.seq);
    join_visits(&mut log, graph, c);
    check_path(&log.events, graph, c);
    let produced = log.cuts.as_ref().map(|cuts| producer_rows(&log, cuts));
    let first = log.events.iter().find_map(|e| e.state.as_ref()).unwrap();
    assert!(first.transport.is_empty());
    let base = first.meta["generation"].as_u64().unwrap();
    assert_eq!(first.items.len(), 1);
    assert!(first.journal[1]["recall_text"] == command(c));
    assert!(first.journal[1]["text"] == first.items[0]["content"][0]["text"]);
    let mut kinds = vec!["session", "user"];
    let mut seen = Vec::<String>::new();
    let mut prior = first;
    let mut rows = Vec::new();
    let mut asks = 0u64;
    let mut reminders = 0u64;
    let mut attempts = 0u64;
    let mut pending_status: Option<u64> = None;
    let mut accepted = 0u64;
    for (index, e) in log.events.iter().enumerate() {
        assert_eq!(e.seq, index as u64 + 1);
        let mut row = vec![
            u64::from(graph),
            n,
            e.seq,
            e.point as u64,
            e.site,
            e.id as u64,
            e.frame as u64,
            e.result,
        ];
        let Some(s) = e.state.as_ref() else {
            row.extend([0; 15]);
            rows.push(row);
            continue;
        };
        let same_session =
            first.dir == s.dir && first.directory == s.directory && first.record == s.record;
        let same_provider = first.provider == s.provider;
        assert!(same_session && same_provider);
        assert!(s.journal.starts_with(&prior.journal) && s.items.starts_with(&prior.items));
        assert!(s.transport.starts_with(&prior.transport));
        let mut extension = s.transport[prior.transport.len()..].iter();
        if let Some(code) = pending_status.take() {
            // A retry can append a response AND another request before the next
            // peer observation. A successful result instead precedes Received.
            let response = extension.next().unwrap();
            assert_eq!(response["kind"], "response");
            assert_eq!(response["n"], attempts);
            assert_eq!(response["ok"], code == 200);
            if code == 200 {
                assert_eq!(e.point, Received);
                accepted = response["n"].as_u64().unwrap();
                assert_eq!(response["usage"]["input_tokens"], 100);
                assert_eq!(response["usage"]["output_tokens"], 7);
            } else {
                assert_eq!(e.point, Peer);
                assert!(response["usage"].is_null());
            }
        }
        if e.point == Peer {
            let request = extension.next().unwrap();
            assert_eq!(request["kind"], "request");
            assert_eq!(request["n"], attempts + 1);
            attempts = request["n"].as_u64().unwrap();
            pending_status = Some(e.result);
        }
        assert!(extension.next().is_none());
        let meta = &s.meta;
        let goal = &meta["thread_goal"];
        assert!(goal["objective"] == "verify the ledger");
        assert_eq!(goal["token_budget"], c.cap);
        assert_eq!(goal["estimated"], false);
        let mut fresh = false;
        match e.point {
            Prepared => {
                asks += 1;
                kinds.push("model_call");
            }
            Settled => {
                let tool = c.complete && seen.len() + 1 == c.replies;
                let tail = &wire_items(s)[prior.items.len()..];
                if tool {
                    kinds.extend(["tool_start", "tool_end"]);
                    assert!(tail.len() == 2 && tail[0] == completion());
                    assert!(
                        tail[1]["type"] == "function_call_output"
                            && tail[1]["call_id"] == tail[0]["call_id"]
                    );
                    let preview: Value =
                        serde_json::from_str(tail[1]["output"].as_str().unwrap()).unwrap();
                    assert_eq!(preview["status"], "complete");
                    assert_eq!(preview["tokens_used"], goal["tokens_used"]);
                } else {
                    kinds.push("assistant");
                    assert!(tail == [message(seen.len() + 1)]);
                }
                kinds.push("usage");
                let usage = s.journal.last().unwrap();
                assert_eq!(usage["request"], accepted);
                assert_eq!(accepted, attempts);
                let stamp = usage["billing_id"].as_str().unwrap();
                fresh = !stamp.is_empty() && !seen.iter().any(|id| id == stamp);
                assert!(fresh);
                seen.push(stamp.to_owned());
                assert_eq!(usage["turn"], seen.len());
                assert_eq!(usage["kind"], "model_call");
                assert_eq!(usage["usage_complete"], true);
                assert_eq!(usage["cache_measured"], true);
                assert_eq!(usage["input_tokens"], 100);
                assert_eq!(usage["cached_tokens"], 80);
                assert_eq!(usage["cache_write_tokens"], 5);
                assert_eq!(usage["output_tokens"], 7);
                assert!(usage["purpose"].is_null());
            }
            Saved => {
                reminders += 1;
                kinds.push("goal_continuation");
                let [note] = &s.items[prior.items.len()..] else {
                    panic!("expected one appended reminder")
                };
                assert_eq!(note["role"], "developer");
                assert_eq!(note["content"][0]["type"], "input_text");
                assert!(
                    note["content"][0]["text"]
                        .as_str()
                        .unwrap()
                        .starts_with("[harness] Goal turn 2. ")
                );
            }
            DispatchExit => {
                if graph {
                    kinds.push("sigil_graph");
                    let event = &s.journal[kinds.len() - 1];
                    assert_eq!(event["exit"], "success");
                    assert!(event["revision"] == crate::program::FULL_REVISION);
                }
                kinds.push("result");
                let result = s.journal.last().unwrap();
                assert!(result["session"] == s.record && result["status"] == "done");
                assert_eq!(result["usage"]["model_calls"], c.replies);
                if let Some(report) = &log.report {
                    assert!(report["output"]["answer"] == result["summary"]);
                }
                assert_eq!(meta["status"], "idle");
                assert_eq!(meta["bash_calls"], 0);
                assert_eq!(meta["tool_calls"], u64::from(c.complete));
            }
            _ => {}
        }
        assert_eq!(
            s.journal
                .iter()
                .map(|v| v["type"].as_str().unwrap())
                .collect::<Vec<_>>(),
            kinds
        );
        if !matches!(e.point, Settled | Saved) {
            assert!(s.items == prior.items);
        }
        let charges = seen.len() as u64;
        assert_eq!(s.count("usage"), charges);
        assert_eq!(s.count("model_call"), asks);
        assert_eq!(s.count("goal_continuation"), reminders);
        assert!(meta["last_billing_id"].as_str() == seen.last().map(String::as_str));
        assert_eq!(meta["model_calls"], charges);
        assert_eq!(meta["turn"], charges);
        assert_eq!(goal["tokens_used"], 27 * charges);
        let delta = meta["generation"]
            .as_u64()
            .unwrap()
            .checked_sub(base)
            .unwrap();
        assert_eq!(delta, charges + reminders);
        let status = match goal["status"].as_str().unwrap() {
            "active" => 1,
            "budget_limited" => 2,
            "complete" => 3,
            "paused" => 4,
            _ => panic!("unexpected goal status"),
        };
        let expected = if seen.len() != c.replies {
            1
        } else if c.complete {
            3
        } else if c.limit > 1 {
            2
        } else if e.point == DispatchExit {
            4
        } else {
            1
        };
        assert_eq!(status, expected);
        let stamp_relation = if fresh {
            2
        } else {
            u64::from(!seen.is_empty())
        };
        row.extend([
            u64::from(same_session),
            u64::from(same_provider),
            delta,
            s.items.len() as u64,
            s.count("model_call"),
            meta["turn"].as_u64().unwrap(),
            meta["model_calls"].as_u64().unwrap(),
            s.count("usage"),
            goal["tokens_used"].as_u64().unwrap(),
            s.count("goal_continuation"),
            status,
            stamp_relation,
            attempts,
            accepted,
            s.journal
                .iter()
                .rev()
                .find(|event| event["type"] == "usage")
                .map_or(0, |u| u["request"].as_u64().unwrap()),
        ]);
        prior = s;
        rows.push(row);
    }
    assert!(pending_status.is_none());
    assert_eq!(attempts, c.replies as u64 + u64::from(c.retry));
    assert_eq!(seen.len(), c.replies);
    assert!(rows.iter().all(|r| r.len() == 23));
    if let Some(samples) = log.admission.take() {
        // Keep the original delivery rows from this very execution. Tick zero
        // precedes the first callback; equal clocks preserve the order of
        // the two preflights, submission, and consecutive native checks.
        let extra = admission_rows(samples, log.events, graph, n, c);
        let mut extra = extra.into_iter().peekable();
        let mut both = Vec::new();
        for tick in 0..=rows.len() {
            if tick != 0 {
                let row = std::mem::take(&mut rows[tick - 1]);
                assert_eq!(row[2], tick as u64);
                both.push(row);
            }
            while extra.peek().is_some_and(|r| r[23] == tick as u64) {
                both.push(extra.next().unwrap());
            }
        }
        assert!(extra.next().is_none());
        return produced.unwrap_or(both);
    }
    rows
}

// New observations are on the dispatch thread, never in the interpreter
// callback. Read the delivery clock without consuming a delivery sequence ID.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u64)]
enum Stage {
    Cost = 1,
    Submit,
    Request,
    Attempt,
    Settlement,
}

struct Sample {
    tick: u64,
    stage: Stage,
    outcome: u64,
    money: [bool; 2],
    active: bool,
    ledger: bool,
    bound: bool,
    state: State,
}

fn sample(
    s: &Session,
    stage: Stage,
    outcome: u64,
    money: [bool; 2],
    binding: impl FnOnce() -> bool,
) {
    LOG.with_borrow_mut(|slot| {
        // A resumed dispatch has a seed before Submit. Don't run the fresh-only
        // submission binding, or copy its large transcript on every summary.
        if let Some(run) = slot.as_mut().and_then(|t| t.slot.as_mut()) {
            let seed = &run.seed;
            assert!(
                s.record.id == seed.record
                    && s.record.cwd == seed.cwd
                    && s.dir.0.canonicalize().unwrap() == seed.dir
            );
            assert!(s.extra["session_id"] == seed.meta["session_id"]);
            match stage {
                Stage::Cost => assert_eq!((outcome, money), (1, [false, true])),
                Stage::Submit => assert!(s.items.len() == 3 && s.items.starts_with(&seed.items)),
                Stage::Request => assert!(binding()),
                Stage::Settlement => assert_eq!(outcome, 1),
                Stage::Attempt => unreachable!(),
            }
            run.samples
                .push((stage, CLOCK.load(Ordering::SeqCst), s.meter.calls()));
            return;
        }
        let Some(samples) = slot.as_mut().and_then(|t| t.admission.as_mut()) else {
            return;
        };
        let state = State::snapshot();
        assert!(s.dir.0.canonicalize().unwrap() == state.dir && s.record.id == state.record);
        assert!(s.record.cwd == state.cwd && s.extra["session_id"] == state.meta["session_id"]);
        assert!(s.items == state.items && json!(s.goal) == state.meta["thread_goal"]);
        let active = s.goal.as_ref().is_some_and(crate::goal::Goal::active);
        let live = s.meta(state.meta["status"].as_str().unwrap());
        let ledger = live["economics_checksum"].is_string()
            && [
                "generation",
                "transcript_sha",
                "last_billing_id",
                "model_calls",
                "turn",
                "input_tokens",
                "cached_tokens",
                "cache_write_tokens",
                "output_tokens",
                "cost_usd",
                "cost_known",
                "cost_limit_extra_usd",
                "usage_complete",
                "economics_scope",
                "economics",
                "economics_checksum",
            ]
            .iter()
            .all(|&k| live[k] == state.meta[k]);
        assert!(ledger);
        if stage == Stage::Cost {
            assert_eq!(state.meta["cost_known"], money[1]);
        }
        samples.push(Sample {
            tick: CLOCK.load(Ordering::SeqCst),
            stage,
            outcome,
            money,
            active,
            ledger,
            bound: binding(),
            state,
        });
    });
}

pub(in crate::agent) fn cost(
    s: &Session,
    control: &crate::control::Control,
    cap: Option<f64>,
    spent: Option<f64>,
    decision: &crate::agent::admission::Decision,
) {
    use crate::agent::admission::Decision;
    if LOG.with_borrow(|t| t.as_ref().is_some_and(|t| t.evidence)) {
        // Native may bypass Watch entirely. Check the actual limit even there.
        assert!(control.interactive && !control.allow_bash && control.acp.is_none());
        assert!(control.queue().is_none() && !control.cancelled.load(Ordering::Relaxed));
        assert_eq!(control.cost_limit, Some(0.04));
        assert_eq!(cap, control.cost_limit);
        assert_eq!(control.context_policy, crate::agent::context::Policy::Full);
        assert!(s.meter.pricing == json!({"input":0.0001,"output":0.0002,"read_published":false}));
    }
    let outcome = match decision {
        Decision::Allow => 1,
        Decision::Unknown => 2,
        Decision::Reached(_) => 3,
    };
    control.observe_goal(|p| {
        assert!(p.active == Some(true) && p.check == 1 && p.price.is_none());
        p.price = Some((outcome, cap, spent));
    });
    sample(
        s,
        Stage::Cost,
        outcome,
        [cap.is_some(), spent.is_some()],
        || false,
    );
}

pub(crate) fn submitted(s: &Session, prompt: &str) {
    sample(s, Stage::Submit, 0, [false; 2], || {
        assert!(s.items.len() == 1 && s.items[0]["content"][0]["text"] == prompt);
        false
    });
}

// Unlike the earlier adapter-entry Send, this runs after the real Sigil grant,
// phase and cancellation checks, at the same boundary as native Full.
pub(in crate::agent) fn before_request(
    s: &Session,
    http: &super::Transport<'_>,
    items: &[Value],
    instructions: &str,
    tools: &[Value],
) {
    sample(s, Stage::Request, 0, [false; 2], || {
        http.cache_key
            && s.extra["session_id"] == http.session_id.simple().to_string()
            && http.route.provider == s.record.route.provider
            && http.route.model == s.record.route.model
            && http.route.base == s.record.route.base
            && items == s.items.as_slice()
            && instructions == s.instructions
            && tools == crate::goal::tools()
    });
}

fn admission_rows(
    mut samples: Vec<Sample>,
    events: Vec<Event>,
    graph: bool,
    n: u64,
    c: Case,
) -> Vec<Vec<u64>> {
    use Stage::{Attempt, Cost, Request as SendRequest, Settlement, Submit};
    // Anchor each dispatch-side observation to the last original event. In
    // particular do not count the adapter-entry Send as an admitted request.
    let mut sites = Vec::new();
    for p in &samples {
        if p.tick == 0 {
            assert!(matches!(p.stage, Cost | Submit));
            continue;
        }
        let prior = &events[p.tick as usize - 1];
        match p.stage {
            Cost if prior.point == Consider => (),
            Cost if graph => {
                sites.push(prior.site);
                assert_eq!(prior.point, Running);
                assert!(
                    prior.site == site("Coder", "budget") || prior.site == site("Coder", "recheck")
                );
            }
            Cost => assert_eq!(prior.point, Begin),
            SendRequest => assert_eq!(prior.point, Send),
            Settlement => assert_eq!(prior.point, Settled),
            _ => panic!("misplaced admission sample"),
        }
    }
    if graph {
        assert_eq!(
            sites,
            [site("Coder", "budget"), site("Coder", "recheck")].repeat(c.replies)
        );
    }
    for e in events.into_iter().filter(|e| e.point == Peer) {
        samples.push(Sample {
            tick: e.seq,
            stage: Attempt,
            outcome: e.result,
            money: [false; 2],
            active: false,
            ledger: false,
            bound: e.wire_bound,
            state: e.state.unwrap(),
        });
    }
    // Stable order preserves consecutive costs at the same native Begin.
    samples.sort_by_key(|p| (p.tick, p.stage != Attempt));
    let mut expected = vec![Cost, Cost, Submit];
    for i in 0..c.replies {
        if i != 0 {
            expected.push(Cost);
        }
        expected.extend([Cost, Cost, SendRequest]);
        if i == 0 && c.retry {
            expected.push(Attempt);
        }
        expected.extend([Attempt, Settlement]);
    }
    assert_eq!(
        samples.iter().map(|p| p.stage).collect::<Vec<_>>(),
        expected
    );
    let first = &samples[0].state;
    let submitted = &samples[2].state.meta["thread_goal"];
    let mut stamps = Vec::new();
    let mut rows = Vec::new();
    for (index, p) in samples.iter().enumerate() {
        let s = &p.state;
        let m = &s.meta;
        let goal = &m["thread_goal"];
        let status = match goal["status"].as_str() {
            None if goal.is_null() => 0,
            Some("active") => 1,
            Some("budget_limited") => 2,
            Some("complete") => 3,
            Some("paused") => 4,
            _ => panic!("unexpected effective goal"),
        };
        let local = s.dir == first.dir
            && s.directory == first.directory
            && s.record == first.record
            && s.cwd == first.cwd;
        assert!(
            m["economics_scope"].is_array()
                && m["economics_scope"] == first.meta["economics_scope"]
        );
        let provider = s.provider == first.provider;
        let objective = goal["objective"] == submitted["objective"]
            && goal["token_budget"] == submitted["token_budget"];
        assert!(local && provider && objective == (index != 0));
        assert_eq!(p.bound, matches!(p.stage, SendRequest | Attempt));
        assert_eq!(p.active, p.stage != Attempt && status == 1);
        if p.stage == Cost {
            assert!(!p.money[0]);
            assert_eq!(p.outcome, 1);
        }
        if index != 0 && p.stage != Settlement {
            assert_eq!(status, 1);
        }
        let stamp = match m["last_billing_id"].as_str() {
            None if stamps.is_empty() => 0,
            Some(id) if stamps.last() == Some(&id) => 1,
            Some(id) if !id.is_empty() && !stamps.contains(&id) => {
                assert!(s.journal.last().unwrap()["billing_id"] == id);
                stamps.push(id);
                2
            }
            _ => panic!("lost or reused billing stamp"),
        };
        assert_eq!(stamp == 2, p.stage == Settlement);
        assert_eq!(s.count("usage"), stamps.len() as u64);
        let (attempt, turn) = if p.stage == Attempt {
            let request = s.transport.last().unwrap();
            (
                request["n"].as_u64().unwrap(),
                request["turn"].as_u64().unwrap(),
            )
        } else {
            (0, 0)
        };
        let delta = m["generation"]
            .as_u64()
            .unwrap()
            .checked_sub(first.meta["generation"].as_u64().unwrap())
            .unwrap();
        rows.push(vec![
            graph.into(),
            n,
            index as u64 + 1,
            p.stage as u64,
            p.outcome,
            p.money[0].into(),
            p.money[1].into(),
            status,
            p.active.into(),
            goal["token_budget"].as_u64().unwrap_or_default(),
            goal["tokens_used"].as_u64().unwrap_or_default(),
            delta,
            s.items.len() as u64,
            s.count("model_call"),
            s.count("usage"),
            local.into(),
            provider.into(),
            objective.into(),
            p.ledger.into(),
            stamp,
            attempt,
            turn,
            p.bound.into(),
            p.tick,
        ]);
    }
    rows
}

// Per-Control, armed strictly inside one real continue_goal call. Drop also
// collects the short circuit and the two ? exits; never sample a second time.
pub(in crate::agent) struct Watch<'a>(&'a crate::control::Control, u64);
pub(in crate::agent) fn watch(control: &crate::control::Control) -> Option<Watch<'_>> {
    LOG.with_borrow(|slot| {
        let trace = slot.as_ref()?;
        trace.decisions.as_ref()?;
        let enter = trace.events.last().unwrap();
        assert_eq!(enter.point, Consider);
        assert!(control.interactive && !control.allow_bash && control.acp.is_none());
        assert!(
            control
                .goal_probe
                .replace(Some(Default::default()))
                .is_none()
        );
        if let Some(paid) = &trace.paid {
            // The paid answer has reached Consider. Inject inputs, not probe results.
            assert!(control.queue().is_none() && !control.cancelled.load(Ordering::Relaxed));
            assert_eq!(control.cost_limit, Some(0.04));
            if paid.queued {
                control.unreserve(std::iter::once(String::from("/exit").into()));
            }
            if paid.cancel {
                control.cancelled.store(true, Ordering::Relaxed);
            }
            let flag = control.cancelled.load(Ordering::Relaxed);
            assert!(paid.flag.replace(Some(flag)).is_none());
        }
        Some(Watch(control, enter.seq))
    })
}
impl Drop for Watch<'_> {
    fn drop(&mut self) {
        let probe = self.0.goal_probe.take().unwrap();
        LOG.with_borrow_mut(|slot| {
            slot.as_mut()
                .unwrap()
                .decisions
                .as_mut()
                .unwrap()
                .push((self.1, probe))
        });
    }
}

fn decision_status(s: &State) -> u64 {
    match s.meta["thread_goal"]["status"].as_str().unwrap() {
        "active" => 1,
        "budget_limited" => 2,
        "complete" => 3,
        "paused" => 4,
        "usage_limited" => 5,
        _ => panic!("unexpected decision status"),
    }
}

// The success projector forbids failed visits. Keep it strict and validate
// the separate post-answer spending failure, including the exact failing site.
fn reached(log: &Trace, graph: bool) {
    let points: Vec<_> = log
        .events
        .iter()
        .filter(|e| e.state.is_some())
        .map(|e| e.point)
        .collect();
    let mut expected = Vec::new();
    if graph {
        expected.push(Open);
    }
    expected.extend([Begin, Prepared, Send, Peer, Received, Settled, Checked]);
    if graph {
        expected.push(Deliver);
    }
    expected.push(Consider);
    if graph {
        expected.push(GraphExit);
    }
    expected.push(DispatchExit);
    assert_eq!(points, expected);
    let fail: Vec<_> = log.events.iter().filter(|e| e.point == Failed).collect();
    assert_eq!(fail.len(), usize::from(graph));
    if graph {
        let r = log.report.as_ref().unwrap();
        assert!(r["exit"] == "LoopbackFailure" && r["calls"] == 1 && r.get("output").is_none());
        let visits = r["visits"].as_array().unwrap();
        assert_eq!(visits.len(), 20);
        assert!(visits[19]["site"] == "queue" && visits[19]["outcome"] == "failed");
        assert_eq!(
            (fail[0].id, fail[0].frame, fail[0].site),
            (20, 0, site("Coder", "queue"))
        );
        assert_eq!(log.events[fail[0].seq as usize - 2].point, Consider);
        assert_eq!(log.events[fail[0].seq as usize].point, GraphExit);
    }
    let s = log.events.last().unwrap().state.as_ref().unwrap();
    let mut kinds = vec!["session", "user", "model_call", "assistant", "usage"];
    if graph {
        kinds.push("sigil_graph");
        assert!(
            s.journal[5]["exit"] == "LoopbackFailure"
                && s.journal[5]["revision"] == crate::program::FULL_REVISION
        );
    }
    kinds.push("result");
    assert!(
        s.journal
            .iter()
            .map(|e| e["type"].as_str().unwrap())
            .eq(kinds)
    );
    assert!(
        s.journal[1]["recall_text"] == command(scenario(7))
            && s.journal[1]["text"] == s.items[0]["content"][0]["text"]
    );
    assert!(wire_items(s)[1] == message(1) && s.items.len() == 2);
    assert!(
        s.transport.len() == 2
            && s.transport[0]["kind"] == "request"
            && s.transport[1]["kind"] == "response"
            && s.transport[1]["ok"] == true
            && s.transport[1]["n"] == 1
    );
    let usage = &s.journal[4];
    assert!(usage["request"] == 1 && usage["turn"] == 1 && usage["provider_cost_usd"] == 0.03);
    for (key, n) in [
        ("input_tokens", 100),
        ("cached_tokens", 80),
        ("cache_write_tokens", 5),
        ("output_tokens", 7),
    ] {
        assert_eq!(usage[key], n);
        assert_eq!(s.meta[key], n);
    }
    assert!(
        s.meta["status"] == "stopped_max_cost"
            && decision_status(s) == 5
            && s.meta["thread_goal"]["tokens_used"] == 27
    );
}

fn decision_rows(log: &mut Trace, graph: bool, n: u64, c: Case) -> Vec<Vec<u64>> {
    log.events.sort_unstable_by_key(|e| e.seq);
    let mut probes = log.decisions.take().unwrap().into_iter();
    let events = &log.events;
    for (i, e) in events.iter().enumerate() {
        assert_eq!(e.seq, i as u64 + 1);
    }
    let last = events.last().unwrap();
    assert_eq!((last.point, last.result), (DispatchExit, 1));
    let end = last.state.as_ref().unwrap();
    let result = end.journal.last().unwrap();
    assert!(result["type"] == "result" && result["session"] == end.record);
    let status = match result["status"].as_str().unwrap() {
        "done" => 1,
        "stopped_max_cost" => 2,
        _ => panic!("unexpected console exit"),
    };
    assert_eq!(status, if n == 7 { 2 } else { 1 });
    assert!(end.meta["bash_calls"] == 0 && end.meta["tool_calls"] == u64::from(c.complete));
    for key in [
        "model_calls",
        "turn",
        "cost_known",
        "cost_usd",
        "cost_limit_extra_usd",
        "economics_scope",
        "economics_checksum",
    ] {
        assert!(!end.meta[key].is_null() && result["usage"][key] == end.meta[key]);
    }
    let admission = log.admission.as_ref().unwrap();
    assert_eq!(
        admission
            .iter()
            .filter(|p| p.stage == Stage::Request && p.bound)
            .count(),
        c.replies
    );
    for p in admission {
        assert!(
            p.state.record == end.record
                && p.state.directory == end.directory
                && p.state.provider == end.provider
                && p.state.cwd == end.cwd
        );
        assert!(p.state.meta["economics_scope"] == end.meta["economics_scope"]);
    }
    if c.usd.is_some() {
        use Stage::{Cost, Request as Issue, Settlement, Submit};
        let mut stages = vec![Cost, Cost, Submit, Cost, Cost, Issue, Settlement, Cost];
        if n == 6 {
            stages.extend([Cost, Cost, Issue, Settlement]);
        }
        assert!(admission.iter().map(|p| p.stage).eq(stages));
        for p in admission.iter().filter(|p| p.stage == Cost) {
            assert_eq!(p.money, [true, true]);
            let stop = n == 7 && p.state.count("usage") == 1;
            assert_eq!(p.outcome, if stop { 3 } else { 1 });
        }
        let total = if n == 7 { 0.03 } else { 0.04 };
        assert!(end.meta["cost_known"] == true && end.meta["cost_usd"] == total);
        assert!(end.meta["thread_goal"]["objective"] == "verify the ledger");
        assert_eq!(end.meta["thread_goal"]["token_budget"], c.cap);
        assert_eq!(end.meta["model_calls"], c.replies);
    }
    if n == 7 {
        reached(log, graph);
    }
    let mut rows = vec![];
    for e in events.iter().filter(|e| e.point == Checked) {
        let s = e.state.as_ref().unwrap();
        let charges = s.count("usage");
        let posts = events[..e.seq as usize]
            .iter()
            .filter(|e| e.point == Peer)
            .count() as u64;
        let usage = s.journal.last().unwrap();
        assert!(
            usage["type"] == "usage"
                && usage["request"] == posts
                && usage["billing_id"].is_string()
                && usage["billing_id"] == s.meta["last_billing_id"]
        );
        let tail = &events[e.seq as usize..];
        let next = tail
            .iter()
            .find(|v| matches!(v.point, Begin | DispatchExit))
            .unwrap();
        let after = next.state.as_ref().unwrap();
        let window = &events[e.seq as usize..next.seq as usize - 1];
        let has = |point| window.iter().filter(|v| v.point == point).count();
        let enter = window.iter().find(|v| v.point == Consider);
        assert_eq!(has(Consider), usize::from(enter.is_some()));
        let p = if let Some(enter) = enter {
            let (tick, p) = probes.next().unwrap();
            assert_eq!(tick, enter.seq);
            assert_eq!(p.queue, Some([2, 0, 0, 0, 1]));
            assert_eq!(p.active, Some(decision_status(s) == 1));
            assert_eq!(p.check, u64::from(p.active == Some(true)));
            assert_eq!(p.price.is_some(), p.check == 1);
            assert_eq!(
                admission
                    .iter()
                    .filter(|a| a.stage == Stage::Cost && a.tick == tick)
                    .count(),
                usize::from(p.check == 1)
            );
            p
        } else {
            Default::default()
        };
        let (price, cap, spent) = p.price.unwrap_or((0, None, None));
        if price != 0 {
            assert_eq!(cap, c.usd.map(|v| v.parse::<f64>().unwrap()));
            assert_eq!(s.meta["cost_known"], spent.is_some());
            if let Some(value) = spent {
                assert_eq!(
                    value,
                    s.meta["cost_usd"].as_f64().unwrap()
                        + s.meta["cost_limit_extra_usd"].as_f64().unwrap()
                );
            }
        }
        if c.usd.is_some() && charges == 1 {
            assert_eq!(spent, Some(0.03));
            assert!(usage["provider_cost_usd"] == 0.03);
            assert_eq!(price, if n == 7 { 3 } else { 1 });
        }
        let saved = p.saved == Some(true);
        assert_eq!(p.saved.is_some(), price == 1);
        if c.usd.is_some() && charges == 2 {
            assert!(usage["provider_cost_usd"] == 0.01);
        }
        assert_eq!(has(Saved), usize::from(saved));
        assert_eq!(saved, next.point == Begin);
        assert_eq!(has(Declined), usize::from(p.active == Some(false)));
        let edge = if next.point == Begin {
            1
        } else if has(NativeStop) == 1 {
            2
        } else if has(Skipped) == 1 {
            3
        } else if status == 2 {
            5
        } else {
            assert!(has(GraphExit) == 1 && has(Deliver) == 0 && enter.is_none());
            4
        };
        assert_eq!(edge == 5, price == 3);
        assert_eq!(edge == 4, graph && c.limit == 1);
        assert!(after.items.starts_with(&s.items) && after.journal.starts_with(&s.journal));
        assert!(
            after.record == s.record
                && after.provider == s.provider
                && s.directory == after.directory
        );
        for key in [
            "last_billing_id",
            "turn",
            "cost_usd",
            "cost_limit_extra_usd",
            "economics_checksum",
        ] {
            assert!(s.meta[key] == after.meta[key]);
        }
        let reminders = s.count("goal_continuation");
        let total = after.count("goal_continuation");
        let advance = after.meta["generation"]
            .as_u64()
            .unwrap()
            .checked_sub(s.meta["generation"].as_u64().unwrap())
            .unwrap();
        assert_eq!(
            (total - reminders, advance),
            (u64::from(saved), u64::from(saved))
        );
        let cents = |x: Option<f64>| {
            x.map_or(0, |v| {
                let n = (v * 100.).round() as u64;
                assert_eq!(v, n as f64 / 100.);
                n
            })
        };
        let mut row = vec![
            graph.into(),
            n,
            charges,
            posts,
            decision_status(s),
            s.meta["thread_goal"]["tokens_used"].as_u64().unwrap(),
            enter.is_some().into(),
        ];
        row.extend(p.queue.unwrap_or_default());
        row.extend([
            p.active.map_or(0, |b| 1 + u64::from(b)),
            p.check,
            price,
            cap.is_some().into(),
            cents(cap),
            spent.is_some().into(),
            cents(spent),
            p.saved.map_or(0, |b| if b { 1 } else { 2 }),
            reminders,
            total,
            advance,
            edge,
            decision_status(end),
            status,
        ]);
        assert_eq!(row.len(), 26);
        rows.push(row);
    }
    assert_eq!(rows.len(), c.replies);
    assert!(probes.next().is_none());
    rows
}

// Read on the dispatch thread, inside the live host action, never in the VM
// callback. State::snapshot deliberately rejects these transient disk states.
struct StampCut {
    received_seq: u64,
    visit: usize,
    meta: Value,
    pending: Option<Value>,
    journal: Vec<Value>,
}

pub(in crate::agent) fn billing_cut(point: u8) {
    use crate::agent::tool_cut::Cut;
    LOG.with_borrow_mut(|slot| {
        let Some(log) = slot else { return };
        let Some(cuts) = &mut log.cuts else { return };
        let name = match point {
            p if p == Cut::Reserved as u8 => "reserve",
            p if p == Cut::Recorded as u8 => "tools",
            p if p == Cut::Debited as u8 => "finish",
            _ => return,
        };
        let running = log.events.last().unwrap();
        assert_eq!(
            (running.point, running.site, running.frame),
            (Running, site("Coder", name), 0)
        );
        assert_eq!(CLOCK.load(Ordering::SeqCst), running.seq);
        let received = log
            .events
            .iter()
            .rev()
            .find(|e| e.point == Received)
            .unwrap();
        let state = received.state.as_ref().unwrap();
        let stat = fs::metadata(&state.dir).unwrap();
        assert!(state.directory == (stat.dev(), stat.ino()));
        let read = |file: &str| {
            serde_json::from_slice::<Value>(&fs::read(state.dir.join(file)).unwrap()).unwrap()
        };
        let meta = read(".state/meta.json");
        assert!(
            read("session.json")["id"] == state.record
                && meta["session_id"] == state.meta["session_id"]
        );
        assert!(meta["generation"] == state.meta["generation"]);
        let pending = state
            .dir
            .join(".state/pending.json")
            .try_exists()
            .unwrap()
            .then(|| read(".state/pending.json"));
        let journal = fs::read_to_string(state.dir.join("log/journal.jsonl"))
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        // join_visits has not yet decorated Received: retain its clock, not its id.
        cuts.push(StampCut {
            received_seq: received.seq,
            visit: running.id,
            meta,
            pending,
            journal,
        });
    });
}

// One row per physical POST, including the unbilled attempt. No raw identities
// leave this child. The two aliases originate before journal publication.
fn producer_rows(log: &Trace, cuts: &[StampCut]) -> Vec<Vec<u64>> {
    let [first, reserve, recorded, second] = cuts else {
        panic!("unexpected stamp cuts")
    };
    let samples = log.admission.as_ref().unwrap();
    let submit = samples.iter().find(|p| p.stage == Stage::Submit).unwrap();
    assert!(submit.tick == 0 && submit.ledger && submit.active);
    let user = &submit.state.journal[1];
    assert!(user["type"] == "user" && user["steered"] == false && user["queued"] == false);
    assert!(user["text"] == submit.state.items[0]["content"][0]["text"]);
    let messages: Vec<Value> =
        serde_json::from_slice(&fs::read(submit.state.dir.join("messages.json")).unwrap()).unwrap();
    assert!(
        messages.len() == 1 && messages[0]["items"] == 0 && messages[0]["text"] == user["text"]
    );
    assert!(messages[0]["recall_text"] == user["recall_text"]);
    let saved = log.events.iter().find(|e| e.point == Saved).unwrap();
    let end = log.events.last().unwrap().state.as_ref().unwrap();
    assert!(end.count("user") == 1 && end.journal.starts_with(&submit.state.journal));
    let frozen = reserve.pending.as_ref().unwrap();
    let filled = recorded.pending.as_ref().unwrap();
    assert!(first.pending.is_none() && second.pending.as_ref() == Some(filled));
    assert!(
        reserve.meta["billing_receipt"].is_null() && recorded.meta["billing_receipt"].is_null()
    );
    assert!(
        filled["generation"] == frozen["generation"]
            && frozen["generation"] == reserve.meta["generation"]
            && frozen["tool_calls"] == 0
            && filled["tool_calls"] == 1
    );
    assert!(
        frozen["stamp"] == filled["stamp"]
            && frozen["billing"] == filled["billing"]
            && frozen["usage"] == filled["usage"]
    );
    assert!(frozen["tail"][0] == completion() && frozen["tail"][1]["call_id"] == "finish");
    assert!(
        frozen["tail"][1]["output"]
            == "[harness] Interrupted before a result was recorded. Check side effects before retrying."
    );
    assert!(filled["tail"].as_array().unwrap().as_slice() == &end.items[3..]);
    let a = &first.meta["billing_receipt"]["billing_id"];
    let b = &frozen["stamp"]["id"];
    assert!(
        a != b && reserve.meta["last_billing_id"] == *a && recorded.meta["last_billing_id"] == *a
    );
    for id in [a, b] {
        assert!(
            !uuid::Uuid::parse_str(id.as_str().unwrap())
                .unwrap()
                .is_nil()
        );
    }
    let alias = |id: &Value| {
        if id == a {
            1u64
        } else if id == b {
            2
        } else {
            panic!("unbound stamp")
        }
    };
    assert!(
        second.meta["billing_receipt"]["ts"] == frozen["stamp"]["ts"]
            && frozen["stamp"]["ts"].is_number()
    );
    assert!(end.meta["last_billing_id"] == *b);
    let mut rows = Vec::new();
    for peer in log.events.iter().filter(|e| e.point == Peer) {
        let state = peer.state.as_ref().unwrap();
        let request = state.transport.last().unwrap();
        let n = request["n"].as_u64().unwrap();
        let turn = request["turn"].as_u64().unwrap();
        let send = log
            .events
            .iter()
            .find(|e| e.point == Send && e.id == peer.id)
            .unwrap();
        let issue = samples
            .iter()
            .find(|s| s.stage == Stage::Request && s.tick == send.seq)
            .unwrap();
        assert!(issue.bound && peer.wire_bound && send.seq < peer.seq);
        let begin = log
            .events
            .iter()
            .rev()
            .find(|e| e.point == Begin && e.seq < send.seq)
            .unwrap();
        let mut sources = [
            (0, &submit.state),
            (saved.id, saved.state.as_ref().unwrap()),
        ]
        .into_iter()
        .filter(|(_, s)| {
            s.items == state.items
                && s.meta["generation"] == state.meta["generation"]
                && state.journal.starts_with(&s.journal)
        });
        let (source, base) = sources.next().unwrap();
        assert!(sources.next().is_none() && (source == 0) == (turn == 1));
        assert!(
            begin.state.as_ref().unwrap().items == base.items && issue.state.items == base.items
        );
        assert!(state.journal == issue.state.journal);
        let call = state.journal.last().unwrap();
        assert!(call["type"] == "model_call" && call["turn"] == turn);
        let response = &end.transport[state.transport.len()];
        assert!(response["n"] == n && response["kind"] == "response");
        let mut row = vec![
            n,
            turn,
            peer.result,
            state.count("user"),
            source as u64,
            begin.id as u64,
            state.items.len() as u64,
            peer.id as u64,
            send.seq,
            peer.seq,
        ];
        if peer.result == 503 {
            assert!(response["ok"] == false && response["status"] == 503);
            assert!(
                end.journal
                    .iter()
                    .all(|e| e["type"] != "usage" || e["request"] != n)
            );
            row.extend([0; 11]);
        } else {
            let reply = peer.reply.as_ref().unwrap();
            assert!(
                response["usage"] == reply["usage"]
                    && response["response"]
                        == crate::session::hex(&Sha256::digest(serde_json::to_vec(reply).unwrap()))
            );
            let received = log
                .events
                .iter()
                .find(|e| e.point == Received && e.id == peer.id)
                .unwrap();
            assert!(
                received.reply.as_ref() == Some(reply)
                    && received.seq > peer.seq
                    && received.state.as_ref().unwrap().transport.last() == Some(response)
            );
            let tool = reply["output"][0] == completion();
            let debit = if tool { second } else { first };
            let settled = log
                .events
                .iter()
                .find(|e| e.point == Settled && e.id == debit.visit)
                .unwrap();
            assert!(debit.received_seq == received.seq && received.seq < settled.seq);
            let after = settled.state.as_ref().unwrap();
            let [usage] = after
                .journal
                .strip_prefix(debit.journal.as_slice())
                .unwrap()
            else {
                panic!("not one new posting")
            };
            let receipt = &debit.meta["billing_receipt"];
            assert!(
                receipt["request"] == n && receipt["turn"] == turn && receipt["type"] == "usage"
            );
            assert!(
                receipt["billing_id"] == debit.meta["last_billing_id"]
                    && receipt["billing_id"] == after.meta["last_billing_id"]
            );
            assert!(
                receipt
                    .as_object()
                    .unwrap()
                    .iter()
                    .all(|(k, v)| usage.get(k.as_str()) == Some(v))
            );
            assert!(after.meta["thread_goal"] == debit.meta["thread_goal"]);
            let (reserve_id, record_id, pending) = if tool {
                assert!(
                    reserve.received_seq == debit.received_seq
                        && recorded.received_seq == debit.received_seq
                );
                assert!(
                    reserve.journal == state.journal
                        && recorded.journal.starts_with(&reserve.journal)
                );
                assert!(debit.journal.starts_with(&recorded.journal));
                assert!(recorded.journal.last().unwrap()["type"] == "tool_start");
                assert!(debit.journal.last().unwrap()["result"] == filled["tail"][1]["output"]);
                assert!(frozen["usage"] == reply["usage"] && receipt["billing_id"] == *b);
                (
                    reserve.visit as u64,
                    recorded.visit as u64,
                    alias(&filled["stamp"]["id"]),
                )
            } else {
                assert!(reply["output"][0] == message(1) && receipt["billing_id"] == *a);
                (0, 0, 0)
            };
            row.extend([
                received.seq,
                reserve_id,
                record_id,
                debit.visit as u64,
                settled.seq,
                pending,
                alias(&receipt["billing_id"]),
                receipt["request"].as_u64().unwrap(),
                alias(&usage["billing_id"]),
                usage["request"].as_u64().unwrap(),
                debit.meta["thread_goal"]["tokens_used"].as_u64().unwrap(),
            ]);
        }
        rows.push(row);
    }
    rows
}

// One authorized reminder, then a post-answer cost veto with a spare turn.
#[test]
fn foreground_veto() {
    replay(Capture::Veto);
}

// A failure-only projector: join_visits and project still require success.
fn veto_rows(mut trace: Trace) -> Vec<Vec<u64>> {
    trace.events.sort_unstable_by_key(|e| e.seq);
    let events = &trace.events;
    assert!(
        events
            .iter()
            .enumerate()
            .all(|(i, e)| e.seq == i as u64 + 1)
    );
    let report = trace.report.as_ref().unwrap();
    let visits = report["visits"].as_array().unwrap();
    assert!(report["exit"] == "LoopbackFailure" && report.get("output").is_none());
    assert!(visits.len() == 39 && report["calls"] == 2 && report["summary"]["sent"] == 0);
    let count = |point| events.iter().filter(|e| e.point == point).count();
    for point in [
        Begin, Send, Peer, Received, Settled, Checked, Deliver, Consider,
    ] {
        assert_eq!(count(point), 2);
    }
    for point in [Saved, Delivered, Failed] {
        assert_eq!(count(point), 1);
    }
    assert_eq!(count(Declined) + count(Skipped), 0);
    let end = events.last().unwrap().state.as_ref().unwrap();
    assert!(end.meta["status"] == "stopped_max_cost" && decision_status(end) == 5);
    assert!(end.meta["bash_calls"] == 0 && end.meta["tool_calls"] == 0);
    assert!(end.journal.iter().map(|e| e["type"].as_str().unwrap()).eq([
        "session",
        "user",
        "model_call",
        "assistant",
        "usage",
        "goal_continuation",
        "model_call",
        "assistant",
        "usage",
        "sigil_graph",
        "result"
    ]));
    assert!(
        end.journal[9]["exit"] == report["exit"]
            && end.journal[9]["revision"] == crate::program::FULL_REVISION
    );
    assert!(
        end.journal[10]["status"] == end.meta["status"] && end.journal[10]["session"] == end.record
    );
    assert!(
        end.transport.len() == 4 && end.journal[4]["billing_id"] != end.journal[8]["billing_id"]
    );
    let admissions = trace.admission.as_ref().unwrap();
    let decisions = trace.decisions.as_ref().unwrap();
    assert_eq!(decisions.len(), 2);
    let mut rows = Vec::new();
    for (i, &(tick, p)) in decisions.iter().enumerate() {
        // Checked is INSIDE the callback. Require the subsequent VM return
        // and actual entry into DeliverNext, not just the local view check.
        let [
            finish,
            settled,
            done,
            view,
            checked,
            ready,
            queue,
            deliver,
            consider,
            tail @ ..,
        ] = &events[tick as usize - 9..]
        else {
            panic!("missing finalization")
        };
        assert_eq!(
            (
                settled.point,
                settled.result,
                checked.point,
                deliver.point,
                consider.point,
                consider.seq
            ),
            (Settled, 1, Checked, Deliver, Consider, tick)
        );
        let (closed, after, next) = if i == 0 {
            let [save, delivered, returned, turn, begin, ..] = tail else {
                panic!("lost continuation")
            };
            assert_eq!(
                (
                    save.point,
                    delivered.point,
                    turn.point,
                    turn.site,
                    begin.point
                ),
                (Saved, Delivered, Running, site("Coder", "turn"), Begin)
            );
            assert!(turn.id == queue.id + 1 && turn.frame == 0);
            (returned, begin.state.as_ref().unwrap(), turn.id)
        } else {
            let [failed, graph, exit] = tail else {
                panic!("action after late veto")
            };
            assert_eq!(
                (graph.point, graph.result, exit.point, exit.result),
                (GraphExit, 0, DispatchExit, 1)
            );
            (failed, end, 0)
        };
        for (start, stop, name, outcome) in [
            (finish, done, "finish", "final"),
            (view, ready, "final", "ready"),
            (
                queue,
                closed,
                "queue",
                if i == 0 { "delivered" } else { "failed" },
            ),
        ] {
            let visit = &visits[start.id - 1];
            assert_eq!(
                (start.point, start.frame, start.site),
                (Running, 0, site("Coder", name))
            );
            assert_eq!((stop.id, stop.frame, stop.site), (start.id, 0, start.site));
            assert_eq!(
                stop.point,
                if outcome == "failed" {
                    Failed
                } else {
                    Returned
                }
            );
            assert!(
                visit["id"] == start.id
                    && visit["agent"] == "Coder"
                    && visit["site"] == name
                    && visit["frame"] == 0
                    && visit["outcome"] == outcome
            );
        }
        assert_eq!(queue.id, 20 + 19 * i);
        assert!(view.id == finish.id + 1 && queue.id == view.id + 1);
        let mut matching = admissions
            .iter()
            .filter(|a| a.stage == Stage::Cost && a.tick == tick);
        let price = matching.next().unwrap();
        assert!(
            matching.next().is_none()
                && price.active
                && price.ledger
                && price.money == [true, true]
        );
        assert!(p.queue == Some([2, 0, 0, 0, 1]) && p.active == Some(true) && p.check == 1);
        let Some((decision, Some(cap), Some(spent))) = p.price else {
            panic!("missing price evidence")
        };
        assert_eq!(decision, price.outcome);
        assert_eq!(
            (cap, spent, decision, p.saved),
            if i == 0 {
                (0.04, 0.03, 1, Some(true))
            } else {
                (0.04, 0.04, 3, None)
            }
        );
        let s = &price.state;
        let m = &s.meta;
        assert!(m["model_calls"] == i + 1 && s.count("goal_continuation") == i as u64);
        let generation = m["generation"].as_u64().unwrap();
        assert!(after.meta["generation"] == generation + u64::from(p.saved == Some(true)));
        let usage = s.journal.last().unwrap();
        assert!(usage["type"] == "usage" && usage["request"] == i + 1 && usage["turn"] == i + 1);
        assert!(usage["billing_id"].is_string() && usage["billing_id"] == m["last_billing_id"]);
        assert!(usage["provider_cost_usd"] == if i == 0 { 0.03 } else { 0.01 });
        assert!(
            m["cost_known"] == true
                && m["cost_usd"] == spent
                && m["cost_limit_extra_usd"].as_f64() == Some(0.0)
        );
        let goal = &m["thread_goal"];
        assert!(
            goal["token_budget"] == 100
                && goal["tokens_used"] == 27 * (i + 1)
                && goal["status"] == "active"
        );
        assert!(
            s.directory == end.directory && s.record == end.record && s.provider == end.provider
        );
        let response = &end.transport[2 * i + 1];
        assert!(response["kind"] == "response" && end.transport[2 * i]["n"] == response["n"]);
        assert!(
            response["ok"] == true
                && response["n"] == usage["request"]
                && response["usage"]["cost_usd"] == usage["provider_cost_usd"]
        );
        for event in [settled, checked, deliver, consider] {
            let d = event.state.as_ref().unwrap();
            assert!(d.directory == s.directory && d.record == s.record && d.provider == s.provider);
            assert!(d.items == s.items && d.journal == s.journal && d.meta == *m);
            assert!(d.transport == end.transport[..2 * (i + 1)]);
        }
        assert!(after.items.starts_with(&s.items) && after.journal.starts_with(&s.journal));
        assert!(
            after.count("goal_continuation") == 1
                && after.items.len() == s.items.len() + usize::from(i == 0)
        );
        for k in [
            "last_billing_id",
            "model_calls",
            "cost_usd",
            "economics_checksum",
        ] {
            assert!(after.meta[k] == m[k]);
        }
        rows.push(vec![
            usage["turn"].as_u64().unwrap(),
            finish.id as u64,
            view.id as u64,
            queue.id as u64,
            checked.seq,
            ready.seq,
            deliver.seq,
            consider.seq,
            closed.seq,
            usage["request"].as_u64().unwrap(),
            goal["tokens_used"].as_u64().unwrap(),
            (cap * 100.).round() as u64,
            (spent * 100.).round() as u64,
            decision,
            u64::from(p.saved == Some(true)),
            s.count("goal_continuation"),
            after.count("goal_continuation"),
            next as u64,
            u64::from(closed.point == Failed),
            decision_status(after),
        ]);
    }
    rows
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Capture {
    Evidence,
    Paid,
    Veto,
    Producer,
    Delivery,
    Admission,
    Decision,
}

impl Capture {
    fn case(self, n: u64) -> Case {
        if matches!(self, Self::Paid | Self::Evidence) {
            // One visible answer with spare turns under the same four-cent limit.
            Case {
                replies: 1,
                complete: false,
                ..scenario(6)
            }
        } else {
            scenario(n)
        }
    }
}

const CHILD: &str = "CODER_TEST_TRACE_DELIVERY";
const ARGS: [&str; 3] = [
    "--exact",
    "agent::loopback::foreground::foreground_delivery",
    "--nocapture",
];

fn isolated(graph: bool, n: u64, capture: Capture) -> Vec<Vec<u64>> {
    let veto = capture == Capture::Veto;
    let paid = capture == Capture::Paid;
    let evidence = capture == Capture::Evidence;
    let decision = capture == Capture::Decision || veto || paid || evidence;
    let producer = capture == Capture::Producer;
    let mut c = capture.case(n);
    if veto {
        assert!(graph && n == 6);
        c.complete = false;
    }
    if producer {
        assert!(graph && n == 4);
        c.retry = true;
    }
    let server = Server::http("127.0.0.1:0").unwrap();
    let mut cfg = json!({"provider":"openai-responses","api_base":format!("http://{}",server.server_addr()),
        "model":"local","stream":false,"auth":"none","session_titles":"off","project_instructions":false,
        "context_window":32768,"request_max_retries":1,"stream_max_retries":0,"unbounded_connection_retries":false});
    if evidence {
        cfg["request_max_retries"] = json!(0);
        cfg["pricing_per_token"] = json!({"input":0.0001,"output":0.0002,"read_published":false});
    }
    let home = PathBuf::from(env::var_os("CODER_HOME").unwrap())
        .canonicalize()
        .unwrap();
    assert!(env::current_dir().unwrap().canonicalize().unwrap() == home);
    assert!(fs::read_dir(&home).unwrap().next().is_none());
    fs::File::create_new("config.json")
        .unwrap()
        .write_all(cfg.to_string().as_bytes())
        .unwrap();
    if graph {
        fs::File::create_new("coder.sgl")
            .unwrap()
            .write_all(include_bytes!("../../../benchmarks/sigil/coder.sgl"))
            .unwrap();
    }
    let run = thread::Builder::new()
        .stack_size(8 * 1024 * 1024)
        .spawn(move || {
            let limit = c.limit.to_string();
            let mut args = vec![
                "coder",
                "--plain",
                "--context-policy",
                "full",
                "--max-turns",
                &limit,
                "--timeout-s",
                "10",
            ];
            if producer || veto || paid || evidence {
                args.push("--no-bash");
            }
            if let Some(usd) = c.usd {
                args.extend(["--max-cost-usd", usd]);
            }
            if graph {
                args.extend(["--session-program", "coder.sgl"]);
            }
            let cli = crate::Cli::try_parse_from(args).unwrap();
            LOG.set(Some(Trace {
                evidence,
                paid: paid.then(|| Paid {
                    queued: n != 0,
                    cancel: n != 1,
                    flag: Default::default(),
                }),
                slot: None,
                cuts: producer.then(Vec::new),
                events: Vec::with_capacity(160),
                report: None,
                admission: (capture != Capture::Delivery).then(Vec::new),
                decisions: decision.then(Vec::new),
            }));
            let code = crate::dispatch(cli).unwrap();
            let mut e = Event::new(DispatchExit, u64::from(code == ExitCode::SUCCESS));
            e.state = Some(State::read());
            let mut log = LOG.take().unwrap();
            log.events.push(e);
            log
        })
        .unwrap();
    let start = Instant::now();
    let mut wire = Wire {
        evidence: evidence.then_some(n),
        decision: decision || producer,
        events: Vec::new(),
        first: None,
        replies: 0,
    };
    while !run.is_finished() {
        assert!(
            start.elapsed() < Duration::from_secs(16),
            "controller watchdog"
        );
        if let Some(req) = server.recv_timeout(Duration::from_millis(10)).unwrap() {
            wire.attempt(req, c);
        }
    }
    let mut log = run.join().unwrap();
    assert!(
        server.try_recv().unwrap().is_none(),
        "POST after controller returned"
    );
    assert_eq!(wire.replies, c.replies);
    log.events.extend(wire.events);
    if evidence {
        return vec![evidence_row(log, graph, n, wire.first.unwrap())];
    }
    if paid {
        return vec![paid_row(log, graph)];
    }
    if veto {
        return veto_rows(log);
    }
    if decision {
        let rows = decision_rows(&mut log, graph, n, c);
        if n != 7 {
            if c.usd.is_some() {
                log.admission = None;
            }
            let _ = project(log, graph, n, c);
        }
        return rows;
    }
    project(log, graph, n, c)
}

#[test]
fn foreground_delivery() {
    replay(Capture::Delivery);
}

#[test]
fn foreground_admission() {
    replay(Capture::Admission);
}

#[test]
fn foreground_decision() {
    replay(Capture::Decision);
}

#[test]
fn foreground_producer() {
    replay(Capture::Producer);
}

fn replay(capture: Capture) {
    let veto = capture == Capture::Veto;
    let producer = capture == Capture::Producer;
    let admission = capture == Capture::Admission;
    let decision = capture == Capture::Decision;
    let paid = capture == Capture::Paid;
    let evidence = capture == Capture::Evidence;
    let count = if evidence {
        2
    } else if paid {
        3
    } else if decision || veto {
        8
    } else {
        6
    };
    let mut args = ARGS;
    let cases = if veto {
        count + 6..count + 7
    } else if producer {
        count + 4..count + 5
    } else {
        0..2 * count
    };
    if evidence {
        args[1] = "agent::loopback::foreground::foreground_evidence";
    } else if paid {
        args[1] = "agent::loopback::foreground::foreground_paid";
    } else if veto {
        args[1] = "agent::loopback::foreground::foreground_veto";
    } else if producer {
        args[1] = "agent::loopback::foreground::foreground_producer";
    } else if decision {
        args[1] = "agent::loopback::foreground::foreground_decision";
    } else if admission {
        args[1] = "agent::loopback::foreground::foreground_admission";
    }
    if let Ok(index) = env::var(CHILD) {
        assert!(
            env::args_os()
                .skip(1)
                .eq(args.map(std::ffi::OsString::from))
        );
        let i = index.parse::<u64>().unwrap();
        assert!(cases.contains(&i));
        let rows = isolated(i >= count, i % count, capture);
        let mut file = fs::File::create_new("foreground.json").unwrap();
        serde_json::to_writer(&mut file, &rows).unwrap();
        return;
    }
    let mut rows = Vec::new();
    for i in cases {
        let root = tempfile::tempdir().unwrap();
        let mut child = Command::new(env::current_exe().unwrap())
            .args(args)
            .env_clear()
            .env("PATH", "/usr/bin:/bin")
            .env("HOME", root.path())
            .env("CODER_HOME", root.path())
            .env("TMPDIR", root.path())
            .env(CHILD, i.to_string())
            .current_dir(root.path())
            .stdin(Stdio::piped())
            .stdout(Stdio::null())
            .spawn()
            .unwrap();
        writeln!(
            child.stdin.take().unwrap(),
            "{}",
            command(capture.case(i % count))
        )
        .unwrap();
        let Some(status) = child.wait_timeout(Duration::from_secs(24)).unwrap() else {
            let _ = child.kill();
            let _ = child.wait();
            panic!("child watchdog: {i}");
        };
        assert!(status.success(), "failed child {i}");
        let data = fs::read(root.path().join("foreground.json")).unwrap();
        let case: Vec<Vec<u64>> = serde_json::from_slice(&data).unwrap();
        if evidence {
            assert!(case.len() == 1 && case[0].len() == 39);
            assert_eq!(case[0][..2], [i / count, i % count]);
            rows.extend(case);
            continue;
        }
        if paid {
            assert!(case.len() == 1 && case[0].len() == 30);
            let n = i % count;
            assert_eq!(case[0][..3], [i / count, (n != 0).into(), (n != 1).into()]);
            rows.extend(case);
            continue;
        }
        if veto {
            assert!(case.len() == 2 && case.iter().all(|r| r.len() == 20));
            crate::receipts::observe("foregroundVeto.json", &case);
            return;
        }
        if producer {
            assert!(case.len() == 3 && case.iter().all(|r| r.len() == 21));
            crate::receipts::observe("foregroundProducer.json", &case);
            return;
        }
        assert!(
            !case.is_empty()
                && case.iter().all(|r| (if decision {
                    r.len() == 26
                } else {
                    r.len() == 23 || (admission && r.len() == 24)
                }) && r[0] == i / count
                    && r[1] == i % count)
        );
        rows.extend(case);
    }
    if evidence {
        assert_eq!(rows.len(), 4);
        let (native, sigil) = rows.split_at(2);
        for (a, b) in native.iter().zip(sigil) {
            // No VM serials on native. An inactive goal bypasses the native poll.
            assert_eq!(a[1..16], b[1..16]);
            if a[1] == 1 {
                assert_eq!(a[16..25], b[16..25]);
            }
            assert_eq!(a[28], b[28]);
            assert_eq!(a[30..], b[30..]);
        }
        crate::receipts::observe("foregroundEvidence.json", &rows);
        return;
    }
    if paid {
        assert_eq!(rows.len(), 6);
        let (native, sigil) = rows.split_at(3);
        for (a, b) in native.iter().zip(sigil) {
            assert_eq!(a[1..12], b[1..12]);
            assert_eq!(a[15], b[15]);
            assert_eq!(a[17..], b[17..]);
        }
        crate::receipts::observe("foregroundPaid.json", &rows);
        return;
    }
    if decision {
        crate::control::verify_goal_probe();
        assert_eq!(rows.len(), 24);
        let (native, sigil) = rows.split_at(12);
        for (a, b) in native.iter().zip(sigil) {
            // Never equate a graph's inactive poll with a native bypass.
            assert_eq!(a[1..6], b[1..6]);
            assert_eq!(a[20..23], b[20..23]);
            assert_eq!(a[24..], b[24..]);
            if a[4] == 1 && a[1] != 2 {
                assert_eq!(a[6..24], b[6..24]);
            }
        }
        crate::receipts::observe("foregroundDecision.json", &rows);
        return;
    }
    if admission {
        // Check the admission payload separately from the engine-specific
        // clock. The joint replay includes every clock and callback.
        let samples: Vec<_> = rows.iter().filter(|row| row.len() == 24).collect();
        assert!(!samples.is_empty());
        let (native, sigil) = samples.split_at(samples.partition_point(|row| row[0] == 0));
        assert_eq!(native.len(), sigil.len());
        for (left, right) in native.iter().zip(sigil) {
            assert_eq!(&left[1..23], &right[1..23]);
        }
        crate::receipts::observe("foregroundAdmission.json", &rows);
        return;
    }
    crate::receipts::observe("foregroundDelivery.json", &rows);
}

fn goal_offers() -> Value {
    json!([
        {"type":"function","name":"get_goal","description":"Read the user's session objective, status, elapsed time, usage and remaining token budget.","strict":false,
        "parameters":{"type":"object","properties":{},"required":[],"additionalProperties":false}},
        {"type":"function","name":"update_goal","description":"End goal work. First tell the user the result. Complete only after verifying the entire objective. Blocked requires the same blocker on three consecutive goal turns and no safe progress possible. Pause only if the user explicitly asks. Never stop merely because the task is difficult.","strict":false,
        "parameters":{"type":"object","properties":{"status":{"type":"string","enum":["complete","blocked","paused"]}},"required":["status"],"additionalProperties":false}}
    ])
}

// A real prior reply supplies enough history to spend the normal visit budget.
fn fuel_child(parts: usize) -> Vec<u64> {
    assert!(matches!(parts, 42 | 46));
    fuel_run(parts, None)
}

// None is the original pair of two-turn graphs. Some selects a controller
// for the matched three-turn run; never override the interpreter visit bound.
fn fuel_run(parts: usize, slot: Option<bool>) -> Vec<u64> {
    let graph = slot.unwrap_or(true);
    let budget = if slot.is_some() { 3000 } else { 2000 };
    let home = PathBuf::from(env::var_os("CODER_HOME").unwrap())
        .canonicalize()
        .unwrap();
    assert!(env::current_dir().unwrap().canonicalize().unwrap() == home);
    assert!(fs::read_dir(&home).unwrap().next().is_none());
    let server = Server::http("127.0.0.1:0").unwrap();
    let cfg = json!({"provider":"openai-responses","api_base":format!("http://{}",server.server_addr()),
        "auth":"none","model":"local","stream":false,"session_titles":"off","project_instructions":false,
        "context_window":262144,"request_max_retries":0,"compaction":{"enabled":true,"keep_recent_tokens":1},
        "pricing_per_token":{"per_million":[1,1,1,1],"long_above":4096,"long":[2,1,1,1]}});
    fs::File::create_new("config.json")
        .unwrap()
        .write_all(cfg.to_string().as_bytes())
        .unwrap();
    fs::File::create_new("coder.sgl")
        .unwrap()
        .write_all(include_bytes!("../../../benchmarks/sigil/coder.sgl"))
        .unwrap();
    let run = thread::Builder::new()
        .stack_size(8 * 1024 * 1024)
        .spawn(move || {
            let dispatch = |args: &[&str]| {
                let cli = crate::Cli::try_parse_from(args.iter().copied()).unwrap();
                assert!(crate::dispatch(cli).unwrap() == ExitCode::SUCCESS);
            };
            dispatch(&[
                "coder",
                "--plain",
                "--no-bash",
                "--context-policy",
                "full",
                "-p",
                "seed",
            ]);
            LOG.set(Some(Trace {
                events: Vec::with_capacity(if slot.is_some() { 960 } else { 600 }),
                slot: slot.map(|_| SlotLog {
                    seed: State::read(),
                    samples: vec![],
                }),
                decisions: slot.map(|_| Vec::new()),
                ..Default::default()
            }));
            let mut args = vec![
                "coder",
                "--plain",
                "--no-bash",
                "--continue",
                "--context-policy",
                "full",
            ];
            if graph {
                args.extend(["--session-program", "coder.sgl"]);
            }
            let (turns, timeout) = if slot.is_some() {
                ("3", "90")
            } else {
                ("2", "45")
            };
            args.extend(["--max-turns", turns, "--timeout-s", timeout]);
            dispatch(&args);
            LOG.take().unwrap()
        })
        .unwrap();

    // A rising price break, not an explicit compaction threshold, partitions
    // history into (4096 - 2048) * 4 bytes. Use distinguishable ASCII blocks.
    let seed = (0..parts - 1)
        .map(|i| format!("{i:02}").repeat(4096))
        .collect::<String>()
        + "end";
    let prior = format!("[User]: seed\n\n[Assistant]: {seed}");
    let offers = goal_offers();
    let input = |role: &str, text: &str| json!({"type":"message","role":role,"content":[{"type":"input_text","text":text}]});
    let opening = input(
        "user",
        &format!(
            "Pursue this session goal: verify the ledger\n\nKeep the full objective intact. Verify each requirement against current evidence before calling update_goal with status complete. Report concrete progress; unfinished work continues automatically. Use get_goal after compaction. Only use blocked after the same unavoidable blocker persists for three consecutive goal turns. Explain the outcome before updating status. Token budget: {budget}; remaining: {budget}."
        ),
    );
    let reminder = |step: usize| {
        format!(
            "[harness] Goal turn {}. Continue the user's active goal. Recover the objective with get_goal if needed. Take the next concrete step, verify results and use update_goal when complete or genuinely blocked. Token budget: {budget}; remaining: {}.",
            step + 1,
            budget - 27 * (parts + step)
        )
    };
    let mut peers = Vec::new();
    let mut notes = vec![];
    let mut main = Vec::<Value>::new();
    let mut hashes = Vec::new();
    let mut sid = None;
    let start = Instant::now();
    while !run.is_finished() {
        assert!(start.elapsed() < Duration::from_secs(if slot.is_some() { 100 } else { 55 }));
        let Some(mut req) = server.recv_timeout(Duration::from_millis(10)).unwrap() else {
            continue;
        };
        assert_eq!(req.method(), &tiny_http::Method::Post);
        assert_eq!(req.url(), "/responses");
        let id = req
            .headers()
            .iter()
            .find(|h| h.field.equiv("session_id"))
            .unwrap();
        let id = uuid::Uuid::parse_str(id.value.as_str()).unwrap();
        assert!(*sid.get_or_insert(id) == id);
        assert!(!req.headers().iter().any(|h| h.field.equiv("authorization")));
        let mut raw = vec![];
        req.as_reader().read_to_end(&mut raw).unwrap();
        let b: Value = serde_json::from_slice(&raw).unwrap();
        hashes.push(crate::session::hex(&Sha256::digest(&raw)));
        assert!(
            b["prompt_cache_key"] == id.simple().to_string()
                && b["model"] == "local"
                && b["stream"] == false
                && b["store"] == false
        );
        let output = if hashes.len() == 1 {
            assert!(b["tools"] == json!([]) && b["input"] == json!([input("user", "seed")]));
            json!({"type":"message","role":"assistant","content":[{"type":"output_text","text":seed}]})
        } else if b["tools"] == json!([]) {
            let i = notes.len();
            assert!(
                i < parts && main.is_empty() && b["max_output_tokens"].as_u64().unwrap() >= 256
            );
            let chunk = &prior[8192 * i..prior.len().min(8192 * (i + 1))];
            let task = b["input"][0]["content"][0]["text"].as_str().unwrap();
            assert!(task.starts_with(&format!("<conversation>\n{chunk}\n</conversation>\n\nSummarize this part of the conversation.\nProduce a concise checkpoint")));
            assert!(b["input"] == json!([input("user", task)]));
            notes.push(format!("part {i}"));
            json!({"type":"message","role":"assistant","content":[{"type":"output_text","text":notes[i]}]})
        } else {
            let ceiling = if slot == Some(false) { 3 } else { 2 };
            assert!(notes.len() == parts && main.len() < ceiling && b["tools"] == offers);
            let compacted = format!(
                "The conversation history before this point was compacted into the following summary:\n\n<summary>\n{}\n</summary>",
                notes.join("\n\n")
            );
            let mut expected = vec![input("user", &compacted), opening.clone()];
            if let Some(first) = main.first() {
                assert!(first["instructions"] == b["instructions"] && first["tools"] == b["tools"]);
                for i in 1..=main.len() {
                    expected.extend([message(i), input("developer", &reminder(i))]);
                }
            }
            assert!(b["input"] == json!(expected) && wire_items(&State::read()) == expected);
            main.push(b);
            message(main.len())
        };
        let reply = json!({"status":"completed","output":[output],"usage":{"input_tokens":100,"input_tokens_details":{"cached_tokens":80,"cache_write_tokens":5},"output_tokens":7}});
        if slot.is_some() && hashes.len() > 1 {
            // The controller cannot return from this synchronous send until
            // the peer releases it. Record receipt, not a client attempt.
            let mut peer = Event::new(Peer, hashes.len() as u64);
            if !main.is_empty() {
                peer.state = Some(State::read());
            }
            peer.reply = Some(reply.clone());
            peers.push(peer);
        }
        req.respond(
            Response::from_string(reply.to_string())
                .with_header(Header::from_bytes("Content-Type", "application/json").unwrap()),
        )
        .unwrap();
    }
    let mut trace = run.join().unwrap();
    assert!(server.try_recv().unwrap().is_none());
    if let Some(graph) = slot {
        assert_eq!(notes.len(), 68);
        assert!(Some(trace.slot.as_ref().unwrap().seed.provider) == sid);
        trace.events.extend(peers);
        trace.events.sort_unstable_by_key(|e| e.seq);
        let notes = [1, 2].map(|i| input("developer", &reminder(i)));
        return last_slot_row(&trace, graph, &main, &hashes, &opening, &notes);
    }
    let report = trace.report.as_ref().unwrap();
    let cut = report["exit"] == "ActivationLimit";
    assert_eq!(cut, parts == 46);
    assert!(cut || report["exit"] == "success");
    assert_eq!(report.get("output").is_none(), cut);
    assert_eq!(
        report["summary"],
        json!({"sent":parts,"reported":parts,"archives":1})
    );
    assert_eq!(report["calls"], main.len());
    assert_eq!(main.len(), if cut { 1 } else { 2 });
    let visits = report["visits"].as_array().unwrap();
    assert_eq!(visits.len(), if cut { 256 } else { 254 });
    let mut stack = Vec::<usize>::new();
    let mut next = 1;
    let mut handoff = vec![];
    let mut posts = vec![];
    let mut begins = vec![];
    for (i, e) in trace.events.iter().enumerate() {
        assert_eq!(e.seq, i as u64 + 1);
        match e.point {
            Running | Returned => {
                let v = &visits[e.id - 1];
                assert!(v["id"] == e.id && v["frame"] == e.frame && v["outcome"] != "failed");
                assert_eq!(
                    e.site,
                    site(v["agent"].as_str().unwrap(), v["site"].as_str().unwrap())
                );
                // Older foreground aliases do not name the compaction work sites.
                if e.site == 0 {
                    assert!(v["agent"] == "CompactContext" && e.frame == 7);
                    assert!(matches!(
                        v["site"].as_str().unwrap(),
                        "plan"
                            | "check"
                            | "chunk"
                            | "admit"
                            | "send"
                            | "settle"
                            | "append"
                            | "validate"
                            | "commit"
                    ));
                }
                if e.point == Running {
                    assert_eq!(e.id, next);
                    next += 1;
                    assert_eq!(e.frame, stack.last().copied().unwrap_or(0));
                    stack.push(e.id);
                } else {
                    assert_eq!(stack.pop(), Some(e.id));
                }
            }
            Failed => panic!("fuel rejection has no allocated visit here"),
            GraphExit => assert!(stack.is_empty() && e.result == u64::from(!cut)),
            _ => {
                let id = *stack.last().unwrap();
                let s = e.state.as_ref().unwrap();
                assert!(Some(s.provider) == sid);
                match e.point {
                    Begin => {
                        assert!(
                            visits[id - 1]["site"] == "turn"
                                && visits[id - 1]["outcome"] == "ready"
                        );
                        begins.push(id);
                    }
                    Send => {
                        assert!(visits[id - 1]["site"] == "ask");
                        assert!(main[posts.len()]["input"] == json!(wire_items(s)));
                        posts.push(id);
                    }
                    Deliver | Consider | Saved | Delivered => {
                        assert!(
                            visits[id - 1]["site"] == "queue"
                                && visits[id - 1]["outcome"] == "delivered"
                        );
                        handoff.push((id, e.point));
                    }
                    Declined | Skipped => panic!("last turn must bypass the callback"),
                    _ => (),
                }
            }
        }
    }
    assert!(stack.is_empty() && next == visits.len() + 1);
    let q = 25 + 5 * parts;
    assert_eq!(
        handoff,
        [Deliver, Consider, Saved, Delivered].map(|p| (q, p))
    );
    assert_eq!(begins, [2, q + 1]);
    assert!(visits[q - 2]["site"] == "final" && visits[q - 2]["outcome"] == "ready");
    assert_eq!(posts.len(), main.len());
    assert_eq!(posts[0], q - 7);
    if !cut {
        assert_eq!(posts[1], q + 12);
        assert!(visits[253]["site"] == "queue" && visits[253]["outcome"] == "done");
    }
    let end = State::read();
    let usage: Vec<_> = end
        .journal
        .iter()
        .filter(|e| e["type"] == "usage")
        .collect();
    let requests: Vec<_> = end
        .transport
        .iter()
        .filter(|e| e["kind"] == "request")
        .collect();
    assert_eq!(usage.len(), hashes.len());
    assert_eq!(requests.len(), hashes.len());
    let mut ids = std::collections::HashSet::new();
    for (i, (u, r)) in usage.iter().zip(requests).enumerate() {
        assert!(r["sha"] == hashes[i] && r["n"] == i + 1 && u["request"] == r["n"]);
        assert_eq!(u["purpose"] == "compaction", (1..=parts).contains(&i));
        let id = u["billing_id"].as_str().unwrap();
        assert!(!id.is_empty() && ids.insert(id));
        assert!(
            u["input_tokens"] == 100
                && u["cached_tokens"] == 80
                && u["cache_write_tokens"] == 5
                && u["output_tokens"] == 7
        );
    }
    let m = &end.meta;
    assert!(
        m["last_billing_id"] == usage.last().unwrap()["billing_id"]
            && m["model_calls"] == usage.len()
    );
    assert!(m["turn"] == main.len() + 1 && m["summary_submission"].is_null());
    assert!(
        m["economics"]["summary_calls"] == parts
            && m["economics"]["compacted"] == 1
            && m["usage_complete"] == true
    );
    assert!(m["bash_calls"] == 0 && m["tool_calls"] == 0 && end.count("goal_continuation") == 1);
    let units = m["thread_goal"]["tokens_used"].as_u64().unwrap();
    assert!(m["thread_goal"]["status"] == "paused" && units == 27 * (usage.len() as u64 - 1));
    let [exit, result] = end.journal.last_chunk::<2>().unwrap();
    assert!(
        exit["type"] == "sigil_graph"
            && exit["revision"] == crate::program::FULL_REVISION
            && exit["exit"] == report["exit"]
            && result["type"] == "result"
    );
    for k in [
        "turn",
        "model_calls",
        "input_tokens",
        "cached_tokens",
        "cache_write_tokens",
        "output_tokens",
        "economics_checksum",
    ] {
        assert!(!m[k].is_null() && m[k] == result["usage"][k]);
    }
    if cut {
        assert!(
            result["status"] == "error"
                && result["summary"] == "Coder graph failed: ActivationLimit"
        );
    } else {
        assert!(
            result["status"] == "done"
                && report["output"]["answer"] == "section 2 checked"
                && result["summary"] == report["output"]["answer"]
        );
    }
    let saved = trace
        .events
        .iter()
        .find(|e| e.point == Saved)
        .unwrap()
        .state
        .as_ref()
        .unwrap();
    let second = trace
        .events
        .iter()
        .filter(|e| e.point == Begin)
        .nth(1)
        .unwrap()
        .state
        .as_ref()
        .unwrap();
    assert!(
        saved.items == second.items
            && saved.journal == second.journal
            && saved.meta["generation"] == second.meta["generation"]
    );
    let mut delivered = main[0]["input"].as_array().unwrap().clone();
    delivered.extend([message(1), input("developer", &reminder(1))]);
    assert!(
        wire_items(saved) == delivered
            && saved.count("goal_continuation") == 1
            && saved.count("usage") == parts as u64 + 2
    );
    let messages: Vec<Value> =
        serde_json::from_slice(&fs::read(end.dir.join("messages.json")).unwrap()).unwrap();
    assert!(
        messages.len() == 2
            && messages[0]["text"] == "seed"
            && messages[1]["recall_text"] == "/goal --budget 2000 verify the ledger"
    );
    assert!(messages[1]["text"] == opening["content"][0]["text"]);
    if !cut {
        delivered.push(message(2));
    }
    assert!(wire_items(&end) == delivered && end.count("model_call") == 1 + main.len() as u64);
    assert!(
        end.count("sigil_graph") == 1 && end.count("compaction") == 1 && end.count("result") == 2
    );
    vec![
        notes.len() as u64,
        visits.len() as u64,
        cut.into(),
        report.get("output").is_some().into(),
        handoff[3].0 as u64,
        begins[1] as u64,
        posts[0] as u64,
        posts.get(1).copied().unwrap_or(0) as u64,
        saved.items.len() as u64,
        main[0]["tools"].as_array().unwrap().len() as u64,
        main.len() as u64,
        end.count("goal_continuation"),
        end.count("model_call"),
        usage.len() as u64,
        units,
        (result["status"] == "error").into(),
    ]
}

#[test]
fn foreground_fuel() {
    fuel_replay(false);
}

#[test]
fn foreground_last_slot() {
    fuel_replay(true);
}

fn fuel_replay(last: bool) {
    let (select, test, cases) = if last {
        (
            "CODER_TEST_LAST_SLOT",
            "agent::loopback::foreground::foreground_last_slot",
            [0_u64, 1],
        )
    } else {
        (
            "CODER_TEST_FOREGROUND_FUEL",
            "agent::loopback::foreground::foreground_fuel",
            [42, 46],
        )
    };
    let args = ["--exact", test, "--nocapture"];
    if let Ok(value) = env::var(select) {
        assert!(
            env::args_os()
                .skip(1)
                .eq(args.map(std::ffi::OsString::from))
        );
        let n = value.parse::<u64>().unwrap();
        assert!(cases.contains(&n));
        let row = if last {
            fuel_run(68, Some(n == 1))
        } else {
            fuel_child(n as usize)
        };
        serde_json::to_writer(fs::File::create_new("fuel.json").unwrap(), &row).unwrap();
        return;
    }
    let mut rows = vec![];
    for n in cases {
        let root = tempfile::tempdir().unwrap();
        let mut child = Command::new(env::current_exe().unwrap())
            .args(args)
            .env_clear()
            .env("PATH", "/usr/bin:/bin")
            .env("HOME", root.path())
            .env("CODER_HOME", root.path())
            .env("TMPDIR", root.path())
            .env(select, n.to_string())
            .current_dir(root.path())
            .stdin(Stdio::piped())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .unwrap();
        writeln!(
            child.stdin.take().unwrap(),
            "/goal --budget {} verify the ledger",
            if last { 3000 } else { 2000 }
        )
        .unwrap();
        let Some(status) = child
            .wait_timeout(Duration::from_secs(if last { 115 } else { 65 }))
            .unwrap()
        else {
            let _ = child.kill();
            let _ = child.wait();
            panic!("fuel child timeout")
        };
        assert!(status.success());
        let row: Vec<u64> =
            serde_json::from_slice(&fs::read(root.path().join("fuel.json")).unwrap()).unwrap();
        assert_eq!((row[0], row.len()), (n, if last { 36 } else { 16 }));
        rows.push(row);
    }
    if last {
        crate::receipts::observe("foregroundLastSlot.json", &rows);
    } else {
        crate::receipts::observe("foregroundFuel.json", &rows);
    }
}

struct SlotLog {
    seed: State,
    samples: Vec<(Stage, u64, u64)>,
}

// Consume the actual event stream, with grants/checks anchored to its most
// recent event. Native shares host order but has no synthetic visit IDs.
struct SlotPath<'a> {
    events: std::slice::Iter<'a, Event>,
    samples: std::slice::Iter<'a, (Stage, u64, u64)>,
    visits: Option<&'a [Value]>,
    tick: u64,
    opened: usize,
    parent: usize,
    posted: u64,
}
impl<'a> SlotPath<'a> {
    fn take(&mut self, point: Point) -> &'a Event {
        let e = self.events.next().unwrap();
        self.tick += 1;
        assert_eq!((e.seq, e.point), (self.tick, point));
        e
    }
    fn check(&mut self, stage: Stage) {
        assert_eq!(
            self.samples.next().copied(),
            Some((stage, self.tick, self.posted))
        );
    }
    fn visit(&mut self, name: &str, outcome: &str, inside: impl FnOnce(&mut Self)) {
        let Some(visits) = self.visits else {
            inside(self);
            return;
        };
        let e = self.take(Running);
        self.opened += 1;
        let v = &visits[self.opened - 1];
        let agent = if self.parent == 0 {
            "Coder"
        } else {
            "CompactContext"
        };
        assert_eq!(
            (e.id, e.frame, e.site),
            (self.opened, self.parent, site(agent, name))
        );
        assert!(
            v["id"] == e.id
                && v["frame"] == e.frame
                && v["site"] == name
                && v["agent"] == agent
                && v["outcome"] == outcome
        );
        self.parent = e.id;
        inside(self);
        self.parent = e.frame;
        let close = self.take(Returned);
        assert_eq!((close.id, close.frame, close.site), (e.id, e.frame, e.site));
    }
    fn leaf(&mut self, name: &str, outcome: &str) {
        self.visit(name, outcome, |_| {});
    }
    fn peer(&mut self, main: bool) {
        let e = self.take(Peer);
        assert_eq!((e.result, e.state.is_some()), (self.posted + 1, main));
    }
}

fn last_slot_path(trace: &Trace, graph: bool, visits: &[Value], parts: usize, main: usize) {
    use Stage::{Cost, Request as Issue, Settlement, Submit};
    let mut p = SlotPath {
        events: trace.events.iter(),
        samples: trace.slot.as_ref().unwrap().samples.iter(),
        visits: graph.then_some(visits),
        tick: 0,
        opened: 0,
        parent: 0,
        posted: 1,
    };
    p.check(Cost);
    p.check(Cost);
    p.check(Submit);
    if graph {
        p.visit("open", "ready", |p| {
            p.take(Open);
        });
    }
    for i in 0..main {
        p.visit("turn", "ready", |p| {
            let begin = p.take(Begin);
            assert_eq!(begin.result, if graph { 0 } else { i as u64 + 1 });
        });
        p.leaf("edit", "ready");
        p.visit("budget", "allowed", |p| p.check(Cost));
        p.leaf("drain", "ready");
        p.leaf("gate", "probe");
        p.visit("auto", "done", |p| {
            if i > 0 {
                p.leaf("measure", "fits");
                return;
            }
            p.leaf("measure", "required");
            p.leaf("plan", "ready");
            p.leaf("check", "clear");
            for _ in 0..parts {
                p.leaf("chunk", "available");
                p.visit("admit", "ready", |p| p.check(Cost));
                p.visit("send", "returned", |p| p.peer(false));
                p.leaf("settle", "reported");
                p.posted += 1;
                p.leaf("append", "valid");
            }
            p.leaf("chunk", "complete");
            p.leaf("validate", "ready");
            p.leaf("commit", "saved");
        });
        p.visit("recheck", "allowed", |p| p.check(Cost));
        p.leaf("progress", "ready");
        p.visit("context", "ready", |p| {
            p.take(Prepared);
        });
        p.leaf("fit", "ready");
        p.visit("ask", "returned", |p| {
            p.take(Send);
            p.check(Issue);
            p.peer(true);
            p.take(Received);
        });
        p.leaf("prior", "drained");
        p.leaf("decode", "valid");
        p.leaf("accept", "ready");
        p.leaf("classify", "final");
        p.visit("finish", "final", |p| {
            p.take(Settled);
            p.posted += 1;
            p.check(Settlement);
        });
        p.visit("final", "ready", |p| {
            p.take(Checked);
        });
        if i < 2 {
            p.visit("queue", "delivered", |p| {
                if graph {
                    p.take(Deliver);
                }
                p.take(Consider);
                p.check(Cost);
                p.take(Saved);
                if graph {
                    p.take(Delivered);
                }
            });
        } else {
            assert!(!graph);
            p.take(NativeStop);
        }
    }
    if graph {
        assert_eq!(p.take(GraphExit).result, 0);
    }
    assert!(p.events.next().is_none() && p.samples.next().is_none());
    assert_eq!(p.opened, visits.len());
}

// The one seed exchange predates the armed trace. Summary usage advances
// lifetime calls, not turns. Check both axes and the intervening trace edit.
fn slot_charges(end: &State, peers: &[&Event], hashes: &[String], parts: usize) -> usize {
    let mut wire = end.transport.iter();
    let mut charges = end.journal.iter().filter(|u| u["type"] == "usage");
    let mut ids = std::collections::HashSet::new();
    let mut turns = 0;
    let mut total = 0.0;
    assert_eq!(hashes.len(), peers.len() + 1);
    for (i, sha) in hashes.iter().enumerate() {
        if i == parts + 1 {
            let edit = wire.next().unwrap();
            assert!(edit["kind"] == "edit" && edit["when"] == "compaction" && edit["turn"] == 2);
        }
        let req = wire.next().unwrap();
        let reply = wire.next().unwrap();
        let charge = charges.next().unwrap();
        assert!(
            req["kind"] == "request"
                && req["n"] == i + 1
                && req["sha"] == sha.as_str()
                && req["turn"] == turns + 1
        );
        assert!(reply["kind"] == "response" && reply["n"] == req["n"] && reply["ok"] == true);
        if i > 0 {
            let body = peers[i - 1].reply.as_ref().unwrap();
            assert!(
                reply["usage"] == body["usage"]
                    && reply["response"]
                        == crate::session::hex(&Sha256::digest(serde_json::to_vec(body).unwrap()))
            );
        }
        if (1..=parts).contains(&i) {
            assert!(charge["purpose"] == "compaction");
        } else {
            assert!(charge["purpose"].is_null());
            turns += 1;
        }
        assert!(
            charge["kind"] == "model_call"
                && charge["request"] == req["n"]
                && charge["turn"] == turns
        );
        let stamp = uuid::Uuid::parse_str(charge["billing_id"].as_str().unwrap()).unwrap();
        assert!(!stamp.is_nil() && stamp != end.provider && ids.insert(stamp));
        assert!(
            charge["input_tokens"] == 100
                && charge["cached_tokens"] == 80
                && charge["cache_write_tokens"] == 5
                && charge["output_tokens"] == 7
        );
        assert!(
            charge["usage_complete"] == true
                && charge["cache_measured"] == true
                && charge["cost_known"] == true
        );
        total += charge["cost_usd"].as_f64().unwrap();
    }
    assert!(wire.next().is_none() && charges.next().is_none());
    let m = &end.meta;
    assert!(
        m["turn"] == turns && m["model_calls"] == ids.len() && m["economics"]["calls"] == ids.len()
    );
    assert!(m["economics"]["summary_calls"] == parts && m["economics"]["compacted"] == 1);
    assert!(m["usage_complete"] == true && m["cost_known"] == true && total > 0.0);
    assert!((m["cost_usd"].as_f64().unwrap() - total).abs() < 1e-10);
    for (key, units) in [
        ("input_tokens", 100),
        ("cached_tokens", 80),
        ("cache_write_tokens", 5),
        ("output_tokens", 7),
    ] {
        assert!(m[key] == ids.len() * units);
    }
    ids.len()
}

fn last_slot_row(
    trace: &Trace,
    graph: bool,
    main: &[Value],
    hashes: &[String],
    opening: &Value,
    notes: &[Value; 2],
) -> Vec<u64> {
    let slot = trace.slot.as_ref().unwrap();
    let seed = &slot.seed;
    let end = State::read();
    let m = &end.meta;
    let events = &trace.events;
    let peers: Vec<_> = events.iter().filter(|e| e.point == Peer).collect();
    let parts = peers.iter().filter(|e| e.state.is_none()).count();
    assert_eq!((parts, main.len()), (68, if graph { 2 } else { 3 }));
    let (visits, cut) = if let Some(r) = &trace.report {
        assert!(graph && r["calls"] == main.len() && r.get("output").is_none());
        assert!(r["summary"] == json!({"sent":parts,"reported":parts,"archives":1}));
        let v = r["visits"].as_array().unwrap();
        assert_eq!(v.len(), 384);
        (v.as_slice(), r["exit"] == "ActivationLimit")
    } else {
        (&[][..], false)
    };
    assert_eq!(graph, cut);
    last_slot_path(trace, graph, visits, parts, main.len());
    let distinct = slot_charges(&end, &peers, hashes, parts);
    let same = events
        .iter()
        .filter_map(|e| e.state.as_ref())
        .chain([&end])
        .all(|s| {
            s.directory == seed.directory
                && s.dir == seed.dir
                && s.record == seed.record
                && s.cwd == seed.cwd
                && s.provider == seed.provider
                && s.meta["economics_scope"] == seed.meta["economics_scope"]
        });
    assert!(same && seed.cwd == env::current_dir().unwrap().canonicalize().unwrap());
    let mut prior = seed;
    for state in events.iter().filter_map(|e| e.state.as_ref()).chain([&end]) {
        assert!(
            state.journal.starts_with(&prior.journal)
                && state.transport.starts_with(&prior.transport)
        );
        let u = state
            .journal
            .iter()
            .rfind(|e| e["type"] == "usage")
            .unwrap();
        let calls = state.count("usage");
        let goal = &state.meta["thread_goal"];
        assert!(
            state.meta["model_calls"] == calls
                && state.meta["last_billing_id"] == u["billing_id"]
                && state.meta["turn"] == u["turn"]
        );
        assert!(
            goal["objective"] == "verify the ledger"
                && goal["token_budget"] == 3000
                && goal["estimated"] == false
        );
        assert!(goal["tokens_used"] == 27 * (calls - 1));
        prior = state;
    }
    let journal = &end.journal;
    let mut kinds = vec![
        "session",
        "user",
        "model_call",
        "assistant",
        "usage",
        "result",
        "session",
        "user",
        "compaction_start",
    ];
    kinds.extend(std::iter::repeat_n("usage", parts));
    kinds.push("compaction");
    for i in 0..main.len() {
        kinds.extend(["model_call", "assistant", "usage"]);
        if i < 2 {
            kinds.push("goal_continuation");
        }
    }
    if graph {
        kinds.push("sigil_graph");
    }
    kinds.push("result");
    assert!(
        journal
            .iter()
            .map(|e| e["type"].as_str().unwrap())
            .eq(kinds)
    );
    assert!(
        seed.journal.len() == 6
            && journal[0]["resumed"] == false
            && journal[6]["resumed"] == true
            && journal[6]["id"] == seed.record
    );
    assert!(
        journal[5]["session"] == seed.record
            && journal[5]["status"] == "done"
            && journal[5]["usage"]["model_calls"] == 1
    );
    let command = "/goal --budget 3000 verify the ledger";
    assert!(
        journal[7]["recall_text"] == command && journal[7]["text"] == opening["content"][0]["text"]
    );
    let messages: Vec<Value> =
        serde_json::from_slice(&fs::read(end.dir.join("messages.json")).unwrap()).unwrap();
    assert!(
        messages.len() == 2
            && messages[0]["text"] == "seed"
            && messages[1]["recall_text"] == command
            && messages[1]["text"] == journal[7]["text"]
    );
    let edit = &journal[9 + parts];
    assert!(
        edit["reason"] == "price_threshold"
            && edit["turn"] == 1
            && edit["old_items"] == 3
            && edit["new_items"] == 2
    );
    let result = journal.last().unwrap();
    assert!(result["session"] == seed.record && result["turn"] == m["turn"]);
    if graph {
        let exit = &journal[journal.len() - 2];
        assert!(
            exit["revision"] == crate::program::FULL_REVISION
                && exit["exit"] == "ActivationLimit"
                && exit["turn"] == m["turn"]
        );
        assert!(
            result["status"] == "error"
                && result["summary"] == "Coder graph failed: ActivationLimit"
                && m["status"] == "error"
        );
    } else {
        assert!(
            result["status"] == "done"
                && result["summary"] == "section 3 checked"
                && m["status"] == "idle"
        );
    }
    assert!(m["thread_goal"]["status"] == "paused" && m["summary_submission"].is_null());
    assert!(m["bash_calls"] == 0 && m["tool_calls"] == 0 && m["economics_checksum"].is_string());
    for k in [
        "turn",
        "model_calls",
        "input_tokens",
        "cached_tokens",
        "cache_write_tokens",
        "output_tokens",
        "cost_usd",
        "cost_limit_extra_usd",
        "cost_known",
        "usage_complete",
        "economics_scope",
        "economics",
        "economics_checksum",
    ] {
        assert!(!m[k].is_null() && result["usage"][k] == m[k], "{k}");
    }
    let points = |point| {
        events
            .iter()
            .filter(move |e| e.point == point)
            .collect::<Vec<_>>()
    };
    let begins = points(Begin);
    let settled = points(Settled);
    let consider = points(Consider);
    let saved = points(Saved);
    let probes = trace.decisions.as_ref().unwrap();
    assert_eq!(probes.len(), 2);
    let mut history = main[0]["input"].as_array().unwrap().clone();
    for (i, packet) in main.iter().enumerate() {
        let held = peers[parts + i].state.as_ref().unwrap();
        let start = held.journal.last().unwrap();
        let req = held.transport.last().unwrap();
        assert!(
            start["kind"] == "request_start"
                && start["turn"] == i + 2
                && req["turn"] == start["turn"]
        );
        assert!(
            req["kind"] == "request"
                && req["n"] == parts + i + 2
                && held.count("usage") == (parts + i + 1) as u64
        );
        assert!(packet["input"] == json!(history) && wire_items(held) == history);
        history.push(message(i + 1));
        let paid = settled[i].state.as_ref().unwrap();
        assert!(wire_items(paid) == history && paid.meta["thread_goal"]["status"] == "active");
        let [answer, usage] = paid.journal.strip_prefix(held.journal.as_slice()).unwrap() else {
            panic!("expected one posted answer")
        };
        assert!(
            answer["text"] == history.last().unwrap()["content"][0]["text"]
                && usage["request"] == req["n"]
        );
        if i == 2 {
            continue;
        }
        let (tick, probe) = probes[i];
        assert_eq!(tick, consider[i].seq);
        assert_eq!(probe.queue, Some([2, 0, 0, 0, 1]));
        assert!(probe.active == Some(true) && probe.check == 1 && probe.saved == Some(true));
        let Some((1, None, Some(spent))) = probe.price else {
            panic!("missing known uncapped decision")
        };
        let before = consider[i].state.as_ref().unwrap();
        let after = saved[i].state.as_ref().unwrap();
        assert!(before.items == paid.items && before.journal == paid.journal);
        assert!(
            (spent
                - before.meta["cost_usd"].as_f64().unwrap()
                - before.meta["cost_limit_extra_usd"].as_f64().unwrap())
            .abs()
                < 1e-10
        );
        let [reminder] = after
            .journal
            .strip_prefix(before.journal.as_slice())
            .unwrap()
        else {
            panic!("expected one reminder")
        };
        assert!(reminder["type"] == "goal_continuation" && reminder["turn"] == usage["turn"]);
        history.push(notes[i].clone());
        assert!(wire_items(after) == history && after.meta["thread_goal"]["status"] == "active");
        assert!(after.meta["generation"] == before.meta["generation"].as_u64().unwrap() + 1);
        // At the limit, graph exit (not a fabricated third Begin) owns the saved suffix.
        let next = begins
            .get(i + 1)
            .copied()
            .unwrap_or_else(|| events.last().unwrap());
        let next = next.state.as_ref().unwrap();
        assert!(
            after.items == next.items
                && after.journal == next.journal
                && after.meta["generation"] == next.meta["generation"]
        );
        for key in [
            "turn",
            "model_calls",
            "cost_usd",
            "cost_limit_extra_usd",
            "economics_checksum",
            "last_billing_id",
        ] {
            assert!(
                paid.meta[key] == before.meta[key]
                    && before.meta[key] == after.meta[key]
                    && after.meta[key] == next.meta[key]
            );
        }
    }
    assert!(wire_items(&end) == history);
    let second = saved[1];
    let store = second.state.as_ref().unwrap();
    let remaining = store.items.last().unwrap()["content"][0]["text"]
        .as_str()
        .unwrap()
        .rsplit_once("remaining: ")
        .unwrap()
        .1
        .strip_suffix('.')
        .unwrap()
        .parse::<u64>()
        .unwrap();
    let num = |x: &Value| x.as_u64().unwrap();
    let visit = |name: &str, n: usize| {
        visits
            .iter()
            .filter(|v| v["site"] == name)
            .nth(n)
            .map_or(0, |v| num(&v["id"]))
    };
    let checks = |stage| slot.samples.iter().filter(|x| x.0 == stage).count() as u64;
    let latest = journal.iter().rfind(|u| u["type"] == "usage").unwrap();
    vec![
        graph.into(),
        visits.len() as u64,
        cut.into(),
        visit("ask", 0),
        visit("queue", 0),
        visit("turn", 1),
        visit("ask", 1),
        visit("final", 1),
        visit("queue", 1),
        visit("turn", 2),
        parts as u64,
        main.len() as u64,
        hashes.len() as u64,
        begins.len() as u64,
        checks(Stage::Request),
        checks(Stage::Cost),
        probes.len() as u64,
        probes.iter().filter(|(_, p)| p.saved == Some(true)).count() as u64,
        store.count("usage"),
        num(&store.meta["thread_goal"]["tokens_used"]),
        store.items.len() as u64,
        remaining,
        begins.iter().filter(|e| e.seq > second.seq).count() as u64,
        peers
            .iter()
            .filter(|e| e.state.is_some() && e.seq > second.seq)
            .count() as u64,
        end.count("model_call"),
        end.count("usage"),
        num(&latest["request"]),
        num(&m["turn"]),
        num(&m["model_calls"]),
        end.count("goal_continuation"),
        end.items.len() as u64,
        num(&m["thread_goal"]["tokens_used"]),
        (m["thread_goal"]["status"] == "paused").into(),
        (result["status"] == "error").into(),
        same.into(),
        distinct as u64,
    ]
}

// One isolated dispatch per input: cancellation, pending exit, then both.
#[test]
fn foreground_paid() {
    replay(Capture::Paid);
}

struct Paid {
    queued: bool,
    cancel: bool,
    flag: std::cell::Cell<Option<bool>>,
}

// Both single-text captures require every event through the returned final view.
fn first_text<'a>(
    trace: &'a Trace,
    visits: Option<&'a [Value]>,
    samples: &'a [(Stage, u64, u64)],
) -> SlotPath<'a> {
    use Stage::{Cost, Request as Issue, Settlement, Submit};
    let mut p = SlotPath {
        events: trace.events.iter(),
        samples: samples.iter(),
        visits,
        tick: 0,
        opened: 0,
        parent: 0,
        posted: 0,
    };
    p.check(Cost);
    p.check(Cost);
    p.check(Submit);
    if visits.is_some() {
        p.visit("open", "ready", |p| {
            p.take(Open);
        });
    }
    p.visit("turn", "ready", |p| {
        p.take(Begin);
    });
    p.leaf("edit", "ready");
    p.visit("budget", "allowed", |p| p.check(Cost));
    p.leaf("drain", "ready");
    p.leaf("gate", "probe");
    p.visit("auto", "done", |p| p.leaf("measure", "fits"));
    p.visit("recheck", "allowed", |p| p.check(Cost));
    p.leaf("progress", "ready");
    p.visit("context", "ready", |p| {
        p.take(Prepared);
    });
    p.leaf("fit", "ready");
    p.visit("ask", "returned", |p| {
        p.take(Send);
        p.check(Issue);
        let peer = p.take(Peer);
        assert!(peer.wire_bound && peer.result == 200);
        p.take(Received);
    });
    p.leaf("prior", "drained");
    p.leaf("decode", "valid");
    p.leaf("accept", "ready");
    p.leaf("classify", "final");
    p.visit("finish", "final", |p| {
        assert_eq!(p.take(Settled).result, 1);
        p.posted += 1;
        p.check(Settlement);
    });
    p.visit("final", "ready", |p| {
        p.take(Checked);
    });
    p
}

// Reuse the strict nested visit walker through the actual final.ready return.
// Only the last queue can fail. Native has host marks but no VM serials.
fn paid_path(trace: &Trace, graph: bool, queued: bool, tick: u64) -> [u64; 3] {
    use Stage::{Cost, Request as Issue};
    let visits = trace.report.as_ref().map(|r| {
        assert!(r["calls"] == 1 && r["summary"]["sent"] == 0);
        if queued {
            assert!(r["exit"] == "success" && r["output"]["answer"] == "section 1 checked");
        } else {
            assert!(r["exit"] == "LoopbackFailure" && r.get("output").is_none());
        }
        r["visits"].as_array().unwrap().as_slice()
    });
    assert_eq!(visits.is_some(), graph);
    let admission = trace.admission.as_ref().unwrap();
    let samples: Vec<_> = admission
        .iter()
        .map(|a| {
            assert!(a.ledger && a.bound == (a.stage == Issue));
            if a.stage == Cost {
                assert_eq!((a.money, a.outcome), ([true, true], 1));
            }
            (a.stage, a.tick, a.state.count("usage"))
        })
        .collect();
    let mut p = first_text(trace, visits, &samples);
    let ids = if let Some(visits) = visits {
        let ready = &trace.events[p.tick as usize - 1];
        let queue = p.take(Running);
        assert_eq!((ready.id, queue.id, visits.len()), (19, 20, 20));
        assert_eq!((queue.site, queue.frame), (site("Coder", "queue"), 0));
        p.take(Deliver);
        assert_eq!(p.take(Consider).seq, tick);
        if queued {
            p.take(Declined);
            p.take(Skipped);
        }
        let close = p.take(if queued { Returned } else { Failed });
        assert_eq!(
            (close.id, close.site, close.frame),
            (queue.id, queue.site, 0)
        );
        let v = visits.last().unwrap();
        assert!(
            v["id"] == close.id && v["agent"] == "Coder" && v["site"] == "queue" && v["frame"] == 0
        );
        assert!(v["outcome"] == if queued { "done" } else { "failed" });
        assert_eq!(p.take(GraphExit).result, u64::from(queued));
        [
            ready.id as u64,
            close.id as u64,
            1 + u64::from(close.point == Failed),
        ]
    } else {
        assert_eq!(p.take(Consider).seq, tick);
        if queued {
            p.take(Declined);
            p.take(NativeStop);
        }
        [0; 3]
    };
    assert_eq!(p.take(DispatchExit).result, 1);
    assert!(p.events.next().is_none() && p.samples.next().is_none());
    ids
}

fn paid_row(mut trace: Trace, graph: bool) -> Vec<u64> {
    trace.events.sort_unstable_by_key(|e| e.seq);
    let input = trace.paid.as_ref().unwrap();
    let queued = input.queued;
    let flag = input.flag.get().unwrap();
    assert_eq!(flag, input.cancel);
    let &[(tick, probe)] = trace.decisions.as_deref().unwrap() else {
        panic!("expected one consideration")
    };
    let queue = probe.queue.unwrap();
    assert_eq!(
        queue,
        if queued {
            [2, 1, 1, 0, 2]
        } else {
            [2, 0, 0, 0, 1]
        }
    );
    assert_eq!(probe.active, (!queued).then_some(true));
    assert_eq!(probe.check, if queued { 0 } else { 2 });
    assert!(probe.price.is_none() && probe.saved.is_none());
    let ids = paid_path(&trace, graph, queued, tick);
    let events = &trace.events;
    let paid = events[tick as usize - 1].state.as_ref().unwrap();
    let end = events.last().unwrap().state.as_ref().unwrap();
    let (owner, same_stamp) = paid_ledger(&trace, paid, end, queued);
    let m = &end.meta;
    let result = end.journal.last().unwrap();
    let count = |point| events.iter().filter(|e| e.point == point).count() as u64;
    let asks = events
        .iter()
        .filter(|e| e.point == Running && e.site == site("Coder", "ask"))
        .count();
    let mut row = vec![graph.into(), queued.into(), flag.into()];
    row.extend(queue);
    row.extend([
        probe.active.map_or(0, |b| 1 + u64::from(b)),
        probe.check,
        probe.price.map_or(0, |(v, _, _)| v),
        probe.saved.map_or(0, |b| if b { 1 } else { 2 }),
    ]);
    row.extend(ids);
    row.extend([
        count(Begin),
        asks as u64,
        count(Send),
        count(Peer),
        end.count("model_call"),
        end.count("usage"),
        m["model_calls"].as_u64().unwrap(),
        (m["cost_usd"].as_f64().unwrap() * 100.).round() as u64,
        m["thread_goal"]["tokens_used"].as_u64().unwrap(),
        end.count("goal_continuation"),
        end.count("interrupt"),
        1 + u64::from(result["status"] == "interrupted"),
        decision_status(end),
        owner.into(),
        same_stamp.into(),
    ]);
    row
}

// The POST still has no charge. Settled must already expose the only
// debit; neither returning the view nor interruption can replace it.
fn paid_ledger(trace: &Trace, paid: &State, end: &State, queued: bool) -> (bool, bool) {
    let admissions = trace.admission.as_ref().unwrap();
    let states = trace.events.iter().filter_map(|e| e.state.as_ref());
    let owner = states.chain(admissions.iter().map(|a| &a.state)).all(|s| {
        s.dir == end.dir
            && s.directory == end.directory
            && s.record == end.record
            && s.cwd == end.cwd
            && s.provider == end.provider
    });
    assert!(owner && decision_status(paid) == 1 && decision_status(end) == 4);
    let mut kinds = vec!["session", "user", "model_call", "assistant", "usage"];
    let names = |s: &State, names: &[&str]| {
        s.journal
            .iter()
            .map(|e| e["type"].as_str().unwrap())
            .eq(names.iter().copied())
    };
    assert!(names(paid, &kinds) && end.journal.starts_with(&paid.journal));
    if let Some(report) = &trace.report {
        let g = &end.journal[kinds.len()];
        assert!(g["exit"] == report["exit"] && g["revision"] == crate::program::FULL_REVISION);
        kinds.push("sigil_graph");
    }
    assert!(
        end.items.starts_with(&paid.items)
            && paid.items.len() == 2
            && wire_items(paid)[1] == message(1)
    );
    if !queued {
        kinds.push("interrupt");
        assert!(
            end.items[2]["role"] == "developer"
                && end.items[2]["content"][0]["text"]
                    == "[harness] the user interrupted your previous turn."
        );
    }
    kinds.push("result");
    assert!(names(end, &kinds) && end.items.len() == 2 + usize::from(!queued));
    let result = end.journal.last().unwrap();
    assert!(
        result["session"] == end.record
            && result["status"] == if queued { "done" } else { "interrupted" }
    );
    let usage = &paid.journal[4];
    let stamp = &usage["billing_id"];
    assert!(
        !uuid::Uuid::parse_str(stamp.as_str().unwrap())
            .unwrap()
            .is_nil()
    );
    let mut posted = false;
    let mut same_stamp = true;
    for e in &trace.events {
        let Some(s) = &e.state else { continue };
        posted |= e.point == Settled;
        let goal = &s.meta["thread_goal"];
        assert!(goal["token_budget"] == 100 && goal["estimated"] == false);
        let n = u64::from(posted);
        assert!(
            s.count("usage") == n && s.meta["model_calls"] == n && goal["tokens_used"] == 27 * n
        );
        if posted {
            assert!(s.journal.starts_with(&paid.journal) && s.transport == end.transport);
            same_stamp &= s.meta["last_billing_id"] == *stamp;
        } else {
            assert!(s.meta["last_billing_id"].is_null());
        }
    }
    assert!(posted && same_stamp && end.transport.len() == 2);
    let reply = &end.transport[1];
    assert!(
        reply["kind"] == "response"
            && reply["ok"] == true
            && reply["n"] == 1
            && reply["usage"]["cost_usd"] == 0.03
    );
    assert!(
        usage["request"] == reply["n"] && usage["turn"] == 1 && usage["provider_cost_usd"] == 0.03
    );
    let m = &end.meta;
    assert!(
        usage["cache_measured"] == true
            && usage["usage_complete"] == true
            && usage["cost_usd"] == m["cost_usd"]
    );
    for (k, n) in [
        ("input_tokens", 100),
        ("cached_tokens", 80),
        ("cache_write_tokens", 5),
        ("output_tokens", 7),
    ] {
        assert!(usage[k] == n && m[k] == n);
    }
    for k in [
        "turn",
        "model_calls",
        "cost_known",
        "cost_usd",
        "cost_limit_extra_usd",
        "usage_complete",
        "economics_checksum",
    ] {
        assert!(!m[k].is_null() && m[k] == paid.meta[k] && result["usage"][k] == m[k]);
    }
    assert!(
        m["status"] == "idle" && m["turn"] == 1 && m["tool_calls"] == 0 && m["bash_calls"] == 0
    );
    assert!(
        m["cost_known"] == true
            && m["usage_complete"] == true
            && m["cost_usd"] == 0.03
            && m["cost_limit_extra_usd"] == 0.0
    );
    (owner, same_stamp)
}

// Omitted usage and valid but unpriced usage are different reasons to stop.
#[test]
fn foreground_evidence() {
    replay(Capture::Evidence);
}

// Return the actual Consider/probe projection, then the two VM visit IDs and close.
fn evidence_path(trace: &Trace, graph: bool, measured: bool) -> [u64; 12] {
    let visits = trace.report.as_ref().map(|r| {
        assert!(r["calls"] == 1 && r["summary"]["sent"] == 0);
        if measured {
            assert!(r["exit"] == "LoopbackFailure" && r.get("output").is_none());
        } else {
            assert!(r["exit"] == "success" && r["output"]["answer"] == "section 1 checked");
        }
        r["visits"].as_array().unwrap().as_slice()
    });
    assert_eq!(visits.is_some(), graph);
    let samples: Vec<_> = trace
        .admission
        .as_ref()
        .unwrap()
        .iter()
        .map(|a| {
            let posts = a.state.count("usage");
            assert!(a.ledger && a.bound == (a.stage == Stage::Request));
            if a.stage == Stage::Cost {
                assert_eq!(a.money, [true, posts == 0]);
                assert_eq!(a.outcome, if posts == 0 { 1 } else { 2 });
            }
            if a.stage == Stage::Settlement {
                assert_eq!((a.outcome, a.active), (1, measured));
            }
            (a.stage, a.tick, posts)
        })
        .collect();
    let mut p = first_text(trace, visits, &samples);
    let ready = &trace.events[p.tick as usize - 1];
    let open = graph.then(|| p.take(Running));
    if graph {
        p.take(Deliver);
    }
    let probes = trace.decisions.as_deref().unwrap();
    let consider = trace.events.iter().filter(|e| e.point == Consider).count();
    assert_eq!(consider, probes.len());
    let probe = if graph || measured {
        let &[(tick, probe)] = probes else {
            panic!("expected one probe")
        };
        assert_eq!(p.take(Consider).seq, tick);
        assert_eq!(probe.queue, Some([2, 0, 0, 0, 1]));
        assert_eq!(probe.active, Some(measured));
        if measured {
            assert_eq!(probe.check, 1);
            assert_eq!(probe.price, Some((2, Some(0.04), None)));
            p.check(Stage::Cost);
        } else {
            assert!(probe.check == 0 && probe.price.is_none());
            p.take(Declined);
            p.take(Skipped);
        }
        assert!(probe.saved.is_none());
        probe
    } else {
        assert!(probes.is_empty());
        p.take(NativeStop);
        Default::default()
    };
    let (final_id, queue_id, queue_end) = if let Some(open) = open {
        let visits = visits.unwrap();
        assert_eq!(
            (ready.point, ready.id, open.id, visits.len()),
            (Returned, 19, 20, 20)
        );
        assert_eq!((open.site, open.frame), (site("Coder", "queue"), 0));
        let close = p.take(if measured { Failed } else { Returned });
        assert_eq!(
            (close.id, close.site, close.frame),
            (open.id, open.site, open.frame)
        );
        let v = &visits[close.id - 1];
        assert!(
            v["agent"] == "Coder" && v["site"] == "queue" && v["frame"] == 0 && v["id"] == close.id
        );
        assert!(v["outcome"] == if measured { "failed" } else { "done" });
        assert_eq!(p.take(GraphExit).result, u64::from(!measured));
        (
            ready.id as u64,
            close.id as u64,
            1 + u64::from(close.point == Failed),
        )
    } else {
        (0, 0, 0)
    };
    assert_eq!(p.take(DispatchExit).result, 1);
    assert!(p.events.next().is_none() && p.samples.next().is_none());
    let queue = probe.queue.unwrap_or_default();
    let (price, cap, spent) = probe.price.unwrap_or_default();
    [
        consider as u64,
        queue[0],
        queue[4],
        probe.active.map_or(0, |b| 1 + u64::from(b)),
        probe.check,
        price,
        cap.is_some().into(),
        spent.is_some().into(),
        probe.saved.map_or(0, |b| if b { 1 } else { 2 }),
        final_id,
        queue_id,
        queue_end,
    ]
}

fn evidence_row(mut trace: Trace, graph: bool, case: u64, packet: Value) -> Vec<u64> {
    trace.events.sort_unstable_by_key(|e| e.seq);
    let events = &trace.events;
    let at = |point| events.iter().find(|e| e.point == point).unwrap();
    let peer = at(Peer);
    let held = peer.state.as_ref().unwrap();
    let reply = peer.reply.as_ref().unwrap();
    // Trace response indexing collapses absent and null. Classify at the peer.
    let kind = match reply.get("usage") {
        None => 0,
        Some(Value::Null) => 1,
        Some(Value::Object(_)) => 2,
        _ => panic!("invalid usage field"),
    };
    let measured = kind == 2;
    assert!(kind != 1 && case == u64::from(measured));
    let quote = ["cost_usd", "cost"]
        .iter()
        .any(|&k| reply["usage"].get(k).is_some());
    assert!(!quote && reply["status"] == "completed" && reply["output"] == json!([message(1)]));
    if measured {
        assert!(
            reply["usage"]
                == json!({"input_tokens":100,"input_tokens_details":{"cached_tokens":80,"cache_write_tokens":5},"output_tokens":7})
        );
    }
    let path = evidence_path(&trace, graph, measured);
    let settled = at(Settled).state.as_ref().unwrap();
    let end = at(DispatchExit).state.as_ref().unwrap();
    // Wire::attempt checks the exact opening text, POST bytes, and session header.
    assert!(
        packet
            == json!({
                "model":"local", "instructions":"You are Coder. No tools are available. Answer the user's request directly.",
                "input":wire_items(held), "tools":goal_offers(), "parallel_tool_calls":true,
                "reasoning":{"effort":"high","summary":"auto"}, "include":["reasoning.encrypted_content"],
                "store":false, "stream":false, "prompt_cache_key":held.meta["session_id"]
            })
    );
    assert!(
        held.transport.len() == 1
            && end.transport.len() == 2
            && end.transport.starts_with(&held.transport)
    );
    // The trace uses a digest of the whole JSON response in addition to the
    // nullable usage projection. Bind both, including omission rather than null.
    let digest = |v: &Value| crate::session::hex(&Sha256::digest(serde_json::to_vec(v).unwrap()));
    let request = &held.transport[0];
    assert!(request["key"] == "input" && request["keep"] == 0 && request["items"] == 1);
    assert!(request["add"] == json!([digest(&packet["input"][0])]));
    let response = &end.transport[1];
    assert!(
        response["response"] == digest(reply) && response["output"] == json!([digest(&message(1))])
    );
    assert!(
        response["kind"] == "response"
            && response["ok"] == true
            && response["n"] == 1
            && response.get("usage") == Some(&reply["usage"])
    );
    assert!(at(Received).state.as_ref().unwrap().transport == end.transport);
    assert!(
        held.items.len() == 1
            && settled.items.starts_with(&held.items)
            && settled.items.len() == 2
            && wire_items(settled)[1] == message(1)
    );
    let log = &settled.journal;
    assert!(log.iter().map(|e| e["type"].as_str().unwrap()).eq([
        "session",
        "user",
        "model_call",
        "assistant",
        "usage"
    ]));
    assert!(
        held.journal == log[..3]
            && log[1]["recall_text"] == "/goal --budget 100 verify the ledger"
            && log[1]["text"] == packet["input"][0]["content"][0]["text"]
    );
    assert!(log[2]["turn"] == 1 && log[3]["text"] == "section 1 checked");
    let mut tail = end.journal.strip_prefix(log.as_slice()).unwrap().iter();
    if let Some(report) = &trace.report {
        let g = tail.next().unwrap();
        assert!(
            g["type"] == "sigil_graph"
                && g["revision"] == crate::program::FULL_REVISION
                && g["exit"] == report["exit"]
        );
    }
    let result = tail.next().unwrap();
    assert!(tail.next().is_none() && result["type"] == "result" && result["session"] == end.record);
    let status = match result["status"].as_str().unwrap() {
        "done" => 1,
        "interrupted" => 2,
        "error" => 3,
        "stopped_max_cost" => 4,
        _ => panic!("unexpected turn status"),
    };
    let m = &end.meta;
    if measured {
        assert!(
            status == 3
                && result["summary"] == "Cannot enforce a cost limit without pricing and usage"
        );
        assert!(
            decision_status(settled) == 1 && decision_status(end) == 4 && m["status"] == "error"
        );
    } else {
        assert!(status == 1 && result["summary"] == "section 1 checked");
        assert!(
            decision_status(settled) == 5 && decision_status(end) == 5 && m["status"] == "idle"
        );
    }
    let (owner, stamp) = evidence_ledger(&trace, held, settled, end, measured);
    let usage = &log[4];
    let goal = &settled.meta["thread_goal"];
    let count = |point| events.iter().filter(|e| e.point == point).count() as u64;
    let bit = |v: &Value| u64::from(v.as_bool().unwrap());
    let mut row = vec![
        graph.into(),
        case,
        kind,
        quote.into(),
        bit(&usage["cache_measured"]),
        bit(&usage["usage_complete"]),
        bit(&usage["cost_known"]),
        bit(&m["cost_known"]),
        (m["cost_usd"].as_f64().unwrap() * 1_000_000.).round() as u64,
        usage["input_tokens"].as_u64().unwrap(),
        usage["cached_tokens"].as_u64().unwrap(),
        usage["cache_write_tokens"].as_u64().unwrap(),
        usage["output_tokens"].as_u64().unwrap(),
        bit(&goal["estimated"]),
        goal["tokens_used"].as_u64().unwrap(),
        decision_status(settled),
    ];
    row.extend(path);
    row.extend([
        count(Begin),
        events
            .iter()
            .filter(|e| e.point == Running && e.site == site("Coder", "ask"))
            .count() as u64,
        count(Send),
        count(Peer),
        end.count("model_call"),
        end.count("usage"),
        end.count("goal_continuation"),
        status,
        decision_status(end),
        owner.into(),
        stamp.into(),
    ]);
    row
}

fn evidence_ledger(
    trace: &Trace,
    held: &State,
    settled: &State,
    end: &State,
    measured: bool,
) -> (bool, bool) {
    let usage = &settled.journal[4];
    assert!(usage["request"] == 1 && usage["turn"] == 1 && usage["kind"] == "model_call");
    assert!(usage["cache_measured"] == measured && usage["usage_complete"] == measured);
    assert!(
        usage.get("purpose").is_none()
            && usage["request_model"] == "local"
            && usage["model"] == "local"
    );
    assert!(
        usage["cost_known"] == false
            && usage.get("cost_usd") == Some(&Value::Null)
            && usage.get("provider_cost_usd").is_none()
    );
    let id = &usage["billing_id"];
    assert!(
        !uuid::Uuid::parse_str(id.as_str().unwrap())
            .unwrap()
            .is_nil()
    );
    let m = &end.meta;
    assert!(m["cost_known"] == false && m["cost_usd"] == 0.0 && m["cost_limit_extra_usd"] == 0.0);
    assert!(
        m["model_calls"] == 1
            && m["turn"] == 1
            && m["economics"]["calls"] == 1
            && m["usage_complete"] == measured
    );
    assert!(m["tool_calls"] == 0 && m["bash_calls"] == 0);
    assert!(m["economics_scope"] == json!(["openai-responses", "local"]));
    let ledger = &m["economics"];
    assert!(
        ledger["input"] == m["input_tokens"]
            && ledger["read"] == m["cached_tokens"]
            && ledger["summary_calls"] == 0
    );
    assert!(ledger.get("missing") == Some(&if measured { json!(0) } else { Value::Null }));
    for (k, n) in [
        ("input_tokens", 100),
        ("cached_tokens", 80),
        ("cache_write_tokens", 5),
        ("output_tokens", 7),
    ] {
        assert!(usage[k] == if measured { n } else { 0 });
        assert!(m[k] == usage[k]);
    }
    let meter = &end.journal.last().unwrap()["usage"];
    for k in [
        "model_calls",
        "turn",
        "input_tokens",
        "cached_tokens",
        "cache_write_tokens",
        "output_tokens",
        "usage_complete",
        "cost_known",
        "cost_usd",
        "cost_limit_extra_usd",
        "economics",
        "economics_checksum",
        "economics_scope",
    ] {
        assert!(
            !m[k].is_null() && m[k] == settled.meta[k] && meter[k] == m[k],
            "meter mismatch: {k}"
        );
    }
    let samples = trace.admission.as_ref().unwrap();
    let owner = trace
        .events
        .iter()
        .filter_map(|e| e.state.as_ref())
        .chain(samples.iter().map(|a| &a.state))
        .all(|s| {
            s.dir == end.dir
                && s.directory == end.directory
                && s.record == end.record
                && s.cwd == end.cwd
                && s.provider == end.provider
                && s.meta["economics_scope"] == m["economics_scope"]
        });
    // Bind the one submitted prefix to the real issue and held POST. Cost
    // samples at tick zero may precede Submit; do not infer a prompt there.
    for a in samples {
        let s = &a.state;
        match a.stage {
            Stage::Submit | Stage::Request => {
                let len = if a.stage == Stage::Submit { 2 } else { 3 };
                assert!(a.active && s.items == held.items && s.journal == held.journal[..len]);
                assert!(s.meta["generation"] == held.meta["generation"]);
            }
            Stage::Cost if a.tick == 0 => {
                assert!(s.items.is_empty() && s.journal == held.journal[..1]);
            }
            Stage::Cost | Stage::Settlement => {
                let s0 = if a.state.count("usage") == 0 {
                    held
                } else {
                    settled
                };
                assert!(s.items == s0.items && s.meta["generation"] == s0.meta["generation"]);
                assert!(s.meta["last_billing_id"] == s0.meta["last_billing_id"]);
                assert!(s.meta["economics_checksum"] == s0.meta["economics_checksum"]);
                if a.state.count("usage") != 0 {
                    assert!(
                        s.journal == settled.journal
                            && decision_status(s) == decision_status(settled)
                    );
                }
            }
            Stage::Attempt => unreachable!(),
        }
    }
    let base = held.meta["generation"].as_u64().unwrap();
    let mut posted = false;
    let mut stamp = true;
    for e in &trace.events {
        let Some(s) = &e.state else { continue };
        posted |= e.point == Settled;
        let goal = &s.meta["thread_goal"];
        assert!(goal["objective"] == "verify the ledger" && goal["token_budget"] == 100);
        assert!(s.meta["generation"] == base + u64::from(posted));
        assert!(s.meta["turn"] == u64::from(posted));
        assert!(
            s.count("usage") == u64::from(posted) && s.meta["model_calls"] == u64::from(posted)
        );
        assert!(
            goal["tokens_used"] == 27 * u64::from(posted && measured)
                && goal["estimated"] == (posted && !measured)
        );
        if posted {
            assert!(
                s.items == settled.items
                    && s.journal.starts_with(&settled.journal)
                    && s.transport == end.transport
            );
            assert!(s.meta["economics_checksum"] == m["economics_checksum"]);
            if e.point != DispatchExit {
                assert!(
                    s.journal == settled.journal
                        && s.meta["thread_goal"] == settled.meta["thread_goal"]
                );
            }
            stamp &= s.meta["last_billing_id"] == *id;
        } else {
            let len = match e.point {
                Open | Begin => 2,
                Prepared | Send | Peer | Received => 3,
                _ => panic!("unexpected pre-settlement snapshot"),
            };
            assert!(s.items == held.items && s.journal == held.journal[..len]);
            if !matches!(e.point, Peer | Received) {
                assert!(s.transport.is_empty());
            }
            assert!(
                s.meta["last_billing_id"].is_null()
                    && s.meta["cost_known"] == true
                    && decision_status(s) == 1
            );
        }
    }
    assert!(owner && posted && stamp);
    (owner, stamp)
}
