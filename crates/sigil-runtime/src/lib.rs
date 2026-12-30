//! Deterministic, synchronous execution of the offline Sigil profile.
//!
//! Default execution is scripted. The opt-in text adapter is supplied by
//! the caller; this crate opens no files, connections or processes.

// Rust guideline compliant 2026-08-12

mod full;
mod summary;
pub mod text;

#[cfg(test)]
mod tests;

use text::{Action, Observation, ToolGrant, VisitPhase};

use serde::{
    Deserialize, Serialize,
    de::{self, MapAccess, Visitor},
};
use sigil_lang::{Agent, Bindings, Expr, Guard, Port, Program, Target};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
    panic::{AssertUnwindSafe, catch_unwind},
    rc::Rc,
};

// Every visit stays in memory for the report, so this bounds a run's trace:
// about 512 MiB of 64-byte records on 64-bit hosts, before vector growth.
// Records are allocated as visits happen. `text::MAX_TURNS` depends on it.
const MAX_VISITS: usize = 8 * 1024 * 1024;

/// Entry data cannot deserialize a host handle.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(untagged)]
enum Scalar {
    Text(String),
    Nat(u64),
    Bool(bool),
}

/// A flat object of distinct named scalar inputs.
#[derive(Debug)]
pub struct Inputs(BTreeMap<String, Scalar>);

impl<'de> Deserialize<'de> for Inputs {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct Fields;
        impl<'de> Visitor<'de> for Fields {
            type Value = Inputs;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("distinct named scalar inputs")
            }
            fn visit_map<M: MapAccess<'de>>(self, mut map: M) -> Result<Inputs, M::Error> {
                let mut fields = BTreeMap::new();
                while let Some((k, v)) = map.next_entry()? {
                    if fields.insert(k, v).is_some() {
                        return Err(de::Error::custom("duplicate input"));
                    }
                }
                Ok(Inputs(fields))
            }
        }
        d.deserialize_map(Fields)
    }
}

/// Explicit input selection for a single entry point.
#[derive(Debug)]
pub enum Input {
    Prompt(String),
    Fields(Inputs),
}

#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(rename_all = "lowercase")]
enum Reply {
    Empty,
    Cutoff,
    Answer,
    #[serde(skip)]
    Recall,
    #[serde(skip)]
    Tools,
}

#[derive(Clone, Copy, Debug, Default, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
enum Profile {
    #[default]
    Core,
    Full,
}

/// Synthetic host configuration; grants never authorize real effects.
#[derive(Debug, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct Script {
    profile: Profile,
    grants: Vec<String>,
    replies: Vec<Reply>,
    turn_limit: u64,
    activation_limit: usize,
    summary: Option<summary::Probe>,
}
impl Default for Script {
    fn default() -> Self {
        // The offline fixture contract defaults to 100 visits and no inference.
        Self {
            profile: Profile::Core,
            grants: vec![],
            replies: vec![],
            turn_limit: 0,
            activation_limit: 100,
            summary: None,
        }
    }
}

/// One admitted visit, identified by a one-based serial within this run.
#[derive(Debug, Serialize)]
struct Visit<'a> {
    id: usize,
    // Zero for the root; otherwise the global serial of the calling visit.
    frame: usize,
    agent: &'a str,
    site: &'a str,
    outcome: &'static str,
}

/// Terminal observation; only a successful exit has bound output fields.
#[derive(Debug, Serialize)]
pub struct Report<'a> {
    exit: &'a str,
    calls: usize,
    visits: Vec<Visit<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    summary: Option<summary::Counts>,
    #[serde(skip_serializing_if = "Option::is_none")]
    output: Option<BTreeMap<String, Scalar>>,
}
impl Report<'_> {
    /// Terminal outcome label, independent of the process exit code.
    pub fn exit(&self) -> &str {
        self.exit
    }
    /// Whether the graph took a successful exit.
    pub fn succeeded(&self) -> bool {
        self.output.is_some()
    }
}

#[derive(Clone)]
enum Value {
    Scalar(Rc<Scalar>),
    Session(usize),
    Summary(u64, summary::Handle),
    Policy,
    Role,
    ToolSet,
    Turn(u64),
    View(u64, usize),
    MainAttempt(u64, usize, Option<Reply>),
    Rejection(u64, usize),
    Receipt(u64),
    Reply(u64, Reply),
    Classified(u64, Reply),
    Calls(u64),
    Recall(u64),
    Answer(u64, Rc<String>),
}
impl Value {
    fn nat(&self) -> Step<u64> {
        if let Self::Scalar(x) = self
            && let Scalar::Nat(n) = **x
        {
            return Ok(n);
        }
        Err("SG102")
    }
}
type Step<T> = Result<T, &'static str>;
type Fields<'a> = BTreeMap<&'a str, Value>;

#[derive(Clone, Copy)]
struct Grants {
    model: bool,
    tools: ToolGrant,
}

struct Host<'h> {
    adapter: Option<&'h mut dyn text::Adapter>,
    script: Script,
    turns: u64,
    // Bound selected at BeginTurn, independent of provider continuations.
    turn_limit: u64,
    pending_delivery: Option<usize>,
    // A graph may retain an answer port after delivering new user input.
    delivered_through: u64,
    active: Option<usize>,
    pending_view: Option<u64>,
    views: usize,
    // Each opened session owns its blank streak. Turn IDs and the reply
    // cursor are run-global, even when a graph opens another session.
    blanks: Vec<u64>,
    batch: summary::Batch,
    calls: usize,
}
impl Host<'_> {
    fn notify(&mut self, op: Action<'_>) -> Step<()> {
        if let Some(host) = self.adapter.as_deref_mut()
            && !matches!(host.perform(op)?, Observation::Ready)
        {
            return Err("UnexpectedObservation");
        }
        Ok(())
    }

    fn ask(&mut self, view: &Value, granted: bool) -> Step<Value> {
        if !granted {
            return Err("SG301");
        }
        if !matches!(view,Value::View(t,id) if *id==self.views && self.active.is_some() && *t==self.turns)
        {
            return Err("SG103");
        }
        let reply = self
            .script
            .replies
            .get(self.calls)
            .ok_or("ScriptExhausted")?;
        self.calls += 1;
        Ok(Value::Reply(self.turns, *reply))
    }
    fn primitive(
        &mut self,
        kind: &str,
        args: Fields<'_>,
        grants: Grants,
    ) -> Step<(&'static str, Fields<'static>)> {
        // Finalization is the only turn-bound operation permitted after
        // settlement. Consume its token without reactivating the turn.
        if kind == "FinishView" {
            if !matches!((&args["turn"],&args["view"]), (Value::Turn(t),Value::View(v,id)) if *id==self.views && t==v && self.pending_view==Some(*t))
            {
                return Err("SG103");
            }
            self.notify(Action::FinishView)?;
            self.pending_view = None;
            return Ok(("ready", Fields::new()));
        }
        if let Some(turn) = args.get("turn")
            && !matches!(turn,Value::Turn(t) if self.active.is_some() && *t==self.turns)
        {
            return Err("SG103");
        }
        let mut out = Fields::new();
        let outcome = match kind {
            "Identity" => {
                out.insert("value", args["value"].clone());
                "done"
            }
            "OpenSession" => {
                let Value::Scalar(task) = &args["task"] else {
                    return Err("SG102");
                };
                let Scalar::Text(prompt) = task.as_ref() else {
                    return Err("SG102");
                };
                self.notify(Action::Open(prompt))?;
                out.insert("session", Value::Session(self.blanks.len()));
                self.blanks.push(0);
                "ready"
            }
            "BeginTurn" => {
                if self.active.is_some() {
                    return Err("UnsettledTurn");
                }
                // Even an exhausted attempt revokes the prior answer's delivery permission.
                self.pending_delivery = None;
                let limit = args["limit"].nat()?.min(self.script.turn_limit);
                if self.turns >= limit {
                    "exhausted"
                } else {
                    self.notify(Action::Begin)?;
                    self.pending_view = None;
                    self.turn_limit = limit;
                    self.turns += 1;
                    let Value::Session(id) = args["session"] else {
                        return Err("SG103");
                    };
                    self.active = Some(id);
                    out.insert("current", Value::Turn(self.turns));
                    "ready"
                }
            }
            "Prepare" => {
                self.notify(Action::Prepare)?;
                self.views += 1;
                out.insert("view", Value::View(self.turns, self.views));
                "ready"
            }
            "Ask" => {
                out.insert("reply", self.ask(&args["context"], grants.model)?);
                "replied"
            }
            "ClassifyText" | "Classify" => {
                let Value::Reply(t, r) = args["reply"] else {
                    return Err("SG102");
                };
                if t != self.turns {
                    return Err("SG103");
                }
                out.insert("result", Value::Classified(t, r));
                match r {
                    Reply::Recall if kind == "Classify" => {
                        out.insert("request", Value::Recall(t));
                        "recall"
                    }
                    Reply::Recall => return Err("SG302"),
                    Reply::Tools if kind == "Classify" && grants.tools != ToolGrant::Denied => {
                        out.insert("calls", Value::Calls(t));
                        "tools"
                    }
                    Reply::Tools => return Err("SG301"),
                    Reply::Empty => "empty",
                    Reply::Cutoff => "cutoff",
                    Reply::Answer => "final",
                }
            }
            "FinishTurn" => {
                let Value::Classified(t, r) = args["result"] else {
                    return Err("SG102");
                };
                if t != self.turns {
                    return Err("SG103");
                }
                // A goal status tool still follows Reserve → Perform → Finish.
                // Only a host with an explicit goal grant can end the run here.
                let mut r = r;
                let answer = if let Some(host) = self.adapter.as_deref_mut() {
                    match (r, host.perform(Action::Finish)?) {
                        (
                            Reply::Tools | Reply::Cutoff | Reply::Empty,
                            Observation::GoalStopped(text),
                        ) if grants.tools.has_goal() => {
                            r = Reply::Answer;
                            Some(text)
                        }
                        (Reply::Answer, Observation::Answer(text)) => Some(text),
                        (
                            Reply::Cutoff | Reply::Recall | Reply::Tools | Reply::Empty,
                            Observation::Ready,
                        ) => None,
                        _ => return Err("UnexpectedObservation"),
                    }
                } else {
                    None
                };
                let session = self.active.take().ok_or("SG103")?;
                self.pending_view = (!matches!(r, Reply::Empty)).then_some(t);
                self.pending_delivery = matches!(r, Reply::Answer).then_some(session);
                let blanks = &mut self.blanks[session];
                *blanks = if matches!(r, Reply::Recall) {
                    *blanks
                } else if matches!(r, Reply::Empty) {
                    *blanks + 1
                } else {
                    0
                };
                match r {
                    Reply::Empty => {
                        out.insert(
                            "consecutive_empty",
                            Value::Scalar(Rc::new(Scalar::Nat(*blanks))),
                        );
                        "empty"
                    }
                    Reply::Cutoff | Reply::Recall | Reply::Tools => "more",
                    Reply::Answer => {
                        out.insert(
                            "answer",
                            Value::Answer(t, Rc::new(answer.unwrap_or_else(|| "answer".into()))),
                        );
                        "final"
                    }
                }
            }
            _ if summary::supports(kind) => {
                return self.summary_step(kind, args, grants.model);
            }
            _ if self.script.profile == Profile::Full && full::supports(kind) => {
                return self.full_step(kind, args, grants);
            }
            _ => return Err("SG302"),
        };
        Ok((outcome, out))
    }
}

// Per-invocation store. Publishing replaces the entire previous visit,
// never individual fields. Static checks require a producer on every path.
#[derive(Default)]
struct Frame<'a>(BTreeMap<&'a str, Fields<'a>>);
impl<'a> Frame<'a> {
    fn read(&self, p: &Port) -> Step<&Value> {
        self.0
            .get(p.site.as_str())
            .and_then(|row| row.get(p.name.as_str()))
            .ok_or("SG103")
    }
    fn bind(&self, args: &'a Bindings) -> Step<Fields<'a>> {
        args.iter()
            .map(|(k, v)| {
                let value = match v {
                    Expr::Port(p) => self.read(p)?.clone(),
                    Expr::Text(t) => Value::Scalar(Rc::new(Scalar::Text(t.clone()))),
                    Expr::Nat(n) => Value::Scalar(Rc::new(Scalar::Nat(*n))),
                    Expr::Bool(b) => Value::Scalar(Rc::new(Scalar::Bool(*b))),
                    _ => return Err("SG302"),
                };
                Ok((k.as_str(), value))
            })
            .collect()
    }
    fn route(&self, a: &'a Agent, site: &str, outcome: &str) -> Step<&'a Target> {
        let mut fallback = None;
        for e in &a.edges {
            if e.source.site != site || e.source.name != outcome {
                continue;
            }
            match &e.guard {
                Guard::Otherwise => fallback = Some(&e.target),
                Guard::Always => return Ok(&e.target),
                Guard::Range { selector, .. }
                    if e.guard.matches(self.read(selector)?.nat()?.into()) =>
                {
                    return Ok(&e.target);
                }
                _ => {}
            }
        }
        fallback.ok_or("SG202")
    }
}

fn inputs(a: &Agent, input: Input) -> Step<Fields<'_>> {
    let mut values = match input {
        Input::Fields(x) => x.0,
        Input::Prompt(s) if a.inputs.len() == 1 => BTreeMap::from([(
            a.inputs.first_key_value().ok_or("SG102")?.0.clone(),
            Scalar::Text(s),
        )]),
        _ => return Err("SG102"),
    };
    if values.len() != a.inputs.len() {
        return Err("SG102");
    }
    a.inputs
        .iter()
        .map(|(k, ty)| {
            let x = values.remove(k).ok_or("SG102")?;
            if !matches!(
                (ty.as_str(), &x),
                ("Nat", Scalar::Nat(_)) | ("Text", Scalar::Text(_)) | ("Bool", Scalar::Bool(_))
            ) {
                return Err("SG102");
            }
            Ok((k.as_str(), Value::Scalar(Rc::new(x))))
        })
        .collect()
}

// Check the whole reachable definition DAG before allocating any visits.
// A shared child may have exponentially many paths but is checked only once.
fn preflight(program: &Program, entry: &str, script: &Script) -> Step<()> {
    let mut pending = vec![entry];
    let mut checked = BTreeSet::new();
    while let Some(name) = pending.pop() {
        if !checked.insert(name) {
            continue;
        }
        for node in program.agents()[name].nodes.values() {
            if program.agents().contains_key(&node.kind) {
                pending.push(&node.kind);
                continue;
            }
            let kind = node.kind.as_str();
            if matches!(
                kind,
                "Identity"
                    | "OpenSession"
                    | "BeginTurn"
                    | "Prepare"
                    | "ClassifyText"
                    | "FinishTurn"
            ) || (kind == "Ask" && !node.bindings.contains_key("tools"))
                || (script.summary.is_some() && summary::supports(kind))
                || (script.profile == Profile::Full && full::supports(kind))
            {
                continue;
            }
            return Err("SG302");
        }
    }
    Ok(())
}

type VisitObserver<'h> = &'h mut dyn FnMut(&str, &str, usize, usize, VisitPhase);

struct Run<'a, 'h> {
    program: &'a Program,
    #[cfg(test)]
    handles: Option<tests::handles::Trace>,
    host: Host<'h>,
    observer: Option<VisitObserver<'h>>,
    visits: Vec<Visit<'a>>,
}

impl<'a> Run<'a, '_> {
    fn observe(&mut self, id: usize, phase: VisitPhase) {
        let Some(observer) = self.observer.as_deref_mut() else {
            return;
        };
        let visit = &self.visits[id - 1];
        // Only the callback may unwind here, never dispatch or routing.
        if let Err(payload) = catch_unwind(AssertUnwindSafe(|| {
            observer(visit.agent, visit.site, id, visit.frame, phase);
        })) {
            self.observer = None;
            // A custom panic payload can itself panic on drop.
            if let Err(second) = catch_unwind(AssertUnwindSafe(|| drop(payload))) {
                std::mem::forget(second);
            }
        }
    }

    // Calls are synchronous. Static acyclicity and the loader's 64-agent
    // bound limit stack depth; loops consume visits without stack growth.
    fn invoke(
        &mut self,
        name: &'a str,
        frame_id: usize,
        arguments: Fields<'a>,
        parent: Grants,
    ) -> Result<Fields<'a>, &'a str> {
        let agent = &self.program.agents()[name];
        let granted = Grants {
            model: parent.model && agent.needs.contains_key("model"),
            tools: if agent.needs.get("workspace.shell") == Some(&true) {
                parent.tools
            } else {
                ToolGrant::Denied
            },
        };
        if agent
            .needs
            .iter()
            .any(|(k, opt)| !*opt && (k != "model" || !granted.model))
        {
            return Err("SG301");
        }
        let mut frame = Frame::default();
        frame.0.insert("input", arguments);
        frame.0.insert(
            "host",
            Fields::from([
                (
                    "turn_limit",
                    Value::Scalar(Rc::new(Scalar::Nat(self.host.script.turn_limit))),
                ),
                ("context_policy", Value::Policy),
                ("worker", Value::Role),
                ("permitted_tools", Value::ToolSet),
                ("writer", Value::Role),
            ]),
        );
        let mut site = agent.start.as_str();
        loop {
            if self.visits.len() >= self.host.script.activation_limit {
                return Err("ActivationLimit");
            }
            let node = &agent.nodes[site];
            let args = frame.bind(&node.bindings)?;
            let id = self.visits.len() + 1;
            self.visits.push(Visit {
                id,
                agent: name,
                frame: frame_id,
                site,
                outcome: "failed",
            });
            self.observe(id, VisitPhase::Running);
            #[cfg(test)]
            let cut = self
                .handles
                .as_ref()
                .and_then(|trace| trace.before(id, node, &frame, &args, &self.host));
            let result = if self.program.agents().contains_key(&node.kind) {
                self.invoke(&node.kind, id, args, granted)
                    .map(|ports| ("done", ports))
            } else {
                self.host.primitive(&node.kind, args, granted)
            };
            #[cfg(test)]
            if let Some(cut) = cut {
                self.handles
                    .as_mut()
                    .unwrap()
                    .after(cut, &self.host, &result);
            }
            let (outcome, ports) = result.inspect_err(|_| self.observe(id, VisitPhase::Failed))?;
            self.visits[id - 1].outcome = outcome;
            self.observe(id, VisitPhase::Returned);
            frame.0.insert(site, ports);
            match frame.route(agent, site, outcome)? {
                Target::Site(next) => site = next,
                Target::Fail(error) => return Err(error),
                Target::Success(args) => return frame.bind(args),
            }
        }
    }
    fn start(
        &mut self,
        entry: Option<&str>,
        input: Input,
    ) -> Result<BTreeMap<String, Scalar>, &'a str> {
        let agents = self.program.agents();
        let (name, a) = match entry {
            Some(name) => agents.get_key_value(name),
            None if agents.len() == 1 => agents.first_key_value(),
            None => None,
        }
        .ok_or("SG101")?;
        let script = &self.host.script;
        if script.profile == Profile::Full
            && script.summary.as_ref().is_some_and(|s| s.projection_fits)
        {
            // Full cannot avoid a summary by projecting the history.
            return Err("SG102");
        }
        preflight(self.program, name, script)?;
        if a.outputs
            .values()
            .any(|ty| !matches!(ty.as_str(), "Text" | "Bool" | "Nat" | "Answer"))
        {
            return Err("SG302");
        }
        // Bound trace size independently of user-supplied fuel.
        if script.activation_limit > MAX_VISITS {
            return Err("SG102");
        }
        let arguments = inputs(a, input)?;
        let grant = script.grants.as_slice() == ["model"];
        if !grant && !script.grants.is_empty() {
            return Err("SG301");
        }
        let mut out = BTreeMap::new();
        let grants = Grants {
            model: grant,
            tools: self
                .host
                .adapter
                .as_deref()
                .map_or(ToolGrant::Denied, text::Adapter::tool_grant),
        };
        for (k, v) in self.invoke(name, 0, arguments, grants)? {
            let value = match v {
                Value::Scalar(s) => (*s).clone(),
                Value::Answer(t, _) if t <= self.host.delivered_through => return Err("SG103"),
                Value::Answer(_, text) => Scalar::Text((*text).clone()),
                _ => return Err("SG302"),
            };
            out.insert(k.to_owned(), value);
        }
        Ok(out)
    }
}

/// Interpret the named entry, or infer it only for a single-agent file.
/// Admission failures and graph failures are terminal observations, not retries.
pub fn execute<'a>(
    program: &'a Program,
    entry: Option<&str>,
    input: Input,
    script: Script,
) -> Report<'a> {
    with_host(program, script, None, None, |run| run.start(entry, input))
}

/// Run a scripted graph with synchronous visit notifications and no host adapter.
///
/// See [`text::execute_observed`] for the trusted callback contract.
pub fn execute_observed<'a>(
    program: &'a Program,
    entry: Option<&str>,
    input: Input,
    script: Script,
    observer: &mut dyn FnMut(&str, &str, usize, usize, VisitPhase),
) -> Report<'a> {
    with_host(program, script, None, Some(observer), |run| {
        run.start(entry, input)
    })
}

fn with_host<'a, 'h>(
    program: &'a Program,
    mut script: Script,
    adapter: Option<&'h mut dyn text::Adapter>,
    observer: Option<VisitObserver<'h>>,
    start: impl FnOnce(&mut Run<'a, 'h>) -> Result<BTreeMap<String, Scalar>, &'a str>,
) -> Report<'a> {
    if script.profile == Profile::Full {
        // The bounded Full fixture has no projection or automatic threshold
        // crossing unless the host supplies an explicit observation.
        script.summary.get_or_insert_with(summary::Probe::default);
    }
    let mut run = Run {
        program,
        visits: vec![],
        observer,
        #[cfg(test)]
        handles: None,
        host: Host {
            adapter,
            script,
            turns: 0,
            turn_limit: 0,
            pending_delivery: None,
            delivered_through: 0,
            active: None,
            pending_view: None,
            views: 0,
            blanks: vec![],
            calls: 0,
            batch: summary::Batch::default(),
        },
    };
    let result = start(&mut run);
    Report {
        exit: result.as_ref().err().copied().unwrap_or("success"),
        calls: run.host.calls,
        visits: run.visits,
        summary: run.host.script.summary.map(|_| run.host.batch.counts),
        output: result.ok(),
    }
}
