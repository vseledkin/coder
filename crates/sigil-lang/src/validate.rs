//! Resolve closed node contracts, producer paths and guard coverage.

// Rust guideline compliant 2026-08-12

use super::{Agent, Edge, Expr, Guard, Port, Program, Result, Span, Target};
use std::collections::{BTreeMap, BTreeSet};

type Types = BTreeMap<String, String>;
#[derive(Default)]
struct Contract {
    inputs: Types,
    outcomes: BTreeMap<String, Types>,
}

// The registry is trusted, unlike .sgl files. Keep output fields local to
// each outcome: e.g. exhausted turns never produce a current turn handle.
fn fields(spec: &str) -> Types {
    spec.split_whitespace()
        .map(|f| f.split_once(':').expect("typed registry port"))
        .map(|(k, v)| (k.into(), v.into()))
        .collect()
}
fn native(kind: &str) -> Option<Contract> {
    let (args, exits) = match kind {
        "Identity" => ("value:T", "done value:T"),
        "OpenSession" => ("task:Text", "ready session:Session"),
        "BeginTurn" => ("session:Session limit:Nat", "ready current:Turn|exhausted"),
        "Prepare" => ("turn:Turn policy:Policy", "ready view:Context"),
        "Ask" => ("role:Role context:Context", "replied reply:Reply"),
        "ClassifyText" => (
            "turn:Turn reply:Reply",
            "cutoff result:Classified|empty result:Classified|final result:Classified",
        ),
        "FinishTurn" => (
            "turn:Turn result:Classified",
            "more|empty consecutive_empty:Nat|final answer:Answer",
        ),
        "PrepareEdit" | "DrainSteering" | "BeforeRequest" => ("turn:Turn", "ready"),
        "CheckCost" => ("session:Session", "allowed"),
        "AutomaticGate" => (
            "turn:Turn policy:Policy",
            "skip|probe trigger:CompactionTrigger",
        ),
        "ProjectionGuard" => ("view:Context policy:Policy", "ready|tooLarge"),
        "SendAttempt" => (
            "turn:Turn view:Context tools:ToolSet",
            "returned attempt:Attempt|badReasoning attempt:Attempt",
        ),
        "RepairReasoning" => ("turn:Turn attempt:Attempt", "repaired|unresolved"),
        "DrainContinuations" => ("turn:Turn attempt:Attempt", "drained"),
        "DecodeBatch" => (
            "turn:Turn attempt:Attempt",
            "refusal receipt:Receipt|unusable receipt:Receipt|badImage rejection:Rejection|badInput rejection:Rejection|overflow|valid reply:Reply",
        ),
        "RecordRefusal" | "AccountUnusable" => ("turn:Turn receipt:Receipt", "recorded"),
        "RepairImage" => ("turn:Turn rejection:Rejection", "repaired|rejected"),
        "RestoreAccepted" => ("turn:Turn rejection:Rejection", "restored|rejected"),
        "OverflowGate" => (
            "turn:Turn policy:Policy",
            "pinned|repeat|recover trigger:CompactionTrigger",
        ),
        "RecoveryResult" => ("turn:Turn report:CompactionReport", "unchanged|replaced"),
        "AcceptReply" => ("turn:Turn reply:Reply view:Context", "ready reply:Reply"),
        "Classify" => (
            "turn:Turn reply:Reply",
            "recall result:Classified request:RecallRequest|tools result:Classified calls:Calls|cutoff result:Classified|empty result:Classified|final result:Classified",
        ),
        "Restore" => ("turn:Turn request:RecallRequest", "restored"),
        "ReserveBatch" => ("turn:Turn calls:Calls", "durable"),
        "PerformOrdered" => ("turn:Turn calls:Calls", "completed"),
        "FinishView" => ("turn:Turn view:Context", "ready"),
        "DeliverNext" => ("session:Session", "delivered|done"),
        "MeasureContext" => (
            "session:Session trigger:CompactionTrigger",
            "fits report:CompactionReport|required result:Measurement",
        ),
        "PlanSummary" => (
            "session:Session measurement:Measurement",
            "noCut report:CompactionReport|ready batch:Batch",
        ),
        "PreflightBatch" => ("batch:Batch", "pending|clear"),
        "NextChunk" => ("batch:Batch", "available part:Part|complete"),
        "AdmitSummary" => ("part:Part", "failed|ready request:Request"),
        "SummarizePart" => ("request:Request", "returned attempt:Attempt"),
        "SettleSummary" => ("part:Part attempt:Attempt", "failed|reported reply:Reply"),
        "AppendSummary" => ("batch:Batch reply:Reply", "invalid|valid"),
        "ValidateReplacement" => (
            "session:Session batch:Batch",
            "invalid|ready candidate:Candidate",
        ),
        "ArchiveAndReplace" => (
            "session:Session candidate:Candidate",
            "failed|saved report:CompactionReport",
        ),
        "HandleSummaryFailure" => (
            "session:Session batch:Batch",
            "unchanged report:CompactionReport|propagate",
        ),
        _ => return None,
    };
    let outcomes = exits
        .split('|')
        .map(|part| {
            let (name, ports) = part.split_once(' ').unwrap_or((part, ""));
            (name.into(), fields(ports))
        })
        .collect();
    Some(Contract {
        inputs: fields(args),
        outcomes,
    })
}

fn acyclic<'a>(
    p: &'a Program,
    name: &'a str,
    visiting: &mut BTreeSet<&'a str>,
    done: &mut BTreeSet<&'a str>,
) -> Result<()> {
    if done.contains(name) {
        return Ok(());
    }
    let a = &p.agents[name];
    if !visiting.insert(name) {
        return Err(a.span.error("SG204", "recursive agent definition"));
    }
    for n in a.nodes.values() {
        if p.agents.contains_key(&n.kind) {
            acyclic(p, &n.kind, visiting, done)?;
        }
    }
    visiting.remove(name);
    done.insert(name);
    Ok(())
}

pub(super) fn check(p: &Program) -> Result<()> {
    // Interface bounds also limit expansion when a child is reused or a
    // program copies one input to many output fields.
    for a in p.agents.values() {
        if a.inputs.len() > 64 || a.outputs.len() > 64 {
            return Err(a.span.error("SG001", "at most 64 ports per interface"));
        }
        for ty in a.inputs.values().chain(a.outputs.values()) {
            match ty.as_str() {
                "Text" | "Bool" | "Nat" | "Role" | "Policy" | "ToolSet" | "Session" | "Turn"
                | "Context" | "Reply" | "Classified" | "Answer" | "Calls" | "RecallRequest"
                | "CompactionTrigger" | "CompactionReport" | "Measurement" | "Attempt"
                | "Receipt" | "Rejection" | "Batch" | "Part" | "Request" | "Candidate" => {}
                "Document" | "Findings" | "Packet" | "Report" => {
                    return Err(a.span.error("SG302", "Teams schemas are unsupported"));
                }
                name if name.contains('<') => {
                    return Err(a.span.error("SG302", "generic schemas are unsupported"));
                }
                _ => return Err(a.span.error("SG102", "unknown interface schema")),
            }
        }
        if a.needs
            .keys()
            .any(|k| !matches!(k.as_str(), "model" | "workspace.shell"))
        {
            return Err(a.span.error("SG301", "unknown capability"));
        }
    }
    let mut done = BTreeSet::new();
    for (name, a) in &p.agents {
        if native(name).is_some() {
            return Err(a.span.error("SG101", "agent shadows a primitive"));
        }
        acyclic(p, name, &mut BTreeSet::new(), &mut done)?;
    }
    for a in p.agents.values() {
        check_agent(p, a)?;
    }
    Ok(())
}

fn contract(p: &Program, a: &Agent, n: &super::Node) -> Result<Contract> {
    let required = |cap: &str| a.needs.get(cap) == Some(&false);
    if let Some(child) = p.agents.get(&n.kind) {
        if child
            .needs
            .iter()
            .any(|(k, opt)| !required(k) && !(*opt && a.needs.contains_key(k)))
        {
            return Err(n.span.error("SG301", "undeclared child effect"));
        }
        return Ok(Contract {
            inputs: child.inputs.clone(),
            outcomes: BTreeMap::from([("done".into(), child.outputs.clone())]),
        });
    }
    if matches!(n.kind.as_str(), "Ask" | "SendAttempt" | "SummarizePart") && !required("model") {
        return Err(n.span.error("SG301", "model effect not declared"));
    }
    if n.kind == "PerformOrdered" && !a.needs.contains_key("workspace.shell") {
        return Err(n.span.error("SG301", "shell effect not declared"));
    }
    if n.kind == "Ask" && n.bindings.contains_key("schema") {
        return Err(n
            .span
            .error("SG302", "schema-bound inference is unsupported"));
    }
    let mut c = native(&n.kind).ok_or_else(|| n.span.error("SG302", "unsupported node type"))?;
    if n.kind == "Ask" && n.bindings.contains_key("tools") {
        c.inputs.insert("tools".into(), "ToolSet".into());
    }
    Ok(c)
}

fn guard_group(edges: &[&Edge], span: Span) -> Result<()> {
    if edges.is_empty() {
        return Err(span.error("SG202", "unhandled outcome"));
    }
    let mut cuts = BTreeSet::from([0]);
    let mut fallback = false;
    let mut field = None;
    for e in edges {
        match &e.guard {
            Guard::Always if edges.len() == 1 => return Ok(()),
            Guard::Always => return Err(e.span.error("SG201", "bare edge has siblings")),
            Guard::Otherwise if fallback => {
                return Err(e.span.error("SG201", "duplicate fallback"));
            }
            Guard::Otherwise => fallback = true,
            Guard::Range {
                selector,
                lower,
                upper,
            } => {
                if field.is_some_and(|f| f != selector) {
                    return Err(e.span.error("SG201", "mixed guard selectors"));
                }
                field = Some(selector);
                cuts.insert(*lower);
                cuts.extend(upper);
            }
        }
    }
    if field.is_none() {
        return Err(span.error("SG202", "fallback without guard"));
    }
    // Coder.Sigil.covered_iff: the finite endpoint set is exhaustive.
    for x in cuts {
        let count = edges.iter().filter(|e| e.guard.matches(x)).count();
        let mut error = match count {
            0 if !fallback => edges[0].span.error("SG202", "uncovered guard value"),
            0 | 1 => continue,
            _ => edges[0].span.error("SG201", "overlapping guards"),
        };
        error.witness = Some(x);
        return Err(error);
    }
    Ok(())
}

struct Graph<'a> {
    agent: &'a Agent,
    signatures: BTreeMap<&'a str, Contract>,
    incoming: BTreeMap<&'a str, Vec<&'a Edge>>,
}

impl Graph<'_> {
    // Walk backward to the nearest producer on every path. The current edge
    // itself can supply a port to its guard and success bindings, not to the
    // input bindings of the same node. No lookup in a prior loop iteration.
    fn port<'a>(
        &'a self,
        p: &Port,
        site: &str,
        edge: Option<&Edge>,
        span: Span,
    ) -> Result<&'a str> {
        let unknown = || span.error("SG101", "unknown site or port");
        let unavailable = || span.error("SG103", "port unavailable on an incoming path");
        match p.site.as_str() {
            "input" => {
                return self
                    .agent
                    .inputs
                    .get(&p.name)
                    .map(String::as_str)
                    .ok_or_else(unknown);
            }
            "host" => {
                return match p.name.as_str() {
                    "turn_limit" => Ok("Nat"),
                    "context_policy" => Ok("Policy"),
                    "worker" | "writer" => Ok("Role"),
                    "permitted_tools" => Ok("ToolSet"),
                    _ => Err(unknown()),
                };
            }
            _ => {}
        }
        let outputs = &self
            .signatures
            .get(p.site.as_str())
            .ok_or_else(unknown)?
            .outcomes;
        let ty = outputs
            .values()
            .find_map(|o| o.get(&p.name))
            .ok_or_else(unknown)?;
        if site == p.site {
            if edge.is_some_and(|e| outputs[&e.source.name].contains_key(&p.name)) {
                return Ok(ty);
            }
            return Err(unavailable());
        }
        let mut seen = BTreeSet::new();
        let mut work = vec![site];
        while let Some(id) = work.pop() {
            if !seen.insert(id) {
                continue;
            }
            if id == self.agent.start {
                return Err(unavailable());
            }
            for e in &self.incoming[id] {
                if e.source.site == p.site {
                    if !outputs[&e.source.name].contains_key(&p.name) {
                        return Err(unavailable());
                    }
                } else {
                    work.push(&e.source.site);
                }
            }
        }
        Ok(ty)
    }
    fn ty<'a>(
        &'a self,
        value: &Expr,
        site: &str,
        edge: Option<&Edge>,
        span: Span,
    ) -> Result<&'a str> {
        match value {
            Expr::Nat(_) => Ok("Nat"),
            Expr::Text(_) => Ok("Text"),
            Expr::Bool(_) => Ok("Bool"),
            Expr::Port(p) => self.port(p, site, edge, span),
            Expr::Symbol(_) | Expr::Each(_) => Err(span.error("SG302", "unsupported binding")),
        }
    }
    fn check_types(&mut self) -> Result<()> {
        let a = self.agent;
        // Resolve polymorphic identity chains independently of declaration order.
        let mut pending: BTreeSet<_> = a
            .nodes
            .iter()
            .filter(|(_, n)| n.kind == "Identity")
            .map(|(k, _)| k.as_str())
            .collect();
        while !pending.is_empty() {
            let before = pending.len();
            for name in pending.clone() {
                let n = &a.nodes[name];
                let ty = self.ty(&n.bindings["value"], name, None, n.span)?;
                if ty == "T" {
                    continue;
                }
                let ty = ty.to_owned();
                let sig = self.signatures.get_mut(name).expect("registered identity");
                sig.inputs.insert("value".into(), ty.clone());
                sig.outcomes
                    .get_mut("done")
                    .expect("identity outcome")
                    .insert("value".into(), ty);
                pending.remove(name);
            }
            if pending.len() == before {
                return Err(a.span.error("SG103", "cyclic data dependency"));
            }
        }
        for (id, n) in &a.nodes {
            for (key, value) in &n.bindings {
                if self.ty(value, id, None, n.span)? != self.signatures[id.as_str()].inputs[key] {
                    return Err(n.span.error("SG102", "input type mismatch"));
                }
            }
        }
        for e in &a.edges {
            if let Guard::Range { selector, .. } = &e.guard
                && self.port(selector, &e.source.site, Some(e), e.span)? != "Nat"
            {
                return Err(e.span.error("SG102", "guard must read a Nat"));
            }
            if let Target::Success(args) = &e.target {
                if args.keys().ne(a.outputs.keys()) {
                    return Err(e.span.error("SG102", "exit bindings must match outputs"));
                }
                for (key, value) in args {
                    if self.ty(value, &e.source.site, Some(e), e.span)? != a.outputs[key] {
                        return Err(e.span.error("SG102", "output type mismatch"));
                    }
                }
            }
        }
        Ok(())
    }
}

impl Program {
    /// Resolve input types for each site of a checked agent, including
    /// polymorphic identities. This optional view does not change graph JSON.
    pub fn binding_types(&self, agent: &str) -> Option<BTreeMap<&str, BTreeMap<String, String>>> {
        let checked = check_agent(self, self.agents.get(agent)?).ok()?;
        Some(
            checked
                .signatures
                .into_iter()
                .map(|(site, contract)| (site, contract.inputs))
                .collect(),
        )
    }
}

fn check_agent<'a>(p: &Program, a: &'a Agent) -> Result<Graph<'a>> {
    let mut g = Graph {
        agent: a,
        signatures: BTreeMap::new(),
        incoming: BTreeMap::new(),
    };
    if !a.nodes.contains_key(&a.start) {
        return Err(a.span.error("SG101", "missing start site"));
    }
    for (id, n) in &a.nodes {
        let sig = contract(p, a, n)?;
        if sig.inputs.keys().ne(n.bindings.keys()) {
            return Err(n.span.error("SG102", "wrong or missing node binding"));
        }
        g.signatures.insert(id, sig);
        g.incoming.insert(id, vec![]);
    }
    let mut exits = BTreeSet::new();
    let mut reached = BTreeSet::from([a.start.as_str()]);
    let mut success = false;
    let mut groups = BTreeMap::<(&str, &str), Vec<&Edge>>::new();
    for e in &a.edges {
        let id = e.source.site.as_str();
        let label = e.source.name.as_str();
        if !g
            .signatures
            .get(id)
            .is_some_and(|s| s.outcomes.contains_key(label))
        {
            return Err(e.span.error("SG101", "unknown source or outcome"));
        }
        groups.entry((id, label)).or_default().push(e);
        match &e.target {
            Target::Site(t) => g
                .incoming
                .get_mut(t.as_str())
                .ok_or_else(|| e.span.error("SG101", "unknown target"))?
                .push(e),
            t => {
                exits.insert(id);
                success |= matches!(t, Target::Success(_));
            }
        }
    }
    for (id, sig) in &g.signatures {
        for outcome in sig.outcomes.keys() {
            guard_group(
                groups
                    .get(&(id, outcome.as_str()))
                    .map_or(&[], Vec::as_slice),
                a.nodes[*id].span,
            )?;
        }
    }
    for _ in 0..a.nodes.len() {
        let before = (reached.len(), exits.len());
        for e in &a.edges {
            if let Target::Site(t) = &e.target {
                if reached.contains(e.source.site.as_str()) {
                    reached.insert(t);
                }
                if exits.contains(t.as_str()) {
                    exits.insert(&e.source.site);
                }
            }
        }
        if before == (reached.len(), exits.len()) {
            break;
        }
    }
    if !success || reached.len() != a.nodes.len() || exits.len() != a.nodes.len() {
        return Err(a.span.error(
            "SG203",
            "unreachable node, missing success or closed component",
        ));
    }
    g.check_types()?;
    Ok(g)
}
