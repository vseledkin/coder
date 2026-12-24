//! Lay out validated Sigil graphs without using dynamic visit order.

// Rust guideline compliant 2026-08-12

use eframe::egui::{Pos2, pos2};
use sha2::{Digest, Sha256};
use sigil_lang::{Expr, Guard, Program, Target};
use std::collections::{BTreeMap, VecDeque};

#[derive(Debug)]
pub(crate) struct Binding {
    pub input: String,
    pub ty: String,
    pub source: String,
    pub port: String,
}

#[derive(Debug)]
pub(crate) struct Site {
    pub name: String,
    pub kind: String,
    pub pos: Pos2,
    pub child: Option<String>,
    pub line: Option<usize>,
    pub exit: bool,
    pub inputs: Vec<Binding>,
    pub routes: Vec<usize>,
}

#[derive(Debug)]
pub(crate) struct Link {
    pub from: usize,
    pub to: usize,
    pub label: String,
    pub data: bool,
}

#[derive(Debug, Default)]
pub(crate) struct Graph {
    pub sites: Vec<Site>,
    pub links: Vec<Link>,
}

#[derive(Debug)]
pub(crate) struct Definitions {
    pub revision: String,
    pub graphs: BTreeMap<String, Graph>,
}

impl Graph {
    fn push(
        &mut self,
        name: String,
        kind: String,
        child: Option<String>,
        line: Option<usize>,
        exit: bool,
    ) -> usize {
        let index = self.sites.len();
        self.sites.push(Site {
            name,
            kind,
            pos: Pos2::ZERO,
            child,
            line,
            exit,
            inputs: Vec::new(),
            routes: Vec::new(),
        });
        index
    }

    // The shortest control distance assigns a layer even for cycles. Data
    // bindings and the visibility of exits never affect existing positions.
    fn layout(&mut self, start: usize) {
        let mut out = vec![Vec::new(); self.sites.len()];
        for edge in self.links.iter().filter(|e| !e.data) {
            out[edge.from].push(edge.to);
        }
        let mut seen = vec![false; self.sites.len()];
        let mut layers = vec![Vec::new(); self.sites.len()];
        seen[start] = true;
        let mut queue = VecDeque::from([(start, 0)]);
        while let Some((index, level)) = queue.pop_front() {
            layers[level].push(index);
            for &next in &out[index] {
                if !seen[next] {
                    seen[next] = true;
                    queue.push_back((next, level + 1));
                }
            }
        }
        for (y, layer) in layers.iter().enumerate() {
            for (x, &index) in layer.iter().enumerate() {
                self.sites[index].pos = pos2(
                    (x as f32 - (layer.len() as f32 - 1.) * 0.5) * 294.,
                    y as f32 * 132.,
                );
            }
        }
    }
}

impl Definitions {
    pub fn checked(source: &str) -> Result<Self, sigil_lang::Diagnostic> {
        let program = sigil_lang::load(source)?;
        let revision = Sha256::digest(source.as_bytes())
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        Ok(Self {
            revision,
            graphs: Self::project(&program),
        })
    }

    // Program is the same immutable export used by `coder program graph`.
    // Never show a literal binding, credential, prompt, or tool argument.
    fn project(program: &Program) -> BTreeMap<String, Graph> {
        let mut graphs = BTreeMap::new();
        for (agent, def) in program.agents() {
            let mut graph = Graph::default();
            let mut ids = BTreeMap::new();
            let types = program.binding_types(agent).expect("checked agent");
            for (name, node) in &def.nodes {
                let child = program
                    .agents()
                    .contains_key(&node.kind)
                    .then(|| node.kind.clone());
                let index = graph.push(
                    format!("{agent}.{name}"),
                    node.kind.clone(),
                    child,
                    Some(node.span.line),
                    false,
                );
                for (input, expr) in &node.bindings {
                    if let Expr::Port(port) = expr {
                        graph.sites[index].inputs.push(Binding {
                            input: input.clone(),
                            ty: types[name.as_str()][input].clone(),
                            source: port.site.clone(),
                            port: port.name.clone(),
                        });
                    }
                }
                ids.insert(name, index);
            }
            for edge in &def.edges {
                let from = ids[&edge.source.site];
                graph.sites[from].routes.push(edge.span.line);
                let to = match &edge.target {
                    Target::Site(name) => ids[name],
                    Target::Fail(reason) => graph.push(
                        format!("{agent}.exit{}", edge.span.line),
                        format!("Fail: {reason}"),
                        None,
                        Some(edge.span.line),
                        true,
                    ),
                    Target::Success(_) => graph.push(
                        format!("{agent}.exit{}", edge.span.line),
                        "Success".into(),
                        None,
                        Some(edge.span.line),
                        true,
                    ),
                };
                let guard = match &edge.guard {
                    Guard::Always => String::new(),
                    Guard::Otherwise => " · otherwise".into(),
                    Guard::Range {
                        selector,
                        lower,
                        upper,
                    } => format!(
                        " · {}.{} in [{lower}, {})",
                        selector.site,
                        selector.name,
                        upper.map_or_else(|| "unbounded".into(), |v| v.to_string())
                    ),
                };
                graph.links.push(Link {
                    from,
                    to,
                    label: format!("{}{guard}", edge.source.name),
                    data: false,
                });
            }
            for (name, node) in &def.nodes {
                for (binding, value) in &node.bindings {
                    if let Expr::Port(port) | Expr::Each(port) = value
                        && let Some(&from) = ids.get(&port.site)
                    {
                        graph.links.push(Link {
                            from,
                            to: ids[name],
                            label: format!(
                                "{} -> {binding}: {}",
                                port.name,
                                types[name.as_str()][binding]
                            ),
                            data: true,
                        });
                    }
                }
            }
            graph.layout(ids[&def.start]);
            graphs.insert(agent.clone(), graph);
        }
        graphs
    }

    // The Teams grammar is not executable. This explicitly illustrated path
    // belongs to the demo only, never to a validated program or a live run.
    pub fn demo(revision: String) -> Self {
        let mut graph = Graph::default();
        for (site, kind, outcome) in [
            ("read", "Read packet", ""),
            ("analyze", "Spawn Analyst × 2", "ready"),
            ("join", "Join in input order", "started"),
            ("write", "Ask writer", "completed"),
            ("validate", "Validate references", "replied"),
        ] {
            let to = graph.push(
                format!("Brief.{site}"),
                kind.into(),
                (site == "analyze").then(|| "Analyst".into()),
                None,
                false,
            );
            if to > 0 {
                graph.links.push(Link {
                    from: to - 1,
                    to,
                    label: outcome.into(),
                    data: false,
                });
            }
        }
        graph.layout(0);
        let mut child = Graph::default();
        child.push(
            "Analyst.ask".into(),
            "Ask analyst".into(),
            None,
            None,
            false,
        );
        Self {
            revision,
            graphs: BTreeMap::from([("Brief".into(), graph), ("Analyst".into(), child)]),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exports_preserve_sites_controls_and_children() {
        let defs =
            Definitions::checked(include_str!("../../../benchmarks/sigil/coder.sgl")).unwrap();
        let mut counts = vec![];
        for graph in defs.graphs.values() {
            counts.push(graph.sites.iter().filter(|n| !n.exit).count());
            assert!(graph.links.iter().any(|e| e.data));
            for (i, node) in graph.sites.iter().enumerate() {
                assert!(graph.sites[..i].iter().all(|n| n.pos != node.pos));
            }
        }
        assert_eq!(counts, [31, 11]);
        assert_eq!(
            defs.graphs
                .values()
                .map(|g| g.links.iter().filter(|e| !e.data).count() + 1)
                .sum::<usize>(),
            77
        );
        assert!(
            defs.graphs["Coder"]
                .sites
                .iter()
                .any(|s| s.child.as_deref() == Some("CompactContext"))
        );
        let guarded =
            Definitions::checked(include_str!("../../../benchmarks/sigil/bounded-loop.sgl"))
                .unwrap();
        assert!(
            guarded.graphs["BoundedLoop"]
                .links
                .iter()
                .any(|e| e.data && e.label == "value -> value: Nat")
        );
        assert!(
            guarded.graphs["BoundedLoop"]
                .links
                .iter()
                .any(|e| e.from == e.to && e.label.contains("[0, 3)"))
        );
    }
}
