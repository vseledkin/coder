//! Parse and check bounded Sigil 0 graphs without running host code.
//!
//! The interpreter and graph exporter consume the same validated program.

// Rust guideline compliant 2026-08-12

mod parse;
mod validate;

use serde::Serialize;
use std::{collections::BTreeMap, fmt};

/// Maximum source bytes, before tokenization.
pub const SOURCE_LIMIT: usize = 256 * 1024;

/// One source location, in bytes and one-based human coordinates.
#[derive(Clone, Copy, Debug, Serialize)]
pub struct Span {
    pub start: usize,
    pub end: usize,
    pub line: usize,
    pub column: usize,
}

/// A validation fault without source text or user payloads.
#[derive(Debug, Serialize)]
pub struct Diagnostic {
    pub code: &'static str,
    pub message: &'static str,
    pub span: Span,
    pub witness: Option<u128>,
}

impl Span {
    fn error(self, code: &'static str, message: &'static str) -> Diagnostic {
        Diagnostic {
            code,
            message,
            span: self,
            witness: None,
        }
    }
}
impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} at {}:{}: {}",
            self.code, self.span.line, self.span.column, self.message
        )?;
        if let Some(x) = self.witness {
            write!(f, " (witness {x})")?;
        }
        Ok(())
    }
}
impl std::error::Error for Diagnostic {}

type Result<T> = std::result::Result<T, Diagnostic>;

/// Immutable graph set produced only by validation.
#[derive(Debug, Serialize)]
pub struct Program {
    version: u8,
    agents: BTreeMap<String, Agent>,
}

impl Program {
    /// Return the named definitions in this program.
    pub fn agents(&self) -> &BTreeMap<String, Agent> {
        &self.agents
    }
}

/// An agent's static interface and control graph.
#[derive(Debug, Serialize)]
pub struct Agent {
    pub span: Span,
    pub inputs: BTreeMap<String, String>,
    pub outputs: BTreeMap<String, String>,
    /// True denotes an optional capability.
    pub needs: BTreeMap<String, bool>,
    pub nodes: BTreeMap<String, Node>,
    pub start: String,
    pub edges: Vec<Edge>,
}

/// One declared node, independent of dynamic visits.
#[derive(Debug, Serialize)]
pub struct Node {
    pub span: Span,
    pub kind: String,
    pub bindings: Bindings,
}

/// Named parameters or exit values.
pub type Bindings = BTreeMap<String, Expr>;

/// A literal, registry constant or data dependency.
#[derive(Debug, Serialize)]
pub enum Expr {
    Port(Port),
    Each(Port),
    Text(String),
    Nat(u64),
    Bool(bool),
    Symbol(String),
}

/// A qualified reference to an earlier producer's output.
#[derive(Debug, PartialEq, Eq, Serialize)]
pub struct Port {
    pub site: String,
    pub name: String,
}

/// One control alternative, with its source location.
#[derive(Debug, Serialize)]
pub struct Edge {
    pub span: Span,
    pub source: Port,
    pub target: Target,
    pub guard: Guard,
}

/// Resolved control destination or exit.
#[derive(Debug, Serialize)]
pub enum Target {
    Site(String),
    Fail(String),
    Success(Bindings),
}

/// Single-selector comparisons as half-open intervals, with room for `u64::MAX + 1`.
#[derive(Debug, Serialize)]
pub enum Guard {
    Always,
    Otherwise,
    Range {
        selector: Port,
        lower: u128,
        upper: Option<u128>,
    },
}
impl Guard {
    /// Evaluate a pure comparison; fallback is handled by the caller.
    pub fn matches(&self, value: u128) -> bool {
        match *self {
            Self::Always => true,
            Self::Otherwise => false,
            Self::Range { lower, upper, .. } => lower <= value && upper.is_none_or(|hi| value < hi),
        }
    }
}

/// Resolve every definition, including unreachable or unselected ones.
///
/// # Errors
/// Returns the first syntax, bound, port, effect or control-flow error.
pub fn load(source: &str) -> std::result::Result<Program, Diagnostic> {
    let program = parse::program(source)?;
    validate::check(&program)?;
    Ok(program)
}
