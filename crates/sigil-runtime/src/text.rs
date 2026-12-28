//! Narrow synchronous adapter for Full text turns.
//!
//! The interpreter chooses the operation. Only the host can produce an
//! observation, and no operation conveys an endpoint, command or credential.

// Rust guideline compliant 2026-08-12

use crate::{Input, MAX_VISITS, Profile, Program, Report, Script};

// Allowance for one outer turn, including ordered, multi-part summaries.
const VISITS_PER_TURN: usize = 128;

/// Largest turn bound a host may select for one text run.
///
/// Every admitted turn keeps its full visit allowance:
/// 65,536 turns × 128 visits = `MAX_VISITS`. Change both limits together.
pub const MAX_TURNS: u32 = 64 * 1024;
const _: () = assert!(MAX_TURNS as usize * VISITS_PER_TURN == MAX_VISITS);

/// Tool access supplied by the host and restricted by each agent.
///
/// Only agents declaring `workspace.shell?` retain their caller's grant.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ToolGrant {
    /// Do not advertise or execute tools.
    #[default]
    Denied,
    /// Use only the fixed fixture, never the workspace shell.
    Fixture,
    /// Allow the host's workspace shell dispatcher.
    Workspace,
    /// Session goal operations only. No shell or fixture dispatch.
    Goal,
    /// Session goal operations plus an independently authorized workspace shell.
    WorkspaceGoal,
}

impl ToolGrant {
    /// Goal management never promotes a denied shell or an offline fixture.
    pub fn with_goal(self) -> Self {
        match self {
            Self::Denied => Self::Goal,
            Self::Workspace => Self::WorkspaceGoal,
            other => other,
        }
    }

    /// Whether a host may signal the end of a foreground goal run.
    pub fn has_goal(self) -> bool {
        matches!(self, Self::Goal | Self::WorkspaceGoal)
    }
}

/// A single selected primitive at the host boundary.
#[derive(Debug)]
pub enum Action<'a> {
    Open(&'a str),
    OpenManual,
    Begin,
    PrepareEdit,
    CheckCost,
    /// Leave input available for live steering on the first outer turn.
    DrainSteering {
        first: bool,
    },
    /// Poll for a progress reminder once per admitted outer turn.
    BeforeRequest,
    AutomaticGate,
    OverflowGate,
    Summary(SummaryOp),
    Recover,
    Prepare,
    ProjectionGuard,
    Restore,
    FinishView,
    /// Advertise only tools allowed by the current agent's grant.
    Send {
        grant: ToolGrant,
    },
    RepairReasoning,
    DrainContinuations,
    Decode,
    RepairImage,
    RestoreAccepted,
    Accept,
    /// Reserve the accepted calls under the current agent's grant.
    Reserve {
        grant: ToolGrant,
    },
    /// Execute the reserved calls under the current agent's grant.
    Perform {
        grant: ToolGrant,
    },
    Finish,
    /// Deliver queued input after a finalized answer with another turn available.
    DeliverNext,
    RecordRefusal,
    AccountUnusable,
}

/// A single operation in a tool-free summary batch. The host retains all
/// prompt, receipt and replacement data, including unsuccessful attempts.
#[derive(Debug, Clone, Copy)]
pub enum SummaryOp {
    Measure,
    Plan,
    Preflight,
    Next,
    Admit,
    Send,
    Settle,
    Append,
    Validate,
    Commit,
    Failure,
}

/// Observations are not control destinations or grants.
#[derive(Debug)]
pub enum Observation {
    Ready,
    BadReasoning,
    BadImage,
    BadInput,
    Pinned,
    Recall,
    Overflow,
    Skip,
    /// Queued input or a host goal reminder was appended after the answer.
    Delivered,
    /// The selected operation did not produce a usable result.
    Blocked,
    /// Transport failed, but the provider supplied usage.
    ReportedFailure,
    Empty,
    Cutoff,
    Final,
    Tools,
    Refusal,
    Unusable,
    Answer(String),
    /// The host settled a goal status or budget at this reply boundary.
    GoalStopped(String),
}

/// The dispatch state of an admitted graph visit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VisitPhase {
    /// The visit was recorded and is about to dispatch.
    Running,
    /// The primitive or child returned, before routing its outcome.
    Returned,
    /// The primitive or child returned an error.
    Failed,
}

/// Caller-owned adapter, with the raw response kept outside the graph.
pub trait Adapter {
    /// Return the host grant before the graph's declarations restrict it.
    fn tool_grant(&self) -> ToolGrant {
        ToolGrant::Denied
    }
    /// Execute a bounded operation or return a payload-free failure code.
    ///
    /// # Errors
    /// The adapter must reject stale handles and prohibited operations.
    fn perform(&mut self, action: Action<'_>) -> Result<Observation, &'static str>;
}

/// Run a text graph with a host-selected turn bound and no scripted replies.
pub fn execute<'a>(
    program: &'a Program,
    entry: &str,
    prompt: String,
    turns: u32,
    adapter: &mut dyn Adapter,
) -> Report<'a> {
    crate::with_host(program, turn_script(turns), Some(adapter), None, |run| {
        run.start(Some(entry), Input::Prompt(prompt))
    })
}

/// Run with trusted, synchronous dispatch notifications separate from the host.
///
/// The observer receives agent and site names, one-based visit ID, calling
/// visit ID (zero at the root), and phase. It has no access to the host or
/// arguments through this API. Only use nonblocking local callbacks. Resolve
/// names to approved aliases before enqueueing. An unwinding observer panic
/// disables notifications, not execution. This is not an isolation boundary
/// for untrusted code and does not suppress process panic hooks.
pub fn execute_observed<'a>(
    program: &'a Program,
    entry: &str,
    prompt: String,
    turns: u32,
    adapter: &mut dyn Adapter,
    observer: &mut dyn FnMut(&str, &str, usize, usize, VisitPhase),
) -> Report<'a> {
    crate::with_host(
        program,
        turn_script(turns),
        Some(adapter),
        Some(observer),
        |run| run.start(Some(entry), Input::Prompt(prompt)),
    )
}

fn turn_script(turns: u32) -> Script {
    Script {
        profile: Profile::Full,
        grants: vec!["model".into()],
        turn_limit: turns.into(),
        activation_limit: (turns as usize)
            .saturating_mul(VISITS_PER_TURN)
            .min(MAX_VISITS),
        ..Script::default()
    }
}

/// Run only the summary subgraph. The caller must authorize a manual retry;
/// scripts and ordinary program inputs cannot construct this entry.
pub fn compact<'a>(program: &'a Program, adapter: &mut dyn Adapter) -> Report<'a> {
    let script = Script {
        profile: Profile::Full,
        grants: vec!["model".into()],
        activation_limit: MAX_VISITS,
        ..Default::default()
    };
    crate::with_host(program, script, Some(adapter), None, |run| run.manual())
}
