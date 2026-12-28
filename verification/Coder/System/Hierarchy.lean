/-! Ownership is a navigation aid and a drift check, not behavioral evidence.
The primary domain of a model can differ from the domains it interacts with.
Rust roots are CLI modules (without src/) or whole workspace members. -/
namespace Coder.System.Hierarchy

inductive Area | product | execution | resources | interfaces | assurance
  deriving DecidableEq, Repr

structure Domain where
  area : Area
  name : String
  models : String
  roots : String

def domains : List Domain := [
  ⟨.product, "lifecycle", "Product Design Launch Startup Invocation Interactive Preferences ConfigMigration",
    "main invocation config setup"⟩,
  ⟨.product, "sessions", "SessionFiles Journal Playback Selection Retention Imports Worktree",
    "session history maintenance git snapshots"⟩,
  ⟨.product, "identity", "Login Connection Switch Discovery AgentPicker Catalog Effort Trust",
    "auth oauth catalog conversion project"⟩,
  ⟨.execution, "agent", "Agent Goal Progress Steering Followup PromptReload Continuation",
    "agent control goal progress"⟩,
  ⟨.execution, "tools", "BashGrants Manual Hooks ToolResult Pairs Binding",
    "shell hooks skills"⟩,
  ⟨.execution, "sigil", "Sigil SigilCoder Sigil.Activation Sigil.Consistency Sigil.Frames Sigil.Full Sigil.Guards Sigil.Hosts Sigil.Intent Sigil.Joint Sigil.Loopback Sigil.Manual Sigil.ManualSession Sigil.Progress Sigil.Protocol Sigil.Queue Sigil.Replay Sigil.Steered Sigil.Tools Sigil.Wire Sigil.Goal",
    "program crates/sigil-lang crates/sigil-runtime"⟩,
  ⟨.execution, "sigilHosts", "Sigil.Authority Sigil.Editor Sigil.EditorGuard Sigil.Session Sigil.Standalone Sigil.StandaloneGuard Sigil.TerminalAgent Sigil.TerminalGuard Sigil.Workspace Sigil.WorkspaceGuard", ""⟩,
  ⟨.resources, "durability", "Sigil.Checkpoint Sigil.Disconnect Sigil.History Sigil.Lease Sigil.Persistence Sigil.PublishCut Sigil.Recovery Sigil.Repair Sigil.Storage Sigil.ToolCut", ""⟩,
  ⟨.resources, "accounting", "Accounting Billing CachePricing CacheReplay CheckpointRisk Pricing ProviderCache SessionEconomics Spending Sigil.Overhead Sigil.Spending",
    "usage stats"⟩,
  ⟨.resources, "context", "Adaptive Compaction ContextPolicies ContextState CoreContext MarkedContext MemoryTrial SemanticMemory Summary TraceDelta Sigil.Compaction Sigil.Projection",
    "compaction trace reasoning"⟩,
  ⟨.interfaces, "wire", "Choice Faults Framing Pagination Retry Transport Sigil.Provider",
    "transport anthropic chat stream sdk acp antigravity mcp"⟩,
  ⟨.interfaces, "terminal", "Attachments ContextUI Draft ImageBoundary Paste Rendering Terminal Transcript Vim",
    "console terminal hints html images"⟩,
  ⟨.interfaces, "scope", "Scope ScopeActivity ScopeAttach ScopeCatalog ScopeDispatch ScopeHub ScopeInspector ScopeNavigation ScopeProducer ScopeStream ScopeTelemetry ScopeWorkspace",
    "coderscope crates/coder-scope crates/coder-observe crates/scope-window"⟩,
  ⟨.interfaces, "voice", "SharedVoice Voice", "voice"⟩,
  ⟨.assurance, "operations", "BuildReuse ControlPool EvidencePool Pareto Release SchedulerRepair TaskRegistry Trajectory UsageRepair WorkPlanner", "receipts"⟩,
  ⟨.assurance, "composition", "System System.Composition System.Documentation System.Levels System.Interleave System.Session System.Proofs System.Hierarchy System.Replay", ""⟩]

def words (s : String) := (s.splitOn " ").filter (!·.isEmpty)

def modelOwners := domains.flatMap fun d => (words d.models).map (fun m => ("Coder." ++ m,d.name))
def rustOwners := domains.flatMap fun d => (words d.roots).map (fun r => (r,d.name))

def root (path : String) : String :=
  match path.splitOn "/" with
  | "src" :: name :: _ => (name.dropSuffix ".rs").toString
  | "crates" :: name :: "src" :: _ => "crates/" ++ name
  | "voice" :: "src" :: _ => "voice"
  | _ => ""

def inventory := (wordsByLine (include_str "../../system-functions.txt"))
where
  wordsByLine (s : String) := (s.splitOn "\n").filterMap fun line =>
    match words line with
    | [] => none
    | file :: funcs => some (file,funcs)

end Coder.System.Hierarchy
