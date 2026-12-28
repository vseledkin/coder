import Lean.Attributes

/-! Scope of a statement, not strength of evidence or trust in a proof.
Use the smallest boundary needed to state the claim. L5 is reserved for
an explicit whole-system result; no module inherits it. -/
namespace Coder.System.Levels

inductive Level | primitive | component | subsystem | interaction | profile | system
  deriving BEq, DecidableEq, Inhabited, Repr

def scale : List Level := [.primitive,.component,.subsystem,.interaction,.profile,.system]

def label : Level → String
  | .primitive => "L0 primitive"
  | .component => "L1 component"
  | .subsystem => "L2 subsystem"
  | .interaction => "L3 interaction"
  | .profile => "L4 product-profile"
  | .system => "L5 whole-system"

-- Each model has one reviewed default. A mixed module can narrow or raise
-- individual claims with @[coder_level n]. Never infer scope from counts.
def defaults : List (Level × String) := [
  (.primitive, "CachePricing Choice Effort ImageBoundary Paste Pricing Sigil.Guards TraceDelta Vim"),
  (.component, "Accounting Attachments Binding BuildReuse Catalog ConfigMigration ControlPool Draft EvidencePool Faults Framing Hooks Invocation Launch Manual Pagination Pairs Pareto Preferences Progress PromptReload Rendering Retention Retry Selection SessionFiles SharedVoice Spending Steering Summary TaskRegistry ToolResult Trust UsageRepair Worktree Sigil Sigil.Activation Sigil.Frames Sigil.Intent Sigil.Queue Sigil.Wire ScopeActivity ScopeCatalog ScopeNavigation ScopeTelemetry System.Levels System.Documentation"),
  (.subsystem, "Adaptive Agent AgentPicker BashGrants Billing CacheReplay CheckpointRisk Compaction Connection ContextPolicies ContextState ContextUI Continuation CoreContext Discovery Followup Goal Imports Journal Login MarkedContext MemoryTrial Playback ProviderCache Release SchedulerRepair Scope ScopeAttach ScopeDispatch ScopeHub ScopeInspector ScopeProducer ScopeStream ScopeWorkspace SemanticMemory SessionEconomics Startup Switch Terminal Transcript Transport Voice WorkPlanner Sigil.Authority Sigil.Checkpoint Sigil.Disconnect Sigil.History Sigil.Lease Sigil.Overhead Sigil.Persistence Sigil.Progress Sigil.Projection Sigil.Protocol Sigil.Recovery Sigil.Repair Sigil.Storage Sigil.ToolCut Sigil.Tools"),
  (.interaction, "Design SigilCoder Trajectory Sigil.Compaction Sigil.Consistency Sigil.EditorGuard Sigil.Goal Sigil.Hosts Sigil.Joint Sigil.Loopback Sigil.Manual Sigil.ManualSession Sigil.Provider Sigil.PublishCut Sigil.Replay Sigil.Spending Sigil.StandaloneGuard Sigil.Steered Sigil.TerminalGuard Sigil.WorkspaceGuard System.Composition System.Hierarchy System.Interleave System.Proofs System.Session System.Replay"),
  (.profile, "Product Interactive Sigil.Editor Sigil.Full Sigil.Session Sigil.Standalone Sigil.TerminalAgent Sigil.Workspace System")]

def resolve (base : Level) (attr : Option Level) := attr.getD base

theorem whole_requires_explicit (base : Level) (attr : Option Level) (localOnly : base ≠ .system) :
    resolve base attr = .system ↔ attr = some .system := by
  cases attr <;> simp [resolve, localOnly]

open Lean
syntax (name := coder_level) "coder_level " num : attr

initialize levelAttr : ParametricAttribute Level ← registerParametricAttribute {
  name := `coder_level
  descr := "Abstraction boundary: 0 primitive through 5 whole system"
  getParam := fun name stx => do
    let some n := stx[1].isNatLit? | throwError "{name}: expected a numeric Coder level"
    let some level := scale[n]? | throwError "{name}: Coder level must be 0 through 5"
    return level
}

initialize invariantAttr : TagAttribute ←
  registerTagAttribute `coder_invariant "A state or history invariant, rather than its preservation theorem"

end Coder.System.Levels
