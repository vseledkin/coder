import Coder.System.Levels

/-! Ownership is a navigation aid and a drift check, not behavioral evidence.
The primary domain of a model can differ from the domains it interacts with.
Rust roots are CLI modules (without src/) or whole workspace members. -/
namespace Coder.System.Hierarchy

@[coder_level 0] inductive Area | product | execution | resources | interfaces | assurance
  deriving DecidableEq, Repr

@[coder_level 1] structure Domain where
  area : Area
  name : String
  models : String
  roots : String

@[coder_level 1] def domains : List Domain := [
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
  ⟨.execution, "sigilHosts", "Sigil.Authority Sigil.Editor Sigil.EditorGuard Sigil.EditorRenewal Sigil.Session Sigil.Standalone Sigil.StandaloneGuard Sigil.TerminalAgent Sigil.TerminalGuard Sigil.Workspace Sigil.WorkspaceGuard", ""⟩,
  ⟨.resources, "durability", "Sigil.Checkpoint Sigil.Disconnect Sigil.History Sigil.Lease Sigil.Persistence Sigil.PublishCut Sigil.Recovery Sigil.Repair Sigil.Storage Sigil.ToolCut", ""⟩,
  ⟨.resources, "accounting", "Accounting System.VisitBook Billing CachePricing CacheReplay CheckpointRisk Pricing ProviderCache SessionEconomics Spending Sigil.Overhead Sigil.Spending",
    "usage stats"⟩,
  ⟨.resources, "context", "Adaptive Compaction ContextPolicies ContextState CoreContext MarkedContext MemoryTrial SemanticMemory Summary TraceDelta Sigil.Compaction Sigil.Projection",
    "compaction trace reasoning"⟩,
  ⟨.interfaces, "wire", "Choice Faults Framing Pagination Retry Transport Sigil.Provider System.RequestPin System.ChatAttempts System.ChatHistory System.ChatPosting System.ResponsesPort System.ResponsesBook System.ResponsesReplay System.ResponseInputs System.ResponseSeries System.SeriesExit System.RetryScreen System.ChatPort System.ChatPortHistory System.ChatPortLift System.ChatReplay " ++
    "System.PermissionChoice System.PermissionWire System.PermissionLoop System.PermissionHistory System.PermissionJoin System.PermissionReplay System.PermissionPath System.PermissionPhase System.PermissionChallenge System.PermissionOrigin",
    "transport anthropic chat stream sdk acp antigravity mcp"⟩,
  ⟨.interfaces, "terminal", "Attachments ContextUI Draft ImageBoundary Paste Rendering Terminal Transcript Vim",
    "console terminal hints html images"⟩,
  ⟨.interfaces, "scope", "Scope ScopeActivity ScopeAttach ScopeCatalog ScopeDispatch ScopeHub ScopeInspector ScopeNavigation ScopeProducer ScopeStream ScopeTelemetry ScopeWorkspace",
    "coderscope crates/coder-scope crates/coder-observe crates/scope-window"⟩,
  ⟨.interfaces, "voice", "SharedVoice Voice", "voice"⟩,
  ⟨.assurance, "operations", "BuildReuse ControlPool EvidencePool Pareto Release SchedulerRepair TaskRegistry Trajectory UsageRepair WorkPlanner", "receipts"⟩,
  ⟨.assurance, "composition", "System System.Composition System.Refinement System.Delivery System.DeliveryReplay System.ImageReplay System.LeaseReplay System.LockReplay System.PendingReplay System.TurnReplay System.GoalQuote System.Documentation System.Levels System.Interleave System.Session System.Proofs System.Hierarchy System.GoalBatch System.GoalResume System.Handoff System.PendingInputs System.PendingDraft System.Progress System.Attempts System.Slice System.Image System.Reservation System.Lease System.LockIdentity System.Transfer System.Protected System.Refresh System.Reconnect System.Observe System.ReadOnly System.Revoke System.Selection System.DeskReplay System.DrawOrder System.DrawJoin System.DrawDemo System.DrawFresh System.DrawReplay System.Stale System.Sample System.Continuation System.ForegroundInput System.Focus System.RewindLedger System.RewindReplay System.ReceiptWriter System.RecorderReplay System.Custody System.Basis System.BasisReplay System.LineageOrder System.LiveBudget System.VisitFuel System.Activation System.FailureSites System.Footprint System.LineageFrame System.VisitSettlement System.Selective System.Lineage System.Mixed System.Fork System.ForkReplay System.Trial System.Adapter System.Installed System.Bridge System.WriterStop System.WriterReplay System.Reconcile System.Fence System.PartFuel System.PartBill System.PartReplay System.EditorReplay System.EditorChallenge System.EditorPaidReplay System.EditorRenewalCuts System.EditorPromptHistory System.EditorWitness System.ForkOrdinal System.ForkPendingReplay System.LastSlot System.LastSlotReplay System.SecondWriter System.PublishPair System.FreshPair System.RetryPair System.PairReplay System.ResponseCustody System.WriterPort System.WriterHistory System.WriterRetry System.WriterRetryReplay System.PairRecovery System.PairAuthority System.AfterCut System.CutReplay System.Reentry System.WriterVisits System.WriterGate System.InputSource System.ForegroundSpine System.ForegroundSave System.ScreenReplay System.Producer System.AttemptScope System.Flight System.Veto System.HandlePath System.EditorSlot System.EditorConnection System.EditorJobs System.EditorBarrier System.EditorIsolation System.EditorCycle System.EditorRounds System.EditorPayment System.EditorDispatch System.EditorCorrespondence System.OwnerFrames System.OwnerTrail System.WireTrail System.Provenance System.OwnerChallenge System.BindingTrail System.Monitored System.RetryChain System.RetireReady System.ArchiveFork System.VisitOwner System.VisitRun System.PendingRekey System.Owners System.Issue System.Settlement System.OwnerSelection System.BranchDebt System.OwnerMachine System.SettlementChecks System.Route System.RouteClaim System.RouteCases System.RouteChecks System.RouteWriter System.RouteReady System.RouteCursor System.RouteExample System.RouteLive System.TaskCommit System.TaskLedger System.StopOrder System.StopGuard System.StopReplay System.RestorePrefix System.PrefixDamage System.FineDebt System.FineSettlement System.RouteDebt System.RefusalReplay System.DirtyRefresh System.LastStamp System.DirtyReplay System.DirtyLease System.CheckpointGate System.CheckpointReplay System.LeaseEnroll System.EnrollTerminal System.WriterTurn System.WorkChain System.IdleClaim System.QuietCycles System.EnrolledWriter System.BorrowedOffer System.BoundRequest System.SyncedWriter System.BorrowTrace System.BorrowRun System.GoalEntry System.PrefixSafety System.LockSamples System.RetiredGrant System.PrefixReplay System.BorrowControls System.DeferredGoal System.DeferredBridge System.RefusedPost System.ParkReplay System.ParkSource System.PickReclaim System.PickLock System.PickRepair System.PickReplace System.PickReplay System.RepairReplay System.HandoffOpen System.HandoffPrompt System.HandoffReplay System.LeaveGuard System.HandoffReturn System.LeaveLease System.LeaveChallenge System.LeaveReload System.HandoffOptions System.OfferReturn System.OfferReplay System.ReturnDisplay System.OfferLease System.ReturnJournal System.ReturnReplay System.KeyHistory System.SplitLogin System.SubjectTrail System.PendingDestination System.DialogTrail System.PinRenew System.LateReplay System.LateProjection System.ConsentRetry System.DialogReplay System.DialogResume System.PortableSend System.TerminalRecheck System.LaunchWindow System.LaunchPayment System.LaunchReplay System.LaunchBridge System.LiveChoice System.PeerSource System.PeerLaunch System.Authority System.AuthorityStep System.AuthoritySystem System.ConsentTrail System.LeaseLoss System.AuthorityCases System.GuardedWriter System.ConsentPath System.RouteSelection System.PeerGrant System.PeerSessions System.PeerReplay System.PeerTrace System.PeerPrefix System.CommandText System.OriginReplay System.ToolOrigin System.PeerLifetime System.AuthorityLimits System.PeerDispatch System.StaleWindow System.MissingWindow System.PriceWindow System.EvidenceReplay System.TurnSave System.RawChronology System.ClockBranch System.AnswerTrace System.AnswerDispatch System.AnswerChallenge System.LateSignal System.PaidVeto System.TurnFrame System.TurnEdge System.TurnClose System.PrivateGate System.PairCuts System.PairChallenge System.PairPort System.PairJoin System.PairAudit System.PairProof System.PairPaths System.PairMatch System.Port System.Coupled System.SavePort System.SaveDelivery System.SaveExample System.SaveReturn System.PortHistory System.SaveHistory System.SaveFrame System.MixedJoin System.Decision System.Admission System.Common System.Chronology System.Handles System.PrivateReplay System.RuntimeCut System.VisitBridge System.VisitReplay System.VisitLink System.VisitTrail System.SummaryIntent System.IntentReplay System.SummaryGuard System.SummaryCut System.SummarySequence System.SummaryBatch System.ActiveReplay System.MultiWindow System.SettledTurns System.Physical System.UnknownWindow System.Posting System.WindowReplay System.ObjectiveAudit System.GoalProtocol System.BlockAudit System.Exchanges System.ExchangeAudit System.BlockReplay System.Confirmation System.Lifecycle System.Lifetime System.AccountedGoal System.LifeReplay System.Challenges System.RestartIsolation System.Turns System.GoalMeter System.Recovery System.SummaryAttempts System.SummaryGoal System.Replay", ""⟩]

-- Each model has one reviewed default. A mixed module can narrow or raise
-- individual claims with @[coder_level n]. Never infer scope from counts.
-- Keep this roster out of Levels.lean: adding a model must not invalidate
-- every leaf that imports the attribute definitions.
@[coder_level 1] def defaults : List (Levels.Level × String) := [
  (.primitive,
    "CachePricing Choice Effort ImageBoundary Paste Pricing Sigil.Guards TraceDelta Vim System.Levels"),
  (.component,
    "Accounting Attachments Binding BuildReuse Catalog ConfigMigration ControlPool Draft " ++
    "EvidencePool Faults Framing Hooks Invocation Launch Manual Pagination Pairs Pareto " ++
    "Preferences Progress PromptReload Rendering Retention Retry Selection SessionFiles " ++
    "SharedVoice Spending Steering Summary TaskRegistry ToolResult Trust UsageRepair Worktree " ++
    "Sigil Sigil.Activation Sigil.Frames Sigil.Intent Sigil.Queue Sigil.Wire ScopeActivity " ++
    "ScopeCatalog ScopeNavigation ScopeTelemetry System.Documentation"),
  (.subsystem,
    "Adaptive Agent AgentPicker System.PermissionChoice System.PermissionWire BashGrants Billing CacheReplay CheckpointRisk Compaction " ++
    "Connection ContextPolicies ContextState ContextUI Continuation CoreContext Discovery " ++
    "Followup Goal Imports Journal Login MarkedContext MemoryTrial Playback ProviderCache Release " ++
    "SchedulerRepair Scope ScopeAttach ScopeDispatch ScopeHub ScopeInspector ScopeProducer " ++
    "ScopeStream ScopeWorkspace SemanticMemory SessionEconomics Startup Switch Terminal " ++
    "Transcript Transport System.RequestPin Voice WorkPlanner Sigil.Authority Sigil.Checkpoint Sigil.Disconnect " ++
    "Sigil.History Sigil.Lease Sigil.Overhead Sigil.Persistence Sigil.Progress Sigil.Projection " ++
    "Sigil.Protocol Sigil.Recovery Sigil.Repair Sigil.Storage Sigil.ToolCut Sigil.Tools System.Lifecycle System.EditorSlot System.BlockAudit System.ObjectiveAudit"),
  (.interaction,
    "Design SigilCoder Trajectory Sigil.Compaction Sigil.Consistency Sigil.EditorGuard Sigil.EditorRenewal Sigil.Goal " ++
    "Sigil.Hosts Sigil.Joint Sigil.Loopback Sigil.Manual Sigil.ManualSession Sigil.Provider " ++
    "Sigil.PublishCut Sigil.Replay Sigil.Spending Sigil.StandaloneGuard Sigil.Steered " ++
    "Sigil.TerminalGuard Sigil.WorkspaceGuard System.Composition System.Hierarchy " ++
    "System.Refinement System.Delivery System.ChatAttempts System.ChatHistory System.ChatPosting System.VisitBook System.ResponsesPort System.ResponsesBook System.ResponsesReplay System.ResponseInputs System.ResponseSeries System.SeriesExit System.RetryScreen System.ChatPort System.ChatPortHistory System.ChatPortLift System.PermissionLoop System.PermissionHistory System.PermissionJoin System.PermissionReplay System.PermissionPath System.PermissionPhase System.PermissionChallenge System.PermissionOrigin System.Interleave System.Proofs System.Session System.GoalBatch System.GoalResume System.Handoff System.PendingInputs System.PendingDraft System.Progress System.Attempts System.Slice System.Image System.Reservation System.Lease System.LockIdentity System.Transfer System.Protected System.Refresh System.Reconnect System.Observe System.ReadOnly System.Revoke System.Selection System.DeskReplay System.DrawOrder System.DrawJoin System.DrawDemo System.DrawFresh System.DrawReplay System.Stale System.Sample System.Continuation System.ForegroundInput System.Focus System.RewindLedger System.RewindReplay System.ReceiptWriter System.RecorderReplay System.Custody System.Basis System.BasisReplay System.LineageOrder System.LiveBudget System.VisitFuel System.Activation System.FailureSites System.Footprint System.LineageFrame System.VisitSettlement System.Selective System.Lineage System.Mixed System.Fork System.ForkReplay System.Trial System.Adapter System.Installed System.Bridge System.WriterStop System.WriterReplay System.Reconcile System.Fence System.PartFuel System.PartBill System.PartReplay System.EditorReplay System.EditorChallenge System.EditorPaidReplay System.EditorRenewalCuts System.EditorPromptHistory System.EditorWitness System.ForkOrdinal System.ForkPendingReplay System.LastSlot System.LastSlotReplay System.SecondWriter System.PublishPair System.FreshPair System.RetryPair System.PairReplay System.ResponseCustody System.WriterPort System.WriterHistory System.WriterRetry System.WriterRetryReplay System.PairRecovery System.PairAuthority System.AfterCut System.CutReplay System.Reentry System.WriterVisits System.WriterGate System.InputSource System.ForegroundSpine System.ForegroundSave System.ScreenReplay System.Producer System.AttemptScope System.Flight System.Veto System.HandlePath System.EditorConnection System.EditorJobs System.EditorBarrier System.EditorIsolation System.EditorCycle System.EditorRounds System.EditorPayment System.EditorDispatch System.EditorCorrespondence System.OwnerFrames System.OwnerTrail System.WireTrail System.Provenance System.OwnerChallenge System.BindingTrail System.Monitored System.RetryChain System.RetireReady System.ArchiveFork System.VisitOwner System.VisitRun System.PendingRekey System.Owners System.Issue System.Settlement System.OwnerSelection System.BranchDebt System.OwnerMachine System.SettlementChecks System.Route System.RouteClaim System.RouteCases System.RouteChecks System.RouteWriter System.RouteReady System.RouteCursor System.RouteExample System.RouteLive System.TaskCommit System.TaskLedger System.StopOrder System.StopGuard System.StopReplay System.RestorePrefix System.PrefixDamage System.FineDebt System.FineSettlement System.RouteDebt System.RefusalReplay System.DirtyRefresh System.LastStamp System.DirtyReplay System.DirtyLease System.CheckpointGate System.CheckpointReplay System.LeaseEnroll System.EnrollTerminal System.WriterTurn System.WorkChain System.IdleClaim System.QuietCycles System.EnrolledWriter System.BorrowedOffer System.BoundRequest System.SyncedWriter System.BorrowTrace System.BorrowRun System.GoalEntry System.PrefixSafety System.LockSamples System.RetiredGrant System.PrefixReplay System.BorrowControls System.DeferredGoal System.DeferredBridge System.RefusedPost System.ParkReplay System.ParkSource System.PickReclaim System.PickLock System.PickRepair System.PickReplace System.PickReplay System.RepairReplay System.HandoffOpen System.HandoffPrompt System.HandoffReplay System.LeaveGuard System.HandoffReturn System.LeaveLease System.LeaveChallenge System.LeaveReload System.HandoffOptions System.OfferReturn System.OfferReplay System.ReturnDisplay System.OfferLease System.ReturnJournal System.ReturnReplay System.KeyHistory System.SplitLogin System.SubjectTrail System.PendingDestination System.DialogTrail System.PinRenew System.LateReplay System.LateProjection System.ConsentRetry System.DialogReplay System.DialogResume System.PortableSend System.TerminalRecheck System.LaunchWindow System.LaunchPayment System.LaunchReplay System.LaunchBridge System.LiveChoice System.PeerSource System.PeerLaunch System.Authority System.AuthorityStep System.AuthoritySystem System.ConsentTrail System.LeaseLoss System.AuthorityCases System.GuardedWriter System.ConsentPath System.RouteSelection System.PeerGrant System.PeerSessions System.PeerReplay System.PeerTrace System.PeerPrefix System.CommandText System.OriginReplay System.ToolOrigin System.PeerLifetime System.AuthorityLimits System.PeerDispatch System.StaleWindow System.MissingWindow System.PriceWindow System.EvidenceReplay System.TurnSave System.RawChronology System.ClockBranch System.AnswerTrace System.AnswerDispatch System.AnswerChallenge System.LateSignal System.PaidVeto System.TurnFrame System.TurnEdge System.TurnClose System.PrivateGate System.PairCuts System.PairChallenge System.PairPort System.PairJoin System.PairAudit System.PairProof System.PairPaths System.PairMatch System.Port System.Coupled System.SavePort System.SaveDelivery System.SaveExample System.SaveReturn System.PortHistory System.SaveHistory System.SaveFrame System.MixedJoin System.Decision System.Admission System.Common System.Chronology System.Handles System.PrivateReplay System.RuntimeCut System.VisitBridge System.VisitReplay System.VisitLink System.VisitTrail System.SummaryIntent System.IntentReplay System.SummaryGuard System.SummaryCut System.SummarySequence System.SummaryBatch System.ActiveReplay System.MultiWindow System.SettledTurns System.Physical System.UnknownWindow System.Posting System.WindowReplay System.GoalProtocol System.Exchanges System.ExchangeAudit System.Confirmation System.Lifetime System.AccountedGoal System.Challenges System.RestartIsolation System.Turns System.GoalMeter System.Recovery System.SummaryAttempts System.SummaryGoal System.Replay"),
  (.profile,
    "Product Interactive Sigil.Editor Sigil.Full Sigil.Session Sigil.Standalone " ++
    "Sigil.TerminalAgent Sigil.Workspace System.BlockReplay System.LifeReplay System.ChatReplay System.DeliveryReplay System.ImageReplay System.LeaseReplay System.LockReplay System.PendingReplay System.TurnReplay System.GoalQuote System")]

@[coder_level 0] def words (s : String) := (s.splitOn " ").filter (!·.isEmpty)

@[coder_level 0] def modelOwners := domains.flatMap fun d => (words d.models).map (fun m => ("Coder." ++ m,d.name))
@[coder_level 0] def rustOwners := domains.flatMap fun d => (words d.roots).map (fun r => (r,d.name))

@[coder_level 1] def root (path : String) : String :=
  match path.splitOn "/" with
  | "src" :: name :: _ => (name.dropSuffix ".rs").toString
  | "crates" :: name :: "src" :: _ => "crates/" ++ name
  | "voice" :: "src" :: _ => "voice"
  | _ => ""

-- Text data changes independently of the module's olean cache key. Both
-- gates run from verification/; read it once per invocation, not at compile time.
@[coder_level 1] def readInventory : IO (List (String × List String)) := do
  let text ← IO.FS.readFile "system-functions.txt"
  return (text.splitOn "\n").filterMap fun line =>
    match words line with
    | [] => none
    | file :: funcs => some (file,funcs)

end Coder.System.Hierarchy
