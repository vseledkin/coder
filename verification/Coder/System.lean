import Coder.System.PickReclaim
import Coder.System.PickLock
import Coder.System.PickRepair
import Coder.System.PickReplace
import Coder.System.PickReplay
import Coder.System.RepairReplay
import Coder.System.HandoffOpen
import Coder.System.HandoffPrompt
import Coder.System.HandoffReplay
import Coder.System.LeaveGuard
import Coder.System.HandoffReturn
import Coder.System.LeaveLease
import Coder.System.LeaveChallenge
import Coder.System.LeaveReload
import Coder.System.HandoffOptions
import Coder.System.OfferReturn
import Coder.System.OfferReplay
import Coder.System.ReturnDisplay
import Coder.System.OfferLease
import Coder.System.ReturnJournal
import Coder.System.ReturnReplay
import Coder.System.KeyHistory
import Coder.System.SplitLogin
import Coder.System.SubjectTrail
import Coder.System.PendingDestination
import Coder.System.DialogTrail
import Coder.System.PinRenew
import Coder.System.LateReplay
import Coder.System.LateProjection
import Coder.System.ConsentRetry
import Coder.System.DialogReplay
import Coder.System.DialogResume
import Coder.System.PortableSend
import Coder.System.TerminalRecheck
import Coder.System.LaunchWindow
import Coder.System.LaunchPayment
import Coder.System.LaunchReplay
import Coder.System.LaunchBridge
import Coder.System.LiveChoice
import Coder.System.PeerSource
import Coder.System.PeerLaunch
import Coder.System.Authority
import Coder.System.AuthorityStep
import Coder.System.AuthoritySystem
import Coder.System.ConsentTrail
import Coder.System.LeaseLoss
import Coder.System.AuthorityCases
import Coder.System.GuardedWriter
import Coder.System.ConsentPath
import Coder.System.RouteSelection
import Coder.System.PeerGrant
import Coder.System.PeerSessions
import Coder.System.PeerReplay
import Coder.System.PeerTrace
import Coder.System.PeerPrefix
import Coder.System.CommandText
import Coder.System.OriginReplay
import Coder.System.ToolOrigin
import Coder.System.PeerLifetime
import Coder.System.AuthorityLimits
import Coder.System.PeerDispatch
import Coder.System.StaleWindow
import Coder.System.MissingWindow
import Coder.System.PriceWindow
import Coder.System.EvidenceReplay
import Coder.System.TurnSave
import Coder.System.RawChronology
import Coder.System.ClockBranch
import Coder.System.AnswerTrace
import Coder.System.AnswerDispatch
import Coder.System.AnswerChallenge
import Coder.System.LateSignal
import Coder.System.PaidVeto
import Coder.System.TurnFrame
import Coder.System.TurnEdge
import Coder.System.TurnClose
import Coder.System.EditorPayment
import Coder.System.EditorDispatch
import Coder.System.EditorCorrespondence
import Coder.System.EditorPaidReplay
import Coder.System.EditorRenewalCuts
import Coder.System.EditorPromptHistory
import Coder.System.EditorWitness
import Coder.System.EditorSlot
import Coder.System.EditorConnection
import Coder.System.EditorJobs
import Coder.System.EditorBarrier
import Coder.System.EditorIsolation
import Coder.System.EditorReplay
import Coder.System.EditorChallenge
import Coder.System.EditorCycle
import Coder.System.EditorRounds
import Coder.System.ForkOrdinal
import Coder.System.OwnerFrames
import Coder.System.OwnerTrail
import Coder.System.WireTrail
import Coder.System.Provenance
import Coder.System.OwnerChallenge
import Coder.System.BindingTrail
import Coder.System.Monitored
import Coder.System.RetryChain
import Coder.System.RetireReady
import Coder.System.ArchiveFork
import Coder.System.VisitOwner
import Coder.System.VisitRun
import Coder.System.PendingRekey
import Coder.System.ForkPendingReplay
import Coder.System.Owners
import Coder.System.Issue
import Coder.System.Settlement
import Coder.System.OwnerSelection
import Coder.System.BranchDebt
import Coder.System.OwnerMachine
import Coder.System.SettlementChecks
import Coder.System.Route
import Coder.System.RouteClaim
import Coder.System.RouteCases
import Coder.System.RouteChecks
import Coder.System.RouteWriter
import Coder.System.LastSlot
import Coder.System.LastSlotReplay
import Coder.System.RouteReady
import Coder.System.RouteCursor
import Coder.System.RouteExample
import Coder.System.RouteLive
import Coder.System.ResponseCustody
import Coder.System.WriterPort
import Coder.System.WriterHistory
import Coder.System.WriterRetry
import Coder.System.WriterRetryReplay
import Coder.System.ResponseSeries
import Coder.System.SeriesExit
import Coder.System.RetryScreen
import Coder.System.ResponseInputs
import Coder.System.DrawOrder
import Coder.System.DrawJoin
import Coder.System.DrawDemo
import Coder.System.DrawFresh
import Coder.System.DrawReplay
import Coder.System.VisitBook
import Coder.System.ResponsesPort
import Coder.System.ResponsesBook
import Coder.System.ResponsesReplay
import Coder.System.ForegroundSpine
import Coder.System.ForegroundSave
import Coder.System.ScreenReplay
import Coder.System.ChatPort
import Coder.System.ChatPortHistory
import Coder.System.ChatPortLift
import Coder.System.RequestPin
import Coder.System.ChatAttempts
import Coder.System.ChatHistory
import Coder.System.ChatPosting
import Coder.System.ChatReplay
import Coder.System.PermissionOrigin
import Coder.System.PermissionChallenge
import Coder.System.PermissionPhase
import Coder.System.PermissionChoice
import Coder.System.PermissionWire
import Coder.System.PermissionLoop
import Coder.System.PermissionHistory
import Coder.System.PermissionJoin
import Coder.System.PermissionReplay
import Coder.System.PermissionPath
import Coder.System.PairCuts
import Coder.System.PairChallenge
import Coder.System.PairPort
import Coder.System.PairJoin
import Coder.System.PairAudit
import Coder.System.PairProof
import Coder.System.PairPaths
import Coder.System.PairMatch
import Coder.System.Port
import Coder.System.Coupled
import Coder.System.SavePort
import Coder.System.SaveDelivery
import Coder.System.SaveExample
import Coder.System.SaveReturn
import Coder.System.PortHistory
import Coder.System.SaveHistory
import Coder.System.SaveFrame
import Coder.System.AttemptScope
import Coder.System.Flight
import Coder.System.Veto
import Coder.System.HandlePath
import Coder.System.PrivateGate
import Coder.System.WriterVisits
import Coder.System.WriterGate
import Coder.System.InputSource
import Coder.System.Producer
import Coder.System.AfterCut
import Coder.System.CutReplay
import Coder.System.Reentry
import Coder.System.FreshPair
import Coder.System.RetryPair
import Coder.System.PairReplay
import Coder.System.PairRecovery
import Coder.System.PairAuthority
import Coder.System.SecondWriter
import Coder.System.PublishPair
import Coder.System.Reconcile
import Coder.System.Fence
import Coder.System.PartFuel
import Coder.System.PartBill
import Coder.System.PartReplay
import Coder.System.Bridge
import Coder.System.WriterStop
import Coder.System.WriterReplay
import Coder.System.Adapter
import Coder.System.Installed
import Coder.System.Trial
import Coder.System.ForkReplay
import Coder.System.MixedJoin
import Coder.System.Decision
import Coder.System.Admission
import Coder.System.Common
import Coder.System.Chronology
import Coder.System.Handles
import Coder.System.PrivateReplay
import Coder.System.RuntimeCut
import Coder.System.Stale
import Coder.System.Sample
import Coder.System.Continuation
import Coder.System.ForegroundInput
import Coder.System.Focus
import Coder.System.RewindLedger
import Coder.System.RewindReplay
import Coder.System.ReceiptWriter
import Coder.System.RecorderReplay
import Coder.System.Custody
import Coder.System.Basis
import Coder.System.BasisReplay
import Coder.System.LineageOrder
import Coder.System.LiveBudget
import Coder.System.VisitFuel
import Coder.System.Activation
import Coder.System.FailureSites
import Coder.System.Footprint
import Coder.System.LineageFrame
import Coder.System.VisitSettlement
import Coder.System.Selective
import Coder.System.Lineage
import Coder.System.Mixed
import Coder.System.VisitBridge
import Coder.System.VisitReplay
import Coder.System.VisitLink
import Coder.System.VisitTrail
import Coder.System.SummaryIntent
import Coder.System.IntentReplay
import Coder.System.SummaryGuard
import Coder.System.SummaryCut
import Coder.System.SummarySequence
import Coder.System.SummaryBatch
import Coder.System.ActiveReplay
import Coder.System.MultiWindow
import Coder.System.SettledTurns
import Coder.System.Physical
import Coder.System.UnknownWindow
import Coder.System.Posting
import Coder.System.WindowReplay
import Coder.System.ObjectiveAudit
import Coder.System.GoalProtocol
import Coder.System.BlockAudit
import Coder.System.Exchanges
import Coder.System.ExchangeAudit
import Coder.System.BlockReplay
import Coder.System.Confirmation
import Coder.System.Lifecycle
import Coder.System.Lifetime
import Coder.System.AccountedGoal
import Coder.System.LifeReplay
import Coder.System.Documentation
import Coder.System.DeliveryReplay
import Coder.System.TurnReplay
import Coder.System.PendingReplay
import Coder.System.ImageReplay
import Coder.System.Reservation
import Coder.System.LockReplay
import Coder.System.Reconnect
import Coder.System.ReadOnly
import Coder.System.DeskReplay
import Coder.System.Selection
import Coder.System.Revoke
import Coder.System.Challenges
import Coder.System.RestartIsolation
import Coder.System.GoalQuote
import Coder.System.Interleave
import Coder.System.Recovery
import Coder.System.SummaryAttempts
import Coder.System.SummaryGoal
import Coder.System.Hierarchy

/-! Product boundary for independent foreground goals. A session key owns
one goal run. This model deliberately has no shared external effects. -/
namespace Coder.System

@[coder_level 0] abbrev Profile := Nat → Session.Config

@[coder_level 3] def localMachine (p : Profile) (i : Nat) := Session.machine {(p i) with owner := i}

def foreground (p : Profile) := interleave (localMachine p)

@[coder_level 4] theorem foreground_safe (p : Profile) : Safe (foreground p) :=
  interleave_safe _ (fun _ => Session.safe _)

theorem requests_bounded (p : Profile) {s} (reach : Reachable (foreground p) s) (i : Nat) :
    (s i).bill.calls + (s i).pending.toNat + (s i).tickets.left = (p i).limit ∧
    (s i).tickets.used.Nodup := by
  obtain ⟨_,⟨nd,cost⟩,_,count,_⟩ := (foreground_safe p).reachable reach i
  exact ⟨by rw [← count,Nat.add_comm]; exact cost,nd⟩

theorem dispatch_authorized (p : Profile) {s t i id} (reach : Reachable (foreground p) s)
    (send : (foreground p).step s (i,.send id) t) :
    Session.Permit {(p i) with owner := i} (s i) (.send id) ∧
    ∀ j, j ≠ i → t j = s j :=
  ⟨(foreground_safe p).dispatch reach send,send.2⟩

theorem objective_preserved (p : Profile) {s} (reach : Reachable (foreground p) s) (i : Nat) :
    (s i).goal.objective = (p i).objective ∧ (s i).goal.budget = (p i).budget := by
  let projection := (focus (localMachine p) i).compose (Session.goals {(p i) with owner := i})
  have valid := (Session.goal_safe _).reachable (projection.reachable reach)
  exact ⟨valid.1,valid.2.1⟩

theorem foreground_balanced (p : Profile) {s} (reach : Reachable (foreground p) s) (i : Nat) :
    Session.Balanced (s i) :=
  Session.balanced _ ((focus (localMachine p) i).reachable reach)

end Coder.System
