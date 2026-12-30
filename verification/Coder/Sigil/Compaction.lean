import Coder.System.Levels
import Coder.Billing

/-! Routing projection of the coding profile. The host resolves policy limits,
projection sizes, journal identities and error classes. These are predicates
about control, not pricing, successful I/O or parsing arbitrary Sigil source. -/
namespace Coder.SigilCompaction

@[coder_level 0] inductive Mode | full | projected | checkpoint
  deriving DecidableEq
@[coder_level 0] inductive Trigger | automatic | overflow | manual
  deriving DecidableEq

-- A successful forced replacement latches recovery until a decoded reply.
-- Manual compaction is a distinct trusted console entry, not a graph fallback.
@[coder_level 1] structure Context where
  mode : Mode
  latched : Bool
  overLimit : Bool
  projectionFits : Bool

@[coder_level 1] def eligible (s : Context) (why : Trigger) : Bool :=
  match why with
  | .manual => true
  | .overflow => s.mode != .checkpoint && !s.latched
  | .automatic => s.mode != .checkpoint && !s.latched && s.overLimit &&
      !(s.mode == .projected && s.projectionFits)

@[coder_level 1] theorem pinned (s : Context) (why : Trigger) (p : s.mode = .checkpoint)
    (automatic : why ≠ .manual) : eligible s why = false := by
  cases why <;> simp_all [eligible]

@[coder_level 1] theorem avoid_summary (s : Context) (p : s.mode = .projected) (fits : s.projectionFits = true) :
    eligible s .automatic = false := by simp [eligible, p, fits]

def preflight (s : Context) (why : Trigger) (u : Billing.Unresolved) (tasks : List Nat) :=
  eligible s why && (why == .manual || Billing.automatic u tasks)

theorem no_automatic_rebill (s : Context) (why : Trigger) (u : Billing.Unresolved)
    (hash id : Nat) (tasks : List Nat) (hit : hash ∈ tasks) (automatic : why ≠ .manual) :
    preflight s why ((hash, id) :: u) tasks = false := by
  simp [preflight, automatic, Billing.block_batch u hash id tasks hit]

@[coder_level 0] inductive Event | forcedReplacement | restoredEdit | automaticReplacement | decoded
  deriving DecidableEq

@[coder_level 1] def update (s : Context) : Event → Context
  | .forcedReplacement => {s with latched := true}
  | .decoded => {s with latched := false}
  | .restoredEdit | .automaticReplacement => s

@[coder_level 2] theorem once_before_decode (s : Context) (es : List Event) (h : .decoded ∉ es) :
    let next := es.foldl update (update s .forcedReplacement)
    eligible next .overflow = false ∧ eligible next .automatic = false := by
  have keep (t : Context) (set : t.latched = true) : (es.foldl update t).latched = true := by
    induction es generalizing t with
    | nil => exact set
    | cons e rest ih =>
      simp at h
      apply ih h.2
      cases e <;> simp_all [update]
  have k := keep (update s .forcedReplacement) rfl
  simp [eligible, k]

@[coder_level 1] theorem decode_rearms (s : Context) (p : s.mode ≠ .checkpoint) :
    eligible (update s .decoded) .overflow = true := by simp [eligible, update, p]

-- Compare the proposed two gates to the existing nested Rust policy, with
-- hard stops (I/O, plan, cancellation, spending) propagated before settlement.
@[coder_level 0] inductive Result | replaced | unchanged | fatal
  deriving DecidableEq
@[coder_level 0] inductive Exit | pinnedOverflow | contextFull | nextIteration | stopped
  deriving DecidableEq

@[coder_level 1] def rustOverflow (s : Context) (result : Result) : Exit :=
  if s.mode = .checkpoint then .pinnedOverflow
  else if s.latched then .contextFull
  else match result with
    | .replaced => .nextIteration
    | .unchanged => .contextFull
    | .fatal => .stopped

@[coder_level 1] def graphOverflow (s : Context) (result : Result) : Exit :=
  if eligible s .overflow then
    match result with
    | .fatal => .stopped
    | .unchanged => .contextFull
    | .replaced => .nextIteration
  else if s.mode = .checkpoint then .pinnedOverflow else .contextFull

theorem overflow_agrees (s : Context) (r : Result) : graphOverflow s r = rustOverflow s r := by
  obtain ⟨mode, latched, over, fits⟩ := s
  cases mode <;> cases latched <;> cases r <;> rfl

-- Include all summary chunks in the existing billing model. A failure,
-- concurrent transcript edit or non-reducing summary cannot replace history.
@[coder_level 2] theorem preserve_history (b : Compaction.Batch) (cap : Option Nat) (parts : List Compaction.Part)
    (unchanged smaller : Bool) (old new : List Nat)
    (blocked : (parts.foldl (Compaction.step cap) b).usable = false ∨
      unchanged = false ∨ smaller = false) :
    let after := parts.foldl (Compaction.step cap) b
    after.meter.turns = b.meter.turns ∧
    Compaction.replace after unchanged smaller old new = old := by
  exact ⟨(Compaction.batch_counts cap b parts).1, Compaction.preserve _ _ _ _ _ blocked⟩

-- Exact source regression check, not a claim about parsing or the whole graph.
@[coder_level 0] def source := "    overflow.pinned   -> fail PinnedOverflow
    overflow.repeat   -> fail ContextFull
    overflow.recover  -> forced
    forced.done       -> recover
    recover.unchanged -> fail ContextFull
    recover.replaced  -> turn
"

end Coder.SigilCompaction
