import Coder.System.ViewRecall
import Coder.System.Session

/-! A paid, tool-free Hybrid marker opens one replay window. The marker is
already accepted locally. The next dispatch still needs the user's cap and
turn allowance. Restrict this window to a stable handoff (no intervening
accepted edits or steering); the source is the current transcript, not an
archive. The provider may reject a locally fitting request. -/
namespace Coder.System.RecallWindow
open Session (Receipt)
open SigilCompaction (Context Trigger eligible)

@[coder_level 1] structure Book where
  ledger : Accounting.Ledger
  journal : List (Nat × Receipt)

@[coder_level 2] def post (b : Book) (r : Receipt) : Book :=
  ⟨Accounting.record b.ledger r.call,b.journal ++ [(b.ledger.calls + 1,r)]⟩

@[coder_level 1] structure Gate where
  cap : Option Nat
  turns : Nat
  live : Bool
  limit : Option Nat
  size : Nat

@[coder_level 2] def allowed (b : Book) (g : Gate) : Bool :=
  let l := b.ledger
  g.live && g.turns > 0 && Spending.policy g.cap (Accounting.publish l.priced (l.cost + l.extra)) == .allow

@[coder_level 1] def fits (g : Gate) := g.limit.all (g.size ≤ ·)

@[coder_level 1] inductive Phase where
  | pending | waiting | refused | localFull | remoteFull | paidFailure | decoded
  deriving DecidableEq

@[coder_level 1] structure State where
  book : Book
  source : List Nat
  phase : Phase := .pending
  wire : Option (List Nat) := none

-- Recognition and posting of a first marker are one boundary. A later
-- marker does not open a window; its normal reply path is outside here.
@[coder_level 3] def openWindow (before : Book) (full : List Nat) (id : Nat) (r : Receipt)
    (used marker : Bool) (spans : List ContextPolicies.Entry) : Option State :=
  if SigilProjection.mayRecall used marker && spans.any (·.memory) then
    some {book := post before r, source := full ++ [id]}
  else none

@[coder_level 1] inductive Action where
  | prepare (gate : Gate)
  | bareOverflow
  | report (reply : Receipt) (decoded : Bool)

@[coder_level 3] def step (s : State) : Action → State
  | .prepare g =>
    if s.phase != .pending then s
    else if !allowed s.book g then {s with phase := .refused}
    else if !fits g then {s with phase := .localFull}
    else {s with phase := .waiting,wire := some s.source}
  | .bareOverflow => if s.phase == .waiting then {s with phase := .remoteFull} else s
  | .report r ok => if s.phase == .waiting then
      {s with book := post s.book r, phase := if ok then .decoded else .paidFailure}
    else s

-- Project onto the existing compaction gate, before and after transport.
-- The consumed marker latch is not itself a permanent checkpoint policy.
@[coder_level 2] def routing (s : State) (base : Context) :=
  if s.phase == .decoded then SigilCompaction.update base .decoded
  else {base with mode := .checkpoint}

variable {s t : State} {b : Book} {full : List Nat} {id : Nat} {r : Receipt}
  {used marker : Bool} {spans : List ContextPolicies.Entry}

@[coder_level 3] theorem recognized (hit : openWindow b full id r used marker spans = some s) :
    used = false ∧ marker = true ∧ (∃ e ∈ spans, e.memory = true) ∧
    s = {book := post b r, source := full ++ [id]} ∧
    ∀ next, openWindow s.book s.source id r true next spans = none := by
  unfold openWindow at hit
  split at hit
  · rename_i check; cases hit
    simp only [Bool.and_eq_true,SigilProjection.mayRecall,Bool.not_eq_true',List.any_eq_true] at check
    exact ⟨check.1.2,check.1.1,check.2,rfl,by simp [openWindow,SigilProjection.mayRecall]⟩
  · contradiction

@[coder_level 3] theorem pending_pin (closed : s.phase ≠ .decoded) (base : Context)
    (why : Trigger) (background : why ≠ .manual) (u : Billing.Unresolved) (tasks : List Nat) :
    SigilCompaction.preflight (routing s base) why u tasks = false ∧
    ∀ outcome, SigilCompaction.rustOverflow (routing s base) outcome = .pinnedOverflow ∧
      SigilCompaction.graphOverflow (routing s base) outcome = .pinnedOverflow := by
  have pin : (routing s base).mode = .checkpoint := by simp [routing,closed]
  simp [SigilCompaction.preflight,SigilCompaction.pinned _ _ pin background,
    SigilCompaction.overflow_agrees,SigilCompaction.rustOverflow,pin]

@[coder_level 3] theorem rearmed (done : s.phase = .decoded) (base : Context)
    (normal : base.mode = .projected) : eligible (routing s base) .overflow = true := by
  simp [routing,done,SigilCompaction.eligible,SigilCompaction.update,normal]

@[coder_level 3] theorem admitted {g : Gate} (fresh : s.wire = none)
    (sent : (step s (.prepare g)).wire = some full) :
    s.phase = .pending ∧ full = s.source ∧ allowed s.book g ∧ fits g ∧
    (step s (.prepare g)).book = s.book := by
  simp only [step] at sent ⊢; split at sent
  · simp [fresh] at sent
  · rename_i h; rw [ite_eq_right h]; split at sent
    · simp [fresh] at sent
    · rename_i k; rw [ite_eq_right k]; split at sent
      · simp [fresh] at sent
      · rename_i j; rw [ite_eq_right j]; simp at h k j sent
        exact ⟨h,sent.symm,k,j,rfl⟩

@[coder_level 3] theorem terminal (a : Action) (p : s.phase ≠ .pending) (w : s.phase ≠ .waiting) :
    step s a = s := by cases a <;> simp [step,p,w]

@[coder_level 3] theorem sealed_run (xs : List Action) (p : s.phase ≠ .pending) (w : s.phase ≠ .waiting) :
    xs.foldl step s = s := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.foldl_cons,terminal a p w,ih]

@[coder_level 3] theorem refuses (ready : s.phase = .pending) (g : Gate) (xs : List Action)
    (no : allowed s.book g = false ∨ fits g = false) :
    let t := xs.foldl step (step s (.prepare g))
    t.book = s.book ∧ t.source = s.source ∧ t.wire = s.wire ∧
      t.phase = (if allowed s.book g then .localFull else .refused) := by
  intro t
  have endState : t = step s (.prepare g) := by
    apply sealed_run <;> simp [step,ready] <;> split <;> simp_all
  rw [endState]; cases k : allowed s.book g <;> simp_all [step]

@[coder_level 3] theorem bare (flight : s.phase = .waiting) (xs : List Action) :
    xs.foldl step (step s .bareOverflow) = {s with phase := .remoteFull} := by
  simp only [step,flight,beq_self_eq_true,↓reduceIte]
  exact sealed_run _ (by simp) (by simp)

@[coder_level 3] theorem charged (flight : s.phase = .waiting) (reply : Receipt) (ok : Bool) (xs : List Action) :
    xs.foldl step (step s (.report reply ok)) =
      {s with book := post s.book reply,phase := if ok then .decoded else .paidFailure} := by
  cases ok <;> simp [step,flight] <;> exact sealed_run _ (by simp) (by simp)
end Coder.System.RecallWindow
