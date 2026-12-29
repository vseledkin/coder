import Coder.System.Levels
import Coder.Spending

/-! One foreground objective per interactive session. Token limits are not
monetary prices. Counts are normalized at the existing cache partition; an
absent read count uses the conservative upper bound, not a claim of zero hits. -/
namespace Coder.Goal

@[coder_level 0] inductive Status | active | paused | blocked | usageLimited | budgetLimited | complete
  deriving DecidableEq

@[coder_level 1] structure State where
  objective : Nat
  status : Status := .active
  budget : Option Nat := none
  used : Nat := 0
  turn : Nat := 1
  deriving DecidableEq

@[coder_level 0] inductive Update | progress | pause | blocked | complete
  deriving DecidableEq

@[coder_level 0] def units (c : Pricing.Counts) (out : Nat) : Option Nat := do
  let [plain, _, short, extended] ← Pricing.split c | none
  return plain + short + extended + out

@[coder_level 0] theorem cache_partition (c : Pricing.Counts) (out : Nat) (valid : Pricing.Valid c) :
    units c out = some (c.input - c.cached + out) := by
  simp [units, Pricing.valid_split c valid]
  unfold Pricing.Valid at valid
  omega

@[coder_level 0] theorem unknown_reads_bound (c : Pricing.Counts) (out : Nat) (valid : Pricing.Valid c) :
    (units c out).getD 0 ≤ c.input + out := by
  rw [cache_partition _ _ valid]; simp

@[coder_level 1] def settle (g : State) (amount : Option Nat) (u : Update) : State :=
  if g.status ≠ .active then g else
    let used := g.used + amount.getD 0
    let status := if g.budget.any (· ≤ used) then Status.budgetLimited
      else if g.budget.isSome && amount.isNone then .usageLimited
      else match u with
        | .complete => .complete
        | .pause => .paused
        | .blocked => if 3 ≤ g.turn then .blocked else .active
        | .progress => .active
    {g with used, status}

@[coder_level 1] theorem budget_first (g : State) (n cap : Nat) (u : Update) (active : g.status = .active)
    (bounded : g.budget = some cap) (spent : cap ≤ g.used + n) :
    (settle g (some n) u).status = .budgetLimited := by
  simp [settle, active, bounded, spent]

@[coder_level 1] theorem missing_stops (g : State) (cap : Nat) (u : Update) (active : g.status = .active)
    (bounded : g.budget = some cap) : (settle g none u).status ≠ .active := by
  simp [settle, active, bounded]; split <;> simp

theorem stopped (g : State) (h : g.status ≠ .active) (events : List (Option Nat × Update)) :
    events.foldl (fun s e => settle s e.1 e.2) g = g := by
  induction events with
  | nil => rfl
  | cons e es ih => simpa [settle, h] using ih

@[coder_level 1] theorem model_cannot_rewrite (g : State) (n : Option Nat) (u : Update) :
    (settle g n u).objective = g.objective ∧ (settle g n u).budget = g.budget ∧
    g.used ≤ (settle g n u).used := by
  unfold settle; split <;> simp

@[coder_level 1] def reopen (g : State) : State :=
  if g.status = .active then {g with status := .paused} else g

@[coder_level 1] def resume (g : State) : State :=
  if g.status = .complete ∨ g.status = .budgetLimited ∨ g.budget.any (· ≤ g.used) = true
  then g else {g with status := .active, turn := 1}

@[coder_level 1] theorem no_unattended_restart (g : State) : (reopen g).status ≠ .active := by
  unfold reopen; split <;> simp_all

theorem fresh_audit (g : State) (n : Option Nat) (b : g.status = .blocked)
    (room : g.budget.any (· ≤ g.used) = false) :
    (resume g).used = g.used ∧ (settle (resume g) n .blocked).status ≠ .blocked := by
  simp [resume, b, room, settle]
  split <;> grind

def controls : List Nat :=
  let paused := reopen {objective := 1}
  let edited := {paused with objective := 2}
  let done := settle (resume (reopen edited)) (some 27) .complete
  let cleared : Option State := none
  [(paused.status == .paused).toNat, (edited.objective == 2).toNat,
    (done.status == .complete).toNat, cleared.isSome.toNat,
    (cleared.any (·.status == .active)).toNat]

end Coder.Goal

def Coder.goalControls := [Goal.controls]
