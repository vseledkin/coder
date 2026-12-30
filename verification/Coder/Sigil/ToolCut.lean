import Coder.System.Levels
import Coder.Journal

/-! A single reserved, complete, permitted tool call and one process exit.
The observer can distinguish start and end events from physical execution.
Recovery uses only the durable checkpoint, never the observer's effect log. -/
namespace Coder.SigilToolCut
open Journal

@[coder_level 0] inductive Point | reserve | start | run | record | finish | post | merge
  deriving DecidableEq

@[coder_level 0] def order := [Point.reserve, .start, .run, .record, .finish, .post, .merge]

@[coder_level 1] structure Snapshot where
  tool : State := {permission := true}
  starts : Nat := 0
  ends : Nat := 0
  posted : Bool := false
  merged : Bool := false

@[coder_level 3] def advance (s : Snapshot) : Point → Snapshot
  | .reserve => {s with tool := step s.tool .reserve}
  | .start => {s with starts := s.starts + 1}
  | .run => {s with tool := step s.tool .launch}
  | .record => {s with tool := step s.tool .record}
  | .finish => {s with ends := s.ends + 1}
  | .post => {s with posted := true}
  | .merge => {s with merged := true}

@[coder_level 3] def cut (n : Nat) : Snapshot := (order.take n).foldl advance {}

-- A matching original billing identity suppresses another debit even if
-- the transcript generation is still current. A stale tail is discarded.
@[coder_level 3] def reopen (s : Snapshot) (grant : Bool) : Snapshot :=
  if s.merged then s else
    {s with tool := step s.tool (.resume grant), posted := true, merged := true}

@[coder_level 0] def recoveredCharge (s : Snapshot) := (!s.merged && !s.posted).toNat

@[coder_level 1] theorem exactly_once (s : Snapshot) (valid : s.merged → s.posted) (grant : Bool) :
    s.posted.toNat + recoveredCharge s = 1 ∧ recoveredCharge (reopen s grant) = 0 := by
  cases s with | mk tool starts ends p m =>
    cases p <;> cases m <;> simp_all [recoveredCharge, reopen]

theorem idempotent (s : Snapshot) (a b : Bool) :
    reopen (reopen s a) b = reopen s a := by
  unfold reopen; split <;> simp_all

@[coder_level 1] theorem never_relaunch (s : Snapshot) (grant : Bool) :
    (reopen s grant).tool.executions = s.tool.executions := by
  unfold reopen; split <;> rfl

theorem unconfirmed (s : State) (h : s.slot = .pending ∨ s.slot = .launched)
    (grant : Bool) (events : List Event) :
    (step s (.resume grant)).slot = .interrupted ∧
    (events.foldl step (step s (.resume grant))).executions = s.executions := by
  exact ⟨by simp [step, h], no_replay s h grant events⟩

@[coder_level 3] theorem boundaries : ∀ n ∈ List.range 7,
    let s := cut (n+1)
    (s.merged → s.posted) ∧ s.ends ≤ s.tool.executions ∧ s.tool.executions ≤ s.starts ∧
    ((reopen s true).tool.slot = .saved ↔ 4 ≤ n + 1) ∧
    ((reopen s true).tool.slot = .interrupted ↔ n + 1 < 4) := by decide

@[coder_level 3] def observe (point : Nat) (grant : Bool) :=
  let s := cut point
  let next := reopen s grant
  [point, 80 + point, s.starts, s.ends, s.tool.executions,
   (next.tool.slot == .saved).toNat, (next.tool.slot == .interrupted).toNat,
   s.posted.toNat + recoveredCharge s, next.starts, next.ends, next.tool.executions,
   s.posted.toNat, s.merged.toNat, (!s.merged).toNat]

@[coder_level 3] def row (point : Nat) := observe point true

-- A host grant is neither needed to merge a reserved tail nor evidence
-- that its output is confirmed. Stale generations bypass the merge.
@[coder_level 1] theorem recovery_independent (point : Nat) (grant : Bool) :
    observe point grant = row point := by
  simp only [row, observe, reopen]
  split <;> rfl

end Coder.SigilToolCut

@[coder_level 3] def Coder.sigilToolCut := (List.range 7).map fun i => SigilToolCut.row (i+1)
