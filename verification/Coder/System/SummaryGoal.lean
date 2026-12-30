import Coder.System.SummaryAttempts
import Coder.Goal

/-! Opening a saved session with a single outstanding compaction intent.
The foreground timer is absent. Billing must still see the original status
before Goal.reopen parks an active objective. No tool tail or fork. -/
namespace Coder.System.SummaryGoal
open SummaryAttempts

@[coder_level 1] structure Saved where
  disk : Disk
  goal : Goal.State
  estimated : Bool

def recover (x : Saved) : Saved :=
  let owed := x.disk.pending.isSome && x.goal.status == .active
  let charged := if owed then Goal.settle x.goal none .progress else x.goal
  ⟨reopen x.disk, Goal.reopen charged, x.estimated || owed⟩

@[coder_level 2] theorem stable (x : Saved) : recover (recover x) = recover x := by
  have hp := (closed x.disk).1
  have hd : reopen (reopen x.disk) = reopen x.disk := repeated x.disk 1
  have park (g : Goal.State) : Goal.reopen (Goal.reopen g) = Goal.reopen g := by
    exact ite_eq_right (Goal.no_unattended_restart g)
  simp [recover,hp,hd,park]

@[coder_level 2] theorem repeated_open (x : Saved) (n : Nat) :
    (List.range n).foldl (fun a _ => recover a) (recover x) = recover x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,List.foldl_append,ih]; exact stable x

@[coder_invariant] def Reconciled (m : Compaction.Meter) (s : Stamp) (g : Goal.State)
    (prior : Bool) (y : Saved) : Prop :=
  Accounted m s .uncertain y.disk ∧ y.goal.objective = g.objective ∧ y.goal.budget = g.budget ∧
  y.goal.used = g.used ∧ y.goal.status ≠ .active ∧ y.estimated = (prior || g.status == .active) ∧
  (g.status ≠ .active → y.goal = g) ∧
  (g.status = .active → y.goal.status = match g.budget with
    | none => .paused
    | some cap => if cap ≤ g.used then .budgetLimited else .usageLimited)

theorem reconcile (m : Compaction.Meter) (s : Stamp) (g : Goal.State) (prior : Bool) :
    Reconciled m s g prior (recover ⟨reserve m s,g,prior⟩) := by
  refine ⟨?_,?_⟩
  · exact accounted m s .uncertain
  · by_cases a : g.status = .active
    · cases b : g.budget with
      | none => simp [recover,reserve,Goal.settle,Goal.reopen,a,b]
      | some cap =>
        by_cases over : cap ≤ g.used <;> simp [recover,reserve,Goal.settle,Goal.reopen,a,b,over]
    · simp [recover,reserve,Goal.reopen,a,beq_iff_eq]

@[coder_level 0] def snapshot (x : Saved) : List Nat :=
  let status := match x.goal.status with | .paused => 0 | .usageLimited => 1 | _ => 2
  [status,x.goal.used,x.estimated.toNat,x.disk.meter.calls,x.disk.meter.calls - initial.calls,
    x.disk.meter.known.toNat,x.disk.log.length]

@[coder_level 1] def fixture (status : Goal.Status) (budget : Option Nat) : Saved :=
  ⟨reserve initial sample,{objective := 18,status,budget,used := 13},false⟩

@[coder_level 3] theorem witnesses :
    (recover (fixture .active (some 40))).goal.status = .usageLimited ∧
    (recover (fixture .paused (some 40))).estimated = false ∧
    (recover (fixture .active none)).goal.status = .paused := by decide

@[coder_level 3] def row (i : Nat) (status : Goal.Status) (cap : Option Nat) :=
  let y := recover (fixture status cap)
  [i] ++ snapshot y ++ snapshot (recover y)

end Coder.System.SummaryGoal

open Coder.System.SummaryGoal in
@[coder_level 3] def Coder.summaryGoalRecovery :=
  [row 0 .active (some 40),row 1 .paused (some 40),row 2 .active none]
