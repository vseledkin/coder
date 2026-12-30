import Coder.System.TaskCommit

/-! A summary debit is already accepted when its transcript is installed.
The task's rollback-copy failure is *not* a second summary submission.
The projected cost and protected quote are supplied, not estimated here. -/
namespace Coder.System.TaskLedger
open TaskCommit SessionEconomics

@[coder_level 2] def install (prior : Version) (next : CheckpointGate.Image)
    (call : Accounting.Call) (counts : Counts) (before after : Nat) : Version :=
  { image := next, bill := Accounting.record prior.bill call
    economics := finish (accept prior.economics (ticket prior.economics) counts call.charge)
      before after }

variable (prior : Version) (next : CheckpointGate.Image) (call : Accounting.Call)
  (counts : Counts) (before after : Nat)

-- The version persisted immediately before this operation can be the
-- post-debit, pre-installation version. Do not charge it again on repair.
@[coder_level 3] theorem retained (saved : Option Version) (cuts : List Cut) (route other : Nat) :
    let y := install prior next call counts before after
    let d := cuts.foldl reload (publish .task saved y .second)
    let loaded := load (save y.economics route) other
    d.metadata = some y ∧ (reload d .done).metadata = some y ∧
    y.bill.calls = prior.bill.calls + 1 ∧
    prior.bill.cost + prior.bill.extra + max (call.charge.getD 0) call.quote ≤
      y.bill.cost + y.bill.extra ∧
    loaded.completed = prior.economics.completed + 1 ∧
    loaded.removed = prior.economics.removed + (before - after) ∧
    loaded.counts = merge prior.economics.counts counts ∧
    loaded.spent = accumulate prior.economics.spent call.charge ∧
    accept loaded (ticket prior.economics) counts call.charge = loaded := by
  intro y d loaded
  obtain ⟨m,_,safe⟩ := visible saved y cuts
  have done : reload d .done = clean (some y) := complete safe
  refine ⟨m, by rw [done]; rfl, rfl, Accounting.quote_floor _ _, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [loaded, y, install, save, load, finish, accept, request, ticket]


-- Correct billing totals alone cannot detect publishing the pre-install
-- metadata after the replacement. The completed counter always separates it.
@[coder_level 3] theorem stale_snapshot (cuts : List Cut) :
    let y := install prior next call counts before after
    let old := {y with economics := accept prior.economics (ticket prior.economics) counts call.charge}
    let d := cuts.foldl reload (publish .task (some old) y .second)
    d.metadata.map (·.bill) = some old.bill ∧
    d.metadata.map (·.economics.spent) = some old.economics.spent ∧
    d.metadata.map (·.economics.completed) ≠ some old.economics.completed := by
  intro y old d
  have h : d.metadata = some y := (visible (some old) y cuts).1
  rw [h]
  exact ⟨rfl, rfl, fun e => Nat.succ_ne_self _ (Option.some.inj e)⟩


-- A committed checkpoint and an outstanding pending file. Raw images
-- stand for exact bytes. This is the selection BEFORE checkpoint repair,
-- stale-pending cleanup or external-edit parsing, not a merge procedure.
-- None refuses the open; the caller keeps both files and the raw input.
@[coder_level 2] def selectImage (d : Disk) (pending : Bool) : Option Disk :=
  match d.staged with
  | none => some d
  | some (old,v) =>
    if d.raw = none ∨ d.raw = old ∨ d.raw = some v.image.items then some d
    else if pending then none else some {d with staged := none}

@[coder_level 2] theorem selection (d : Disk) (old : Option (List Nat)) (v : Version)
    (h : d.staged = some (old,v)) :
    (selectImage d true = some d ↔ Compatible d old v) ∧
    (¬ Compatible d old v → selectImage d true = none ∧
      selectImage d false = some {d with staged := none}) := by
  unfold Compatible
  by_cases c : d.raw = none ∨ d.raw = old ∨ d.raw = some v.image.items <;>
    simp [selectImage,h,c]

-- A task installs a paid tail then fails to refresh its rollback copy.
-- The wrong fallback would combine an old transcript with a new bill.
-- Restoring either exact version (or absence) lets normal repair proceed.
@[coder_level 3] theorem conflict (saved y : Version) (foreign : List Nat)
    (different : foreign ≠ saved.image.items) (changed : foreign ≠ y.image.items)
    (missing : saved.good ≠ y.image.items) (tries : Nat) (repairs : List Cut)
    (restored : Option (List Nat))
    (valid : restored = none ∨ restored = some saved.image.items ∨ restored = some y.image.items) :
    let failed := publish .task (some saved) y .second
    let damaged := {failed with raw := some foreign}
    let held := (List.replicate tries ()).foldl
      (fun d _ => (selectImage d true).getD d) damaged
    let recovered := {held with raw := restored}
    selectImage damaged true = none ∧ held = damaged ∧
    held.metadata.map (·.bill) = some y.bill ∧ held.good ≠ some y.image.items ∧
    selectImage recovered true = some recovered ∧
    reload (repairs.foldl reload recovered) .done = clean (some y) := by
  intro failed damaged held recovered
  have stage : damaged.staged = some (some saved.image.items,y) := rfl
  have refuse := ((selection _ _ _ stage).2 (by
    simp [Compatible,damaged,different,changed])).1
  have stay (xs : List Unit) :
      xs.foldl (fun d _ => (selectImage d true).getD d) damaged = damaged := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp only [List.foldl_cons,refuse,Option.getD_none]; exact ih
  have eq : held = damaged := stay _
  have ticket : recovered.staged = some (some saved.image.items,y) := by
    unfold recovered; rw [eq]; exact stage
  have ok : Compatible recovered (some saved.image.items) y := valid
  have safe : Recoverable (some y) recovered := .inr ⟨_,_,rfl,ticket,ok⟩
  refine ⟨refuse,eq,by rw [eq]; rfl,?_,(selection _ _ _ ticket).1.mpr ok,complete ?_⟩
  · rw [eq]; exact fun h => missing (Option.some.inj h)
  · suffices ∀ t, Recoverable (some y) t → Recoverable (some y) (repairs.foldl reload t) from
      this _ safe
    induction repairs with
    | nil => exact fun _ h => h
    | cons k _ ih => exact fun _ h => ih _ (preserve k h)
end Coder.System.TaskLedger
