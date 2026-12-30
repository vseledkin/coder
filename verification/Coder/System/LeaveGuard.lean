import Coder.Discovery
import Coder.System.Refresh

/-! Returning via a typed native model row from an installed external selection.
Assume successful reclaim and any preliminary reload configuration. Validate at
three cuts: before asking, before detaching, and in the native command.
Restoring the native view precedes any model change. -/
namespace Coder.System.LeaveGuard

@[coder_level 1] structure Pick where
  row : Discovery.Row
  current : Bool

-- Abstract observations of model_scope, revision, permits_refresh and
-- check_credentials. A successful check is not proof of a stable account.
@[coder_level 1] structure Sample where
  observed : Discovery.Scope
  compatible : Bool
  credentials : Bool

@[coder_level 1] def validate (p : Pick) (s : Sample) : Bool :=
  decide (p.row.1 = s.observed ∧ (p.current = false ∨ s.compatible) ∧ s.credentials)

@[coder_level 2] structure Request where
  pick : Pick
  first : Sample
  leave : Bool
  second : Sample
  menu : Bool
  settings : Bool
  configure : Bool
  argument : Nat
  last : Sample

@[coder_level 0] inductive Stop where
  | before | keep | during | menu | settings | configure
  deriving DecidableEq

@[coder_level 1] def stop (x : Request) : Option Stop :=
  if !validate x.pick x.first then some .before
  else if !x.leave then some .keep
  else if !validate x.pick x.second then some .during
  else if !x.menu then some .menu
  else if !x.settings then some .settings
  else if !x.configure then some .configure
  else none

@[coder_level 1] def Allowed (p : Pick) (s : Sample) : Prop :=
  p.row.1.1 = s.observed.1 ∧ p.row.1.2 = s.observed.2 ∧
  (p.current = true → s.compatible = true) ∧ s.credentials = true

@[coder_level 1] theorem allowed (p : Pick) (s : Sample) : validate p s ↔ Allowed p s := by
  simp [validate,Allowed,Prod.ext_iff]; grind

@[coder_level 2] theorem detach (x : Request) : stop x = none ↔
    Allowed x.pick x.first ∧ x.leave ∧ Allowed x.pick x.second ∧ x.menu ∧ x.settings ∧ x.configure := by
  simp [stop,← allowed]; grind

-- We stop at permission to attempt the native model command, not at
-- a successful switch, conversion, inference, or credential transmission.
@[coder_level 1] def command (x : Request) : Option Discovery.Row :=
  if x.argument = x.pick.row.2 && validate x.pick x.last then some x.pick.row else none

@[coder_level 2] theorem attempted (x : Request) (r : Discovery.Row) : command x = some r ↔
    x.pick.row = r ∧ x.argument = r.2 ∧ Allowed x.pick x.last := by
  simp [command,← allowed]; grind

@[coder_level 1] structure Idle where
  force : Bool
  checks : Refresh.Checks
  disk : List Nat

-- Reload can replace the parked record. Read from the actual picker on a
-- current result; text coherence is a separate rely, not implied by metadata.
@[coder_level 2] def read (i : Idle) (n : List Nat) : Option (List Nat) :=
  match Refresh.check i.force i.checks with
  | .current => some n
  | .reloaded => some i.disk
  | _ => none

@[coder_level 2] def Coherent (i : Idle) (n : List Nat) : Prop :=
  Refresh.check i.force i.checks = .current → n = i.disk

@[coder_level 2] theorem latest {i : Idle} {n m : List Nat} (ok : Coherent i n)
    (hit : read i n = some m) : m = i.disk ∧ i.checks.sameId ∧ i.checks.sameCwd := by
  cases h : Refresh.check i.force i.checks with
  | current =>
    have id := (Refresh.current_iff _ _).mp h
    simp [read,h] at hit
    exact ⟨hit ▸ ok h,by grind,by grind⟩
  | reloaded =>
    have reload : Refresh.reload i.checks = .reloaded := by
      unfold Refresh.check at h
      repeat' split at h
      all_goals first | exact h | contradiction
    have id := (Refresh.compatible _).mp reload
    exact ⟨by simpa [read,h,eq_comm] using hit,by grind,by grind⟩
  | _ => simp [read,h] at hit

end Coder.System.LeaveGuard
