import Coder.System.PickRepair

/-! Recovery from a missing lock path depends on a second, distinct
observation: absence of the session directory. No progress or snapshot
atomicity assumption between the two. Replacement is supplied only after
successful creation of a separate native chat. -/
namespace Coder.System.PickReplace
open PickLock PickReclaim

@[coder_level 1] structure Replacement where
  interactive : Bool
  absent : Bool
  created : Option (List String)

@[coder_level 2] def replacement (v : LockIdentity.Result) (y : Replacement) :=
  match v with
  | .lease _ => none
  | _ => if y.interactive && y.absent then y.created else none

@[coder_level 2] def recover (fd : LockIdentity.Identity) (c : Session.Config) (s : Refresh.State)
    (pid : Nat) (sample : LockIdentity.Sample) (x : Refresh.Checks) (y : Replacement)
    (u : Screen) (i : Input) (r : Render) :=
  let v := (LockIdentity.apply fd c s.lock (.reclaim pid sample)).1
  match replacement v y with
  | some h => driver u i (some (.removed h)) r
  | none => handle u i r (claim fd c s pid sample x).1

variable {fd : LockIdentity.Identity} {s : Refresh.State} {pid : Nat}
  {x : Refresh.Checks} {seed : GoalResume.Saved}

@[coder_level 2] theorem missing (c : Session.Config) (fd : LockIdentity.Identity)
    (free : s.lock.core.held = none) (pid : Nat) (y : Replacement) (h : List String) :
    replacement (LockIdentity.apply fd c s.lock (.reclaim pid .missing)).1 y = some h ↔
      y.interactive ∧ y.absent ∧ y.created = some h := by
  simp [LockIdentity.apply,free,replacement]; grind

@[coder_level 3] theorem removed (c : Session.Config) (fd : LockIdentity.Identity)
    (free : s.lock.core.held = none) (pid : Nat) (x : Refresh.Checks) (h : List String)
    (u : Screen) (p : Choice) (r : Render) :
    Refresh.Step fd c s (.reclaim pid .missing .missing) s ∧
    recover fd c s pid .missing x ⟨true,true,some h⟩ u ⟨command p,some p⟩ r =
      ({u with side := .native,history := h},none) := by
  have miss : LockIdentity.apply fd c s.lock (.reclaim pid .missing) = (.missing,s.lock) := by
    simp [LockIdentity.apply,free]
  refine ⟨.miss miss,?_⟩
  unfold recover; rw [miss]; rfl

@[coder_level 3] theorem busy (c : Session.Config) (fd : LockIdentity.Identity)
    (held : s.lock.core.held.isSome) (pid : Nat) (sample : LockIdentity.Sample)
    (x : Refresh.Checks) (y : Replacement) (u : Screen) (p : Choice) (r : Render) :
    recover fd c s pid sample x y u ⟨command p,some p⟩ r = (u,none) := by
  have same : LockIdentity.apply fd c s.lock (.reclaim pid sample) = (.lease .busy,s.lock) := by
    simp [LockIdentity.apply,held]
  unfold recover; rw [same]; exact (conflict held fd c pid sample x u p r).2.2

@[coder_level 3] theorem original {c : Session.Config} {sample : LockIdentity.Sample}
    {y : Replacement} {u : Screen} {i a : Input} {r : Render} {side : Side}
    (reach : Reachable (Refresh.system fd c seed) s)
    (coherent : ∀ k, Refresh.Coherent (Refresh.claimed fd s k) k
      (LeaveLease.status (Refresh.claimed fd s k) k x))
    (send : (recover fd c s pid sample x y u i r).2 = some (side,a)) :
    let t := (claim fd c s pid sample x).2
    side = u.side ∧ a = i ∧ sample = .path fd ∧
      Reachable (Refresh.system fd c seed) t ∧ ∃ k, k.process = pid ∧
      t.gate = .ready k ∧ t.lock.evidence = some (k,fd) ∧
      t.localView pid = ⟨s.lock.core.disk,false⟩ := by
  simp only [recover] at send; split at send
  · simp [driver] at send
  · exact forwarded reach coherent send

end Coder.System.PickReplace
