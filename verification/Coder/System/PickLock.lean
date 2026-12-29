import Coder.System.PickReclaim
import Coder.System.LeaveLease

/-! Idle text-only picker submission from an existing chat. Lock contention
precedes refresh. Invalid configuration is recoverable; other failures and
replacement chats are outside this evaluator. No release inside dispatch. -/
namespace Coder.System.PickLock
open PickReclaim

@[coder_level 2] inductive Decision where
  | busy | invalid | stop | ready (key : Lease.Key)
  deriving DecidableEq

@[coder_level 2] def claim (fd : LockIdentity.Identity) (c : Session.Config) (s : Refresh.State)
    (pid : Nat) (sample : LockIdentity.Sample) (x : Refresh.Checks) : Decision × Refresh.State :=
  match (LockIdentity.apply fd c s.lock (.reclaim pid sample)).1 with
  | .lease .busy => (.busy,s)
  | .lease (.acquired k) =>
    let u := Refresh.claimed fd s k
    let o := LeaveLease.status u k x
    let result := match o with
      | .current | .reloaded => Decision.ready k
      | .invalidConfig => .invalid
      | _ => .stop
    (result,Refresh.updated u k o)
  | _ => (.stop,s)

@[coder_level 2] def handle (s : Screen) (i : Input) (r : Render) : Decision → Screen × Option (Side × Input)
  | .stop => (s,none)
  | .busy => driver s i (some .busy) r
  | .invalid => driver s i (some .invalid) r
  | .ready _ => driver s i none r

variable {fd : LockIdentity.Identity} {c : Session.Config} {s : Refresh.State} {pid : Nat}
  {sample : LockIdentity.Sample} {x : Refresh.Checks} {seed : GoalResume.Saved}

@[coder_level 3] theorem conflict (held : s.lock.core.held.isSome) (fd : LockIdentity.Identity)
    (c : Session.Config) (pid : Nat) (sample : LockIdentity.Sample) (x : Refresh.Checks)
    (u : Screen) (p : Choice) (r : Render) :
    let z := claim fd c s pid sample x
    z = (.busy,s) ∧ Refresh.Step fd c s (.reclaim pid sample (.lease .busy)) z.2 ∧
      handle u ⟨command p,some p⟩ r z.1 = (u,none) := by
  have hit : LockIdentity.apply fd c s.lock (.reclaim pid sample) = (.lease .busy,s.lock) := by
    simp [LockIdentity.apply,held]
  simp only [claim,hit]
  exact ⟨trivial,Refresh.Step.miss hit,rfl⟩

@[coder_level 3] theorem acquired {k : Lease.Key}
    (ok : (claim fd c s pid sample x).1 = .ready k) :
    let u := Refresh.claimed fd s k
    s.lock.core.held = none ∧ sample = .path fd ∧ k = ⟨pid,s.lock.core.epoch+1⟩ ∧
    (claim fd c s pid sample x).2 = Refresh.updated u k (LeaveLease.status u k x) ∧
    (claim fd c s pid sample x).2.gate = .ready k := by
  cases held : s.lock.core.held with
  | some w => simp [claim,LockIdentity.apply,held] at ok
  | none =>
    cases sample with
    | path path =>
      by_cases eq : path.dev = fd.dev ∧ path.ino = fd.ino
      · have same : path = fd := by cases path; cases fd; simp_all
        subst path
        simp only [claim,LockIdentity.apply,held,Option.isSome_none,Bool.false_eq_true,↓reduceIte,
          and_self] at ok ⊢
        cases h : LeaveLease.status (Refresh.claimed fd s ⟨pid,s.lock.core.epoch+1⟩)
          ⟨pid,s.lock.core.epoch+1⟩ x <;> simp [h] at ok <;> subst k <;>
            simp [h,Refresh.updated,Refresh.State.put]
      · simp [claim,LockIdentity.apply,held,eq] at ok
    | _ => simp [claim,LockIdentity.apply,held] at ok

@[coder_level 3] theorem forwarded {u : Screen} {i : Input} {r : Render} {side : Side} {a : Input}
    (reach : Reachable (Refresh.system fd c seed) s)
    (coherent : ∀ k, Refresh.Coherent (Refresh.claimed fd s k) k
      (LeaveLease.status (Refresh.claimed fd s k) k x))
    (send : (handle u i r (claim fd c s pid sample x).1).2 = some (side,a)) :
    let t := (claim fd c s pid sample x).2
    side = u.side ∧ a = i ∧ sample = .path fd ∧
      Reachable (Refresh.system fd c seed) t ∧ ∃ k, k.process = pid ∧
      t.gate = .ready k ∧ t.lock.evidence = some (k,fd) ∧
      t.localView pid = ⟨s.lock.core.disk,false⟩ := by
  cases h : (claim fd c s pid sample x).1 with
  | ready k =>
    simp [h,handle,driver] at send
    obtain ⟨free,exactPath,key,after,gate⟩ := acquired h
    subst k
    let k : Lease.Key := ⟨pid,s.lock.core.epoch+1⟩
    have taken : Reachable (Refresh.system fd c seed) (Refresh.claimed fd s k) :=
      .next (e := Refresh.Event.reclaim pid (.path fd) (.lease (.acquired k))) reach (Refresh.Step.take (fd := fd) (c := c) pid free)
    have path : Reachable (Refresh.system fd c seed) (claim fd c s pid sample x).2 := by
      rw [after]
      exact .next (e := Refresh.Event.refresh k x (LeaveLease.status (Refresh.claimed fd s k) k x)) taken
        (Refresh.Step.refresh (fd := fd) (c := c) x rfl (coherent k))
    have valid : Refresh.Valid fd c (claim fd c s pid sample x).2 := (Refresh.safe fd c seed).reachable path
    refine ⟨send.1.symm,send.2.symm,exactPath,path,k,rfl,gate,?_,?_⟩
    · rw [after]; unfold k; cases LeaveLease.status (Refresh.claimed fd s _) _ x <;> rfl
    · rw [valid.2.2 k gate,after]; cases LeaveLease.status (Refresh.claimed fd s _) _ x <;> rfl
  | _ => simp [h,handle,driver] at send

end Coder.System.PickLock
