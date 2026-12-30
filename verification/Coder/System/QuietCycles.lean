import Coder.System.IdleClaim

/-! A local rejected input may reclaim and release the lock without
changing the selected record. No intervening commits or reloads. The
cache equality used by the fast refresh is derived at each cut. -/
namespace Coder.System

@[coder_level 1] theorem Execution.append {S E O : Type} {m : Machine S E} {obs : E → List O}
    {s t u xs ys} (a : Execution m obs s xs t) (b : Execution m obs t ys u) :
    Execution m obs s (xs ++ ys) u := by
  induction a with
  | nil => exact b
  | cons hit _ ih => rw [List.append_assoc]; exact .cons hit (ih b)

end Coder.System
namespace Coder.System.Authority.QuietCycles
open GoalResume
variable (fd : LockIdentity.Identity) (c : Session.Config) (d : Saved) (pid n : Nat)

@[coder_level 0] def ticket : Lease.Key := ⟨pid,n+2⟩
@[coder_level 1] def free : Refresh.State :=
  ⟨IdleClaim.vacant d (n+1),(Refresh.initial d).localView,.free⟩
@[coder_level 1] def owned : Refresh.State :=
  ⟨IdleClaim.owned fd d (ticket pid n),(Refresh.initial d).localView,.ready (ticket pid n)⟩
@[coder_level 1] def claims : List Refresh.Event :=
  [.reclaim pid (.path fd) (.lease (.acquired (ticket pid n))),.refresh (ticket pid n) {} .current]
@[coder_level 1] def events : Nat → List Refresh.Event
  | 0 => claims fd pid 0
  | i+1 => events i ++ [.release (ticket pid i)] ++ claims fd pid (i+1)

@[coder_level 2] theorem enter :
    Refresh.Trace fd c d (free d n) (claims fd pid n) (owned fd d pid n) := by
  let s := Refresh.claimed fd (free d n) (ticket pid n)
  have h := Refresh.Step.refresh (fd := fd) (c := c) (s := s)
    (k := ticket pid n) {} rfl (fun _ => rfl)
  exact .cons (Refresh.Step.take pid rfl) (.cons h .nil)

@[coder_level 2] theorem exit :
    Refresh.Step fd c (owned fd d pid n) (.release (ticket pid n)) (free d (n+1)) :=
  .release ⟨ticket pid n,d⟩ rfl

@[coder_level 2] theorem history :
    Refresh.Trace fd c d (IdleClaim.idle d) (events fd pid n) (owned fd d pid n) := by
  induction n with
  | zero => exact IdleClaim.resume fd c d pid
  | succ n ih =>
    rw [events,List.append_assoc]
    exact ih.append (.cons (exit fd c d pid n) (enter fd c d pid (n+1)))

@[coder_level 3] theorem valid (ok : Consistent c d) :
    Refresh.Valid fd c (owned fd d pid n) := by
  have path := (IdleClaim.waiting fd c d pid).append (history fd c d pid n)
  exact (Refresh.safe fd c d).reachable (path.reachable (.start ⟨rfl,ok⟩))

@[coder_level 2] theorem last (i : Nat) (before : i < n) :
    (owned fd d pid n).lock.evidence ≠ some (ticket pid i,fd) ∧
    (owned fd d pid n).lock.core.held.map Lease.Writer.key ≠ some (ticket pid i) := by
  simp only [owned,IdleClaim.owned,ticket,ne_eq,Option.map_some,Option.some.injEq,
    Prod.mk.injEq,Lease.Key.mk.injEq]; omega

end Coder.System.Authority.QuietCycles
