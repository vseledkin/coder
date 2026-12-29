import Coder.System.ConsentTrail

/-! Hide non-participants, not failed child actions. This lifts the lock's
no-late-commit result to a send prohibition in the parent for the entire
suffix, including after the same process takes the same descriptor again. -/
namespace Coder.System

@[coder_level 2] theorem Projection.history {S E T F : Type} {m : Machine S E} {n : Machine T F}
    (p : Projection m n) {s t : S} {xs : List E} (run : Execution m (fun e => [e]) s xs t) :
    Execution n (fun f => [f]) (p.state s) (xs.filterMap p.event) (p.state t) := by
  induction run with
  | nil => exact .nil
  | @cons s e u xs t hit _ ih =>
    have sim := p.simulate s e u hit
    cases h : p.event e with
    | none =>
      simp only [h] at sim
      simpa only [List.singleton_append,List.filterMap_cons,h,sim] using ih
    | some f =>
      simp only [h] at sim
      simpa only [List.singleton_append,List.filterMap_cons,h] using
        (Execution.cons (observe := fun f => [f]) sim ih)

namespace Authority
open Ownership
variable {c : Context} {seed : GoalResume.Saved} {s t u : Joint} {xs : List Event}

@[coder_level 3] theorem idle_suffix (reach : Reachable (system c seed) s)
    (idle : s.env.lock.core.held = none) (past : c.owner.lease.epoch ≤ s.env.lock.core.epoch)
    (run : Trace c seed s xs t) :
    held c t.env = false ∧ authority t.writer.selection = none ∧
    (∀ cap q, issue t.writer cap q = none) ∧ (∀ x, launch t.writer x = none) ∧
    ∀ o a, consent c t o a = t := by
  have prev : Valid c s := (safe c seed).reachable reach
  have ok : Valid c t := (safe c seed).reachable (run.reachable reach)
  have tail : LockIdentity.Trace c.owner.descriptor c.config seed s.env.lock
      (xs.filterMap lockLabel) t.env.lock := (lockView c seed).history run
  let probe := GoalResume.Restart.mk false 1 44 none (GoalResume.billed .pause 2)
  have stale := LockIdentity.no_late _ _ _ prev.2.1 idle _ past tail probe
  have lost : held c t.env = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have pay := (LockIdentity.committed_iff _ _ ok.2.1 c.owner.lease probe).mpr
      (beq_iff_eq.mp yes)
    rw [stale] at pay
    cases pay
  have revoked : authority t.writer.selection = none := by
    simp [authority,ok.2.2.2,policy,lost]
  refine ⟨lost,revoked,fun cap q => ?_,fun x => ?_,fun o a => by simp [consent,lost]⟩
  · simp [issue,revoked]
  · cases h : launch t.writer x with
    | none => rfl
    | some v =>
      have eq := (waiting ok.1 h).2.2.2
      rw [revoked] at eq
      cases eq

@[coder_level 3] theorem release (reach : Reachable (system c seed) s)
    (w : Lease.Writer) (owns : s.env.lock.core.held = some w) (key : w.key = c.owner.lease)
    {r : Option Policy} (drop : Step c s (.lock (.idle w.key) (.lease .abandoned) r) u)
    (run : Trace c seed u xs t) : authority t.writer.selection = none ∧
    (∀ x, launch t.writer x = none) := by
  have ok : Valid c s := (safe c seed).reachable reach
  have eq : LockIdentity.apply c.owner.descriptor c.config s.env.lock (.idle w.key) =
      (.lease .abandoned,u.env.lock) := (lockView c seed).simulate s
        (.lock (.idle w.key) (.lease .abandoned) r) u drop
  have free : u.env.lock.core.held = none := by
    rw [← show (LockIdentity.apply _ _ _ _).2 = u.env.lock from congrArg Prod.snd eq]
    simp [LockIdentity.apply,LockIdentity.finish,Lease.apply,owns]
  have past : c.owner.lease.epoch ≤ u.env.lock.core.epoch := by
    rw [← show (LockIdentity.apply _ _ _ _).2 = u.env.lock from congrArg Prod.snd eq,← key]
    simp [LockIdentity.apply,LockIdentity.finish,Lease.apply,owns,(ok.2.1.1.2 w owns).2]
  have lost := idle_suffix (Reachable.next (t := u) (e := Event.lock (.idle w.key) (.lease .abandoned) r) reach drop) free past run
  exact ⟨lost.2.1,lost.2.2.2.1⟩

end Authority
end Coder.System
