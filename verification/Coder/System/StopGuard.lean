import Coder.System.StopOrder

/-! At a console error under the original lease, the writer still owns an
unposted batch. A failed identity probe or ambiguous transaction may not
select a suffix. A successful reload is not permission to dispatch. Tokens
stand for exact images (and not a proof about hashes or filesystem races). -/
namespace Coder.System.StopGuard
open Recovery LockIdentity

@[coder_level 1] structure Pin where
  folder : Identity
  stateDir : Identity
  session : Nat
  connection : Nat
  config : Nat
  metadata : Nat
  published : Nat
  deriving DecidableEq

@[coder_level 1] structure Readback where
  lock : Sample
  observed : Option Pin
  generation : Nat
  stamp : Option Nat
  last : Option Nat
  checkpoint : Bool
  failed : Bool
  checks : Refresh.Checks

variable (j : Job) (fd : Identity) (pin : Pin) (r : Readback)

@[coder_level 2] def accepts : Bool :=
  decide (r.lock = .path fd ∧ r.observed = some pin ∧ r.generation = j.base.generation ∧
    r.stamp = some j.stamp ∧ r.last ≠ some j.stamp ∧ r.checkpoint = false ∧ r.failed = false)

-- Only a new reader can discharge the outstanding prefix. There is no
-- claim that a failed attempt left the store unchanged. None means that
-- the old writer has no permission to publish another result or note.
@[coder_level 2] def recover (d : Disk) (cancel : Bool) :=
  if accepts j fd pin r then
    (DirtyRefresh.admit j d false true {r.checks with before := false}).map (StopOrder.finish cancel)
  else none

@[coder_level 3] theorem custody (d t : Disk) (cancel : Bool)
    (h : recover j fd pin r d cancel = some t) :
    r.lock = .path fd ∧ r.observed = some pin ∧ r.generation = j.base.generation ∧
    r.stamp = some j.stamp ∧ r.last ≠ some j.stamp ∧ r.checkpoint = false ∧ r.failed = false := by
  unfold recover at h
  split at h
  · rename_i a
    exact of_decide_eq_true a
  · contradiction

@[coder_level 3] theorem settled_once (p : DeferredGoal.Pending j) (cancel : Bool)
    (cut : Cut) (t : Disk) (h : recover j fd pin r (interrupt j cut) cancel = some t) :
    r.checks.sameId ∧ r.checks.sameCwd ∧ r.checks.routePermits ∧ r.checks.meter ∧
    t = StopOrder.note cancel (settled j cut) ∧ t.session.goal.used =
      j.source.goal.used + j.receipt.amount.getD 0 ∧ t.billing.entries = 1 ∧
    t.billing.merged = 1 ∧ Session.Balanced t.session ∧ reopen j t = t := by
  unfold recover at h
  split at h
  · obtain ⟨u,ok,rfl⟩ := Option.map_eq_some_iff.mp h
    have owed : (interrupt j cut).pending = true := by cases cut <;> rfl
    obtain ⟨_,rfl,_,a,b,c,m,_⟩ := DirtyRefresh.barrier j owed ok
    obtain ⟨e,_,_,_,_,_,g,o⟩ := StopOrder.after j cut p cancel
    exact ⟨a,b,c,m,e,g,o⟩
  · contradiction

@[coder_level 3] theorem possible (p : DeferredGoal.Pending j) (cancel : Bool) :
    let r : Readback := ⟨.path fd,some pin,j.base.generation,some j.stamp,none,false,false,{}⟩
    recover j fd pin r (interrupt j .reserved) cancel =
      some (StopOrder.note cancel (settled j .reserved)) := by
  intro r
  have pass : accepts j fd pin r = true := by simp [accepts,r]
  rw [recover,ite_eq_left pass]
  exact congrArg some (StopOrder.after j .reserved p cancel).1

end Coder.System.StopGuard
