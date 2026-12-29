import Coder.System.DirtyRefresh

/-! Project a pending turn to the lease's *logical* saved snapshot by
normalizing it. This does not publish the snapshot: a failed guarded load
must still deny commits. The model list is supplied independently for the
existing run, followed by the actual charged model. -/
namespace Coder.System.DirtyRefresh
open Recovery

variable (j : Job) (cut : Cut) (models : List Nat) (model : Nat)

@[coder_level 3] def snapshot : GoalResume.Saved :=
  ⟨(reopen j (interrupt j cut)).session,0,models ++ [model]⟩

@[coder_level 3] theorem consistent (p : DeferredGoal.Pending j)
    (recorded : models.length = j.source.bill.calls) :
    GoalResume.Consistent j.config (snapshot j cut models model) := by
  have d := durable j cut p.reach p.owed
  refine ⟨?_,d.1.1,balanced j cut p.reach p.owed,?_⟩
  · simp [snapshot,normalize,settled,park,Session.posted]
  · simp [snapshot,GoalResume.calls,normalize,settled,park,Session.posted,recorded,Accounting.record]

variable (fd : LockIdentity.Identity) (s : Refresh.State) (k : Lease.Key)
  (checkpoint : Bool) (x : Refresh.Checks)

@[coder_level 2] def tested (d : Disk) : Refresh.Checks :=
  {x with revision := x.revision.map fun eq => eq && !d.pending && !checkpoint}

@[coder_level 3] theorem checked (d : Disk) (pending : d.pending)
    (waiting : s.gate = .checking k) :
    let o := check d checkpoint (s.localView k.process).force x
    Refresh.Step fd j.config s (.refresh k (tested checkpoint x d) o) (Refresh.updated s k o) := by
  apply Refresh.Step.refresh _ waiting
  exact fun bad => False.elim (Bool.noConfusion (pending.symm.trans ((current d _ _ x).mp bad).1))

-- No coherence premise on this process's cached view. A successful commit
-- after checking this disk can use only the recovered snapshot, and only
-- the exact writer whose descriptor survived reacquisition.
@[coder_level 3] theorem author (p : DeferredGoal.Pending j)
    (valid : Refresh.Valid fd j.config s) (waiting : s.gate = .checking k)
    (link : s.lock.core.disk = snapshot j cut models model) :
    let d := interrupt j cut
    let o := check d checkpoint (s.localView k.process).force x
    let t := Refresh.updated s k o
    Refresh.Valid fd j.config t ∧ t.lock.evidence = some (k,fd) ∧
    ∀ key e u, Refresh.Step fd j.config t (.commit key e) u →
      key = k ∧ o = .reloaded ∧
      (t.localView key.process).saved.state = (settled j cut).session ∧
      u.lock.core.disk = GoalResume.restart j.config (snapshot j cut models model) e ∧
      Durable j (settled j cut) ∧ Session.Balanced (settled j cut).session := by
  intro d o t
  have owed : d.pending = true := by cases cut <;> rfl
  have step := checked j fd s k checkpoint x d owed waiting
  have under := Refresh.under_lock fd j.config valid step
  have ok : Refresh.Valid fd j.config t :=
    ((Refresh.safe fd j.config s.lock.core.disk).transition _ _ _ valid step).2
  refine ⟨ok,under.2.1 ▸ under.1,?_⟩
  intro key e u commit
  obtain ⟨_,proof,cache,final,_⟩ := Refresh.latest fd j.config ok commit
  have eq : t.lock = s.lock := under.2.1
  have ident : key = k := by rw [eq,under.1] at proof; exact (Prod.mk.inj (Option.some.inj proof)).1.symm
  have load : o = .reloaded := by
    have notCurrent : o ≠ .current := fun h => by
      have bad := ((current d checkpoint (s.localView k.process).force x).mp h).1
      simp [owed] at bad
    apply Classical.byContradiction
    intro bad
    exact (Refresh.refused fd j.config step ⟨notCurrent,bad⟩).2.2.2.2 key e |>.2 u commit
  rw [eq,link] at cache
  rw [cache] at final
  refine ⟨ident,load,?_,final,?_,?_⟩
  · rw [cache]; simp [snapshot,normalize]
  · rw [← normalize]; exact durable j cut p.reach p.owed
  · rw [← normalize]; exact balanced j cut p.reach p.owed

-- A positive execution from initialization, not just a restriction on
-- hypothetical commits. The restart attempt may itself deny a send.
@[coder_level 3] theorem reclaimed (p : DeferredGoal.Pending j)
    (recorded : models.length = j.source.bill.calls) (i : Nat) (e : GoalResume.Restart) :
    let seed := snapshot j cut models model
    let key : Lease.Key := ⟨i,1⟩
    let x := tested checkpoint {} (interrupt j cut)
    ∃ u, Refresh.Trace fd j.config seed (Refresh.initial seed)
      [.reclaim i (.path fd) (.lease (.acquired key)),.refresh key x .reloaded,.commit key e] u ∧
      u.lock.core.disk = GoalResume.restart j.config seed e ∧ Refresh.Valid fd j.config u ∧
      u.gate = .free := by
  intro seed key x
  let start := Refresh.initial seed
  let s := Refresh.claimed fd start key
  let t := Refresh.updated s key .reloaded
  let w : Lease.Writer := ⟨key,seed⟩
  let u := Refresh.savedAfter j.config t w e
  have take : Refresh.Step fd j.config start (.reclaim i (.path fd) (.lease (.acquired key))) s :=
    .take i rfl
  have hit : Refresh.Step fd j.config s (.refresh key x .reloaded) t := by
    have owed : (interrupt j cut).pending = true := by cases cut <;> rfl
    have a := checked j fd s key checkpoint {} (interrupt j cut) owed rfl
    have h : check (interrupt j cut) checkpoint (s.localView key.process).force {} = .reloaded := by
      cases cut <;> rfl
    rw [h] at a
    exact a
  have post : Refresh.Step fd j.config t (.commit key e) u := .commit w e rfl rfl
  have run : Refresh.Trace fd j.config seed start
      [.reclaim i (.path fd) (.lease (.acquired key)),.refresh key x .reloaded,.commit key e] u :=
    .cons take (.cons hit (.cons post .nil))
  have reach := run.reachable (.start ⟨rfl,consistent j cut models model p recorded⟩)
  exact ⟨u,run,rfl,(Refresh.safe fd j.config seed).reachable reach,rfl⟩

end Coder.System.DirtyRefresh
