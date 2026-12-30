import Coder.System.PickLock

/-! One rejected model choice and a later independent submission by the
same terminal. No intervening writers. Reacquisition samples the original
lock; the second configuration can differ in arbitrary ways. -/
namespace Coder.System.PickRepair
open PickLock PickReclaim

@[coder_level 1] def key (s : Refresh.State) (pid : Nat) : Lease.Key :=
  ⟨pid,s.lock.core.epoch+1⟩

@[coder_level 2] def idle (s : Refresh.State) := Refresh.close s s.lock.core.disk

variable {fd : LockIdentity.Identity} {s : Refresh.State} {pid : Nat}
  {x : Refresh.Checks} {seed : GoalResume.Saved}

@[coder_level 3] theorem invalid (c : Session.Config) (free : s.lock.core.held = none)
    (bad : Refresh.check (s.localView pid).force x = .invalidConfig)
    (u : Screen) (p : Choice) (r : Render) (fd : LockIdentity.Identity) :
    let z := claim fd c s pid (.path fd) x
    z.1 = .invalid ∧ handle u ⟨command p,some p⟩ r z.1 = (u,none) ∧
    z.2.gate = .blocked (key s pid) ∧ (idle z.2).localView pid =
      {s.localView pid with force := true} ∧ (idle z.2).lock.core.disk = s.lock.core.disk ∧
    (idle z.2).lock.core.epoch = s.lock.core.epoch+1 := by
  simp [claim,LockIdentity.apply,free,LeaveLease.status,Refresh.claimed,bad,
    handle,driver,Refresh.updated,Refresh.State.put,idle,Refresh.close,key] <;> rfl

@[coder_level 3] theorem released {c : Session.Config}
    (reach : Reachable (Refresh.system fd c seed) s) (free : s.lock.core.held = none)
    (bad : Refresh.check (s.localView pid).force x = .invalidConfig) :
    Reachable (Refresh.system fd c seed) (idle (claim fd c s pid (.path fd) x).2) := by
  let k := key s pid
  let t := Refresh.claimed fd s k
  have a : Reachable (Refresh.system fd c seed) t :=
    .next (e := Refresh.Event.reclaim pid (.path fd) (.lease (.acquired k))) reach
      (Refresh.Step.take (fd := fd) (c := c) pid free)
  have eq : Refresh.check (t.localView k.process).force x = .invalidConfig := bad
  have b : Reachable (Refresh.system fd c seed) (Refresh.updated t k .invalidConfig) := by
    rw [← eq]
    exact .next (e := Refresh.Event.refresh k x (Refresh.check (t.localView k.process).force x))
      a (Refresh.Step.refresh (fd := fd) (c := c) x rfl (by simp [Refresh.Coherent,eq]))
  have same : (claim fd c s pid (.path fd) x).2 = Refresh.updated t k .invalidConfig := by
    simp [claim,LockIdentity.apply,free,LeaveLease.status,Refresh.claimed,bad,t,k,key]
  rw [same]
  exact .next (e := Refresh.Event.release k) b
    (Refresh.Step.release (fd := fd) (c := c) ⟨k,s.lock.core.disk⟩ rfl)

-- No metadata coherence premise for the retry: forcing excludes the fast path.
@[coder_level 3] theorem retry {c : Session.Config}
    (reach : Reachable (Refresh.system fd c seed) s) (force : (s.localView pid).force)
    {u : Screen} {i a : Input} {r : Render} {side : Side}
    (send : (handle u i r (claim fd c s pid (.path fd) x).1).2 = some (side,a)) :
    let z := claim fd c s pid (.path fd) x
    Refresh.check true x = .reloaded ∧ side = u.side ∧ a = i ∧
      Reachable (Refresh.system fd c seed) z.2 ∧ z.2.gate = .ready (key s pid) ∧
      z.2.localView pid = ⟨s.lock.core.disk,false⟩ := by
  have free : s.lock.core.held = none := by
    cases h : s.lock.core.held with
    | none => rfl
    | some w => simp [claim,LockIdentity.apply,h,handle,driver] at send
  have reload : Refresh.check true x = .reloaded := by
    have off := Refresh.forced x
    cases h : Refresh.check true x <;>
      simp [claim,LockIdentity.apply,free,LeaveLease.status,Refresh.claimed,force,h,handle,driver] at send ⊢
    exact (off h).elim
  have step : (claim fd c s pid (.path fd) x).2 =
      Refresh.updated (Refresh.claimed fd s (key s pid)) (key s pid) .reloaded := by
    simp [claim,LockIdentity.apply,free,LeaveLease.status,Refresh.claimed,force,reload,key]
  have ok : Reachable (Refresh.system fd c seed) (Refresh.claimed fd s (key s pid)) :=
    .next (e := Refresh.Event.reclaim pid (.path fd) (.lease (.acquired (key s pid)))) reach
      (Refresh.Step.take (fd := fd) (c := c) pid free)
  have hit : Refresh.check ((Refresh.claimed fd s (key s pid)).localView (key s pid).process).force x =
      .reloaded := by simpa [Refresh.claimed,key,force] using reload
  simp [claim,LockIdentity.apply,free,LeaveLease.status,Refresh.claimed,force,reload,handle,driver] at send
  refine ⟨reload,send.1.symm,send.2.symm,?_,?_,?_⟩
  · rw [step,← hit]
    exact .next (e := Refresh.Event.refresh (key s pid) x _) ok
      (Refresh.Step.refresh (fd := fd) (c := c) x rfl (by simp [Refresh.Coherent,hit]))
  · rw [step]; rfl
  · rw [step]; simp [Refresh.updated,Refresh.State.put,key,Refresh.claimed]

-- A new palette choice, not the text of the rejected choice, is what the
-- next successful validation receives. The keys cannot alias across repair.
@[coder_level 3] theorem afterRepair {c : Session.Config}
    (reach : Reachable (Refresh.system fd c seed) s) (free : s.lock.core.held = none)
    (bad : Refresh.check (s.localView pid).force x = .invalidConfig)
    (u : Screen) (old fresh : Choice) (r : Render) (y : Refresh.Checks) :
    let z := claim fd c s pid (.path fd) x
    let a := handle u ⟨command old,some old⟩ r z.1
    let w := claim fd c (idle z.2) pid (.path fd) y
    let b := handle a.1 ⟨command fresh,some fresh⟩ r w.1
    a = (u,none) ∧ ∀ side i, b.2 = some (side,i) →
      Refresh.check true y = .reloaded ∧ side = u.side ∧ i = ⟨command fresh,some fresh⟩ ∧
      Reachable (Refresh.system fd c seed) w.2 ∧
      w.2.gate = .ready ⟨pid,s.lock.core.epoch+2⟩ ∧
      w.2.localView pid = ⟨s.lock.core.disk,false⟩ := by
  intro z a w b
  obtain ⟨_,cut,_,forced,disk,epoch⟩ := invalid c free bad u old r fd
  have fst : a.1 = u := congrArg Prod.fst cut
  refine ⟨cut,?_⟩
  intro side i send
  have force : ((idle z.2).localView pid).force = true := by rw [show (idle z.2).localView pid = _ from forced]
  obtain ⟨reload,whereTo,exactInput,path,gate,cache⟩ := retry (released reach free bad) force
    (u := a.1) (i := ⟨command fresh,some fresh⟩) (r := r) (x := y) send
  rw [disk] at cache
  unfold key at gate
  rw [epoch] at gate
  exact ⟨reload,whereTo.trans (congrArg Screen.side fst),exactInput,path,gate,cache⟩

end Coder.System.PickRepair
