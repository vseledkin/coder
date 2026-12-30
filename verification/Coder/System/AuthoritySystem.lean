import Coder.System.AuthorityStep

/-! One fixed owner and canonical project, initially unlocked. Two independent
simulations: a busy peer stutters on the writer, a valid grant rotation stutters
on the lock. Successful reacquisition and release synchronize both projections. -/
namespace Coder.System.Authority
open Ownership

@[coder_level 1] def selection (c : Context) : Selection := ⟨c.owner,0,0,none⟩

@[coder_level 3] def system (c : Context) (seed : GoalResume.Saved) : Machine Joint Event where
  init s := s.writer = initial (selection c) ∧
    (LockIdentity.system c.owner.descriptor c.config seed).init s.env.lock ∧
    s.env.shell.active = false
  valid := Valid c
  step := Step c
  permitted := Effects c

variable {c : Context} {s t : Joint} {r : Option Policy}

@[coder_level 3] theorem writer_sample (seed : Selection) {e : Environment} {b : Bool}
    (hit : sample c s e b = (r,t)) :
    match r.map (fun p => (Action.rotate p,true)) with
    | none => t.writer = s.writer
    | some a => (machine seed).step s.writer a t.writer := by
  cases b <;> simp [sample] at hit
  · rw [← hit.1,← hit.2]; rfl
  · rw [← hit.1,← hit.2]; exact ⟨rfl,rfl⟩

@[coder_level 3] def writerView (c : Context) (seed : GoalResume.Saved) :
    Projection (system c seed) (machine (selection c)) where
  state := Joint.writer
  event := writerLabel
  start := fun _ h => h.1
  simulate := by
    intro s ev t hit
    change Step c s ev t at hit
    cases ev with
    | choose o a r => cases r <;> exact writer_sample (selection c) hit
    | lock op v r =>
      simp only [Step] at hit
      cases r <;> exact writer_sample (selection c) hit.2
    | inspect g b => exact congrArg Joint.writer hit.2
    | work a b =>
      simp only [Step] at hit
      obtain ⟨_,rfl,rfl⟩ := hit
      exact ⟨rfl,rfl⟩

@[coder_level 2] theorem unchanged (fd : LockIdentity.Identity) (cfg : Session.Config)
    (l : LockIdentity.State) (op : LockMove)
    (no : rotates (LockIdentity.apply fd cfg l (lockAction op)).1 = false) :
    (LockIdentity.apply fd cfg l (lockAction op)).2 = l := by
  cases op with
  | idle k =>
    by_cases same : l.core.held.map Lease.Writer.key = some k
    · simp [lockAction,LockIdentity.apply,LockIdentity.finish,Lease.apply,same,rotates] at no
    · simp [lockAction,LockIdentity.apply,LockIdentity.finish,Lease.apply,same]
  | reclaim p obs =>
    by_cases idle : l.core.held = none
    · by_cases same : obs = .path fd
      · subst obs; simp [lockAction,LockIdentity.stable fd cfg l idle,rotates] at no
      · exact LockIdentity.denied fd cfg l p same
    · simp [lockAction,LockIdentity.busy fd cfg l idle]

@[coder_level 3] def lockView (c : Context) (seed : GoalResume.Saved) :
    Projection (system c seed) (LockIdentity.system c.owner.descriptor c.config seed) where
  state := fun s => s.env.lock
  event := lockLabel
  start := fun _ h => h.2.1
  simulate := by
    intro s ev t hit
    change Step c s ev t at hit
    cases ev with
    | choose o a r =>
      simp only [Step,sample] at hit
      split at hit <;> cases hit
      · cases a <;> rfl
      · rfl
    | lock op v r =>
      simp only [Step,sample] at hit
      obtain ⟨rfl,h⟩ := hit
      change LockIdentity.apply _ _ _ _ = (_,t.env.lock)
      split at h <;> cases h
      · rfl
      · rename_i no
        exact Prod.ext rfl (unchanged _ _ _ op (Bool.eq_false_iff.mpr no))
    | inspect g b => exact congrArg (fun u => u.env.lock) hit.2
    | work a b => simp only [Step] at hit; rw [hit.2.2]; rfl

@[coder_level 3] theorem safe (c : Context) (seed : GoalResume.Saved) : Safe (system c seed) := by
  refine combine (writerView c seed) (lockView c seed) (Ownership.safe _) (LockIdentity.safe ..)
    (Join c) (fun _ => Iff.rfl) ?_ (fun _ _ _ ok hit => bridge ok hit)
  intro s init
  obtain ⟨writer,⟨lock,_⟩,_⟩ := init
  simp only [Join,writer,policy,held,lock]
  exact ⟨rfl,rfl⟩

end Coder.System.Authority
