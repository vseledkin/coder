import Coder.System.LockSamples

/-! Reusing the same PID, descriptor, chat and even the exact permissions
cannot carry pre-idle send authority across the refresh. -/
namespace Coder.System.Authority.EnrolledWriter
variable (b : Profile)

@[coder_level 2] theorem different : (pre b).owner.lease ≠ (ctx b).owner.lease := by
  intro same
  have h : 1 = b.host.binding.lease.epoch := congrArg Lease.Key.epoch same
  rw [b.latest] at h
  omega

@[coder_level 3] theorem retired (xs : List Enroll.Input) (g : Ownership.Grant)
    (old : Ownership.authority (admitted b).writer.selection = some g) :
    Ownership.authority (waiting b).writer.selection = none ∧
    Ownership.authority (joint b xs).writer.selection ≠ some g ∧
    ¬Current (ctx b) (joint b xs) g := by
  have first : g.binding.lease = (pre b).owner.lease :=
    congrArg Ownership.Binding.lease (Ownership.authorized old).1
  have stale : Ownership.authority (joint b xs).writer.selection ≠ some g := by
    intro live
    exact different b (first.symm.trans (congrArg Ownership.Binding.lease
      (Ownership.authorized live).1))
  exact ⟨rfl,stale,fun h => stale ((current_iff (valid b xs)).mpr h)⟩

end Coder.System.Authority.EnrolledWriter
namespace Coder.System.Authority.BoundRequest
variable (j : Job)

@[coder_level 3] theorem regrant :
    let w := (book j).writer
    let w' := Ownership.change w w.selection.policy
    w'.selection.binding = w.selection.binding ∧ w'.selection.policy = w.selection.policy ∧
    w'.outstanding = w.outstanding ∧ Ownership.launch w (wire j) = some (sentAt j).writer ∧
    Ownership.launch w' (wire j) = none := by
  intro w w'
  obtain ⟨_,b,f,_⟩ := chain j
  have post := (WriterTurn.steps (enabled j) j.ok j.pos j.small j.profile.cfg.run
    j.channel j.receipt j.stamp j.id).2.2.1
  have ok : Ownership.launch w (wire j) = some (sentAt j).writer := by
    dsimp only [w]; rw [b,f]; exact post
  refine ⟨rfl,rfl,rfl,ok,?_⟩
  obtain ⟨p,hit,_,auth,_⟩ := Ownership.launched ok
  have no : Ownership.authority w'.selection ≠ some p.question.grant := by
    intro h
    have old := (Ownership.authorized auth).2
    have now : p.question.grant.epoch = w.selection.epoch + 1 := (Ownership.authorized h).2
    omega
  cases h : Ownership.launch w' (wire j) with
  | none => rfl
  | some t =>
    obtain ⟨q,hq,_,same,_⟩ := Ownership.launched h
    have eq := Option.some.inj (hit.symm.trans hq)
    exact (no (eq ▸ same)).elim

end Coder.System.Authority.BoundRequest
