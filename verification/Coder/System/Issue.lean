import Coder.System.Owners

/-! The selected session already owns the lock. A logical dispatch reserves a
turn, not permission to make arbitrary physical exchanges. Policy rotation
invalidates attempts, not the authority of an accepted answer to settle. -/
namespace Coder.System.Ownership
open AccountedGoal

@[coder_level 1] def propose (cap : Option Nat) : Proposal := ⟨cap,.dispatch true⟩

@[coder_level 3] def issue (s : State) (cap : Option Nat) (q : Question) : Option State :=
  let a := propose cap
  let t := advance s.goal a
  if s.outstanding.isNone && authority s.selection == some q.grant && result s.goal a == .sent &&
      q.turn == Lifecycle.key t.localState && q.occurrence == s.journal.length &&
      q.visit.all (fun v => v.key == ⟨s.selection.binding.root.record,q.invocation⟩) then
    some {s with goal := t, outstanding := some {question := q}}
  else none

variable {s t : State}

@[coder_level 1] theorem authorized {a : Selection} {g : Grant} (h : authority a = some g) :
    g.binding = a.binding ∧ g.epoch = a.epoch := by
  obtain ⟨⟨_,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rfl,rfl⟩

@[coder_level 3] theorem issued (ok : Coherent s) {q : Question} {cap : Option Nat}
    (h : issue s cap q = some t) : Coherent t ∧ s.outstanding = none ∧
    authority s.selection = some q.grant ∧ allowed s.goal.meter cap = true ∧
    t.outstanding = some {question := q} ∧ t.journal = s.journal ∧
    q.turn = ⟨s.goal.localState.owner,s.goal.localState.revision,s.goal.localState.run,
      s.goal.localState.issued + 1⟩ := by
  simp only [issue] at h
  split at h <;> simp only [Option.some.injEq,reduceCtorEq] at h
  · rename_i test
    simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq] at test
    obtain ⟨⟨⟨⟨⟨idle,live⟩,sent⟩,turn⟩,length⟩,visit⟩ := test
    obtain ⟨binding,epoch⟩ := authorized live
    have funds := admission _ _ (.inr sent)
    have key := Lifecycle.issued_key s.goal.localState (true && allowed s.goal.meter cap) sent
    subst t
    refine ⟨⟨preserve ok.1 _,ok.2.1,ok.2.2.1,⟨⟨binding,Nat.le_of_eq epoch,turn,?_,fun _ => live⟩,
      key.2.2.2.1,length,rfl,by simp,trivial⟩⟩,idle,live,funds,rfl,rfl,turn.trans key.2.2.2.2⟩
    intro v hv; rw [hv] at visit; simpa using visit

-- The physical boundary samples the CURRENT grant, independently of the
-- start decision. No retry after an unknown outcome. The transport must
-- separately establish the meaning of definitive rejection and its budget.
@[coder_level 2] def launch (s : State) (x : Exchange) : Option State := do
  let p ← s.outstanding
  match p.channel with
  | .ready =>
    if authority s.selection = some p.question.grant ∧ x.request = p.question ∧
       x.ordinal = p.refused.length then
      some {s with outstanding := some {p with channel := .waiting x}}
    else none
  | _ => none

@[coder_level 2] theorem launched {x : Exchange} (h : launch s x = some t) :
    ∃ p, s.outstanding = some p ∧ p.channel = .ready ∧
      authority s.selection = some p.question.grant ∧ Current p x ∧
      t = {s with outstanding := some {p with channel := .waiting x}} := by
  cases e : s.outstanding with
  | none => simp [launch,e] at h
  | some p =>
    cases c : p.channel <;> simp [launch,e,c] at h
    exact ⟨p,rfl,c,h.1.1,h.1.2,h.2.symm⟩

@[coder_level 3] theorem linked (ok : Coherent s) {p : Open} (e : s.outstanding = some p) : Linked s p := by
  simpa only [e] using ok.2.2.2

@[coder_level 3] theorem waiting (ok : Coherent s) {x : Exchange} (h : launch s x = some t) :
    Coherent t ∧ t.goal = s.goal ∧ t.journal = s.journal ∧
    authority s.selection = some x.request.grant := by
  obtain ⟨p,e,_,live,now,rfl⟩ := launched h
  obtain ⟨b,busy,len,seq,requests,_⟩ := linked ok e
  exact ⟨⟨ok.1,ok.2.1,ok.2.2.1,⟨b,busy,len,seq,requests,now⟩⟩,rfl,rfl,by rw [now.1,live]⟩

@[coder_level 3] theorem revoked (ok : Coherent s) (policy : Option (Nat × Bool)) (x : Exchange) :
    launch (change s policy) x = none := by
  cases h : launch (change s policy) x with
  | none => rfl
  | some t =>
    obtain ⟨p,e,_,yes,_⟩ := launched h
    exact absurd yes ((renew ok policy).2.2.2 p e)

end Coder.System.Ownership
