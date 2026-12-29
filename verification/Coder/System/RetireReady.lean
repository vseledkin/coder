import Coder.System.Provenance

/-! An explicit stop for a revoked reservation, never an acknowledgement
of a waiting or ambiguous exchange. It closes a serial segment without
synthesizing a provider return or adding a placeholder billing entry. -/
namespace Coder.System.RetireReady
open Ownership

@[coder_level 1] def release (g : Lifecycle.State) := {g with pending := false}

@[coder_level 2] theorem release_valid {g : Lifecycle.State} {i : Nat} (h : Lifecycle.Valid i g) :
    Lifecycle.Valid i (release g) := ⟨h.1,by simp [release],h.2.2⟩

@[coder_level 3] def park (s : State) : State :=
  let g := {s.goal with localState := release s.goal.localState}
  {s with goal := AccountedGoal.advance g ⟨none,.stop false⟩, outstanding := none}

@[coder_level 2] def retire (s : State) : Option State := do
  let p ← s.outstanding
  match p.channel with
  | .ready => if p.question.grant.epoch < s.selection.epoch then some (park s) else none
  | _ => none

variable {s t : State} {p : Open}

@[coder_level 2] theorem guard : retire s = some t ↔
    t = park s ∧ ∃ p, s.outstanding = some p ∧ p.channel = .ready ∧
      p.question.grant.epoch < s.selection.epoch := by
  cases e : s.outstanding with
  | none => simp [retire,e]
  | some q => cases c : q.channel <;> simp [retire,e,c,and_comm,eq_comm]

@[coder_level 2] theorem retained_obligation (slot : s.outstanding = some p) (busy : p.channel ≠ .ready) :
    retire s = none := by
  cases h : retire s with
  | none => rfl
  | some t =>
    obtain ⟨_,q,e,c,_⟩ := guard.mp h
    rw [slot] at e; cases e; contradiction

@[coder_level 3] theorem stop (ok : Coherent s) (hit : retire s = some t) :
    Coherent t ∧ t.selection = s.selection ∧ t.journal = s.journal ∧
    t.goal.meter = s.goal.meter ∧ Lifecycle.used t.goal.localState = Lifecycle.used s.goal.localState ∧
    t.outstanding = none ∧ Lifecycle.active t.goal.localState = false ∧
    OwnerTrail.debt s = [] ∧ OwnerTrail.flight s = [] ∧ post t = none ∧
    (∀ x, launch t x = none) ∧ (∀ q cap, issue t cap q = none) := by
  obtain ⟨rfl,q,e,c,_⟩ := guard.mp hit
  let g := {s.goal with localState := release s.goal.localState}
  have valid : AccountedGoal.Valid s.selection.binding.root.record g :=
    ⟨release_valid ok.1.1,ok.1.2⟩
  have inactive : Lifecycle.active (park s).goal.localState = false :=
    Lifecycle.parked (s := g.localState) rfl false
  refine ⟨⟨AccountedGoal.preserve valid _,ok.2.1,ok.2.2.1,rfl⟩,rfl,rfl,rfl,?_,rfl,inactive,
    by simp [OwnerTrail.debt,e,c],by simp [OwnerTrail.flight,e,c],rfl,fun _ => rfl,?_⟩
  · exact AccountedGoal.local_use _ _ .reopen valid.1
  · intro question cap
    cases h : issue (park s) cap question with
    | none => rfl
    | some u =>
      simp only [issue] at h
      split at h
      · rename_i test
        simp only [Bool.and_eq_true,beq_iff_eq] at test
        have sent := test.1.1.1.2
        have live := (Lifecycle.issued_key (park s).goal.localState
          (true && AccountedGoal.allowed (park s).goal.meter cap) sent).2.2.1
        rw [inactive] at live; contradiction
      · contradiction

end Coder.System.RetireReady
