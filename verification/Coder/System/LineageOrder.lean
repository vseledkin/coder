import Coder.System.VisitSettlement

/-! Preserve the complete ordered charge book when locating the reserve
that authorizes a settlement or loss. In particular `repairLoss` is not
silently discarded by a projection to the live controller. -/
namespace Coder.System.Lineage
open Session Recovery
open Reservation (Binding Phase)

variable (c : Config) (o : Origin)

@[coder_level 1] def mismatch (b : Binding) (a : Action) :=
  ∃ x, a = .run (.mismatch x) ∧ x ≠ b

@[coder_level 3] theorem held_origin {t s b img xs book}
    (run : Trace c o t xs (.held s b img,book)) :
    (t = (.held s b img,book) ∧ ∀ a ∈ xs, mismatch b a) ∨
    ∃ pre rest, xs = pre ++ .run (.reserve Selective.singleton b) :: rest ∧
      Trace c o t pre (.live s,book) ∧ Selective.Offer c o.supply s Selective.singleton b ∧
      img = Image.capture (b.job c s) ∧ ∀ a ∈ rest, mismatch b a := by
  induction xs generalizing t with
  | nil => cases run; exact .inl ⟨rfl,by simp⟩
  | cons a xs ih =>
    cases run with
    | @cons _ _ _ xs _ hit tail =>
      rcases ih tail with ⟨rfl, only⟩ | ⟨pre, rest, eq, before, offer, record, only⟩
      · change Step c o _ _ _ at hit
        generalize h : book = book' at hit
        cases hit with
        | run sub =>
          cases sub with
          | @reserve _ shape _ offer =>
            have same := offer.1.1
            subst shape
            simp only [Lineage.record] at h
            subst book
            exact .inr ⟨[], xs, rfl, .nil, offer, rfl, only⟩
          | @mismatch _ _ x _ diff =>
            simp only [Lineage.record] at h
            subst book
            refine .inl ⟨rfl,?_⟩
            intro e mem
            rcases List.mem_cons.mp mem with rfl | later
            · exact ⟨x,rfl,diff⟩
            · exact only _ later
      · exact .inr ⟨a :: pre,rest,by rw [eq]; rfl,.cons hit before,offer,record,only⟩

@[coder_level 4] theorem prior_reserve {t q xs ys b} (cut : Option Cut)
    (init : (system c o).init t)
    (run : Trace c o t (xs ++ .run (Selective.close b cut) :: ys) q) :
    ∃ s pre rest book, xs = pre ++ .run (.reserve Selective.singleton b) :: rest ∧
      Trace c o t pre (.live s,book) ∧ Selective.Offer c o.supply s Selective.singleton b ∧
      Permit c s b.post ∧ b.base = basis o book ∧ b.stamp ∉ book.map Entry.stamp ∧
      (∀ a ∈ rest, mismatch b a) ∧
      Trace c o (Selective.target c s b cut,if cut.isSome then book else
        book ++ [⟨b.stamp,b.receipt.call⟩]) ys q := by
  obtain ⟨mid,head,tail,valid,_⟩ := prefixes c o (.start init) run
  have source : ∃ s img book, mid = (.held s b img,book) := by
    cases tail with
    | cons hit _ =>
      change Step c o _ _ _ at hit
      cases hit with
      | run sub => cases cut <;> cases sub <;> exact ⟨_,_,_,rfl⟩
  obtain ⟨s,img,book,rfl⟩ := source
  rcases held_origin c o head with ⟨rfl,_⟩ | ⟨pre,rest,eq,before,offer,rfl,only⟩
  · obtain ⟨_,_,bad⟩ := init.1; contradiction
  refine ⟨s,pre,rest,book,eq,before,offer,valid.1.1.1.2 b rfl,valid.2.2.1,valid.2.2.2,only,?_⟩
  cases tail with
  | cons hit after =>
    change Step c o _ _ _ at hit
    cases hit with
    | run sub => cases cut <;> cases sub <;> exact after

/-- Delete all productive transitions, retaining only genuine rejection
steps. This still passes safety with the *same* predicates. -/
@[coder_level 2] def deny : Machine Node Action :=
  { system c o with step := fun p a q => Step c o p a q ∧ ∃ e, a = .run (.reject e) }

@[coder_level 3] theorem deny_safe : Safe (deny c o) :=
  ⟨(safe c o).initial, fun _ _ _ valid h => (safe c o).transition _ _ _ valid h.1⟩

@[coder_level 3] theorem deny_fails (r u : Receipt) (p q : Node) :
    ¬ Execution (deny c o) (fun a => [a]) p (VisitSettlement.actions c o r u) q := by
  intro run
  cases run with
  | cons hit _ => obtain ⟨_,e,bad⟩ := hit; cases bad

end Coder.System.Lineage
