import Coder.System.Composition

/-! Lift a family of session machines to an interleaving of disjoint
resources. Shared workspace or credential effects require a separate
coordinator; this rule must not be used to hide them. -/
namespace Coder.System
variable {S E : Type} (m : Nat → Machine S E)

def interleave : Machine (Nat → S) (Nat × E) where
  init := fun s => ∀ i, (m i).init (s i)
  valid := fun s => ∀ i, (m i).valid (s i)
  step := fun s (i,e) t => (m i).step (s i) e (t i) ∧ ∀ j, j ≠ i → t j = s j
  permitted := fun s (i,e) => (m i).permitted (s i) e

def focus (i : Nat) : Projection (interleave m) (m i) where
  state := (· i)
  event := fun (j,e) => if j = i then some e else none
  start := fun _ h => h i
  simulate := by
    rintro s ⟨j,e⟩ t ⟨step,frame⟩
    by_cases eq : j = i
    · subst j; simpa using step
    · simpa [eq] using frame i (Ne.symm eq)

theorem interleave_safe (safe : ∀ i, Safe (m i)) : Safe (interleave m) := by
  constructor
  · intro s h i; exact (safe i).initial _ (h i)
  · rintro s ⟨i,e⟩ t valid ⟨step,frame⟩
    obtain ⟨permit,next⟩ := (safe i).transition _ _ _ (valid i) step
    refine ⟨permit,fun j => ?_⟩
    by_cases eq : j = i
    · subst j; exact next
    · rw [frame j eq]; exact valid j

-- Independent work can be reordered with the same final state.
theorem commute {s t u : Nat → S} {i j : Nat} {a b : E} (ne : i ≠ j)
    (first : (interleave m).step s (i,a) t) (second : (interleave m).step t (j,b) u) :
    ∃ v, (interleave m).step s (j,b) v ∧ (interleave m).step v (i,a) u := by
  refine ⟨fun k => if k = j then u k else s k, ⟨?_,?_⟩,?_,?_⟩
  · simpa [first.2 j (Ne.symm ne)] using second.1
  · intro k nk; simp [nk]
  · simpa [ne,second.2 i ne] using first.1
  · intro k nk
    by_cases eq : k = j
    · simp [eq]
    · simp [eq,second.2 k eq,first.2 k nk]

end Coder.System
