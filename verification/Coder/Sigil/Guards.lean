import Coder.System.Levels
import Coder.Sigil

/-! Static coverage for a single natural-valued guard selector. Normalize
x < k, x >= k, x == k and unconditional edges to half-open ranges. Only
zero and the finitely many endpoints need checking, even for unbounded x. -/
namespace Coder.Sigil

structure Arm (T : Type) where
  lower : Nat
  upper : Option Nat
  target : T

def Arm.test (a : Arm T) (x : Nat) : Option T :=
  if a.lower ≤ x ∧ ∀ hi ∈ a.upper, x < hi then some a.target else none

def table (arms : List (Arm T)) (fallback : Option T) : Edges Nat T :=
  ⟨arms.map Arm.test, fallback⟩

def cuts (arms : List (Arm T)) :=
  arms.flatMap fun a => a.lower :: a.upper.toList

-- Greatest endpoint not above x, defaulting to zero.
def sample (x : Nat) : List Nat → Nat
  | [] => 0
  | k :: ks => if k ≤ x then max k (sample x ks) else sample x ks

theorem sample_spec (x : Nat) (ks : List Nat) :
    sample x ks ∈ 0 :: ks ∧ sample x ks ≤ x ∧
    ∀ k ∈ ks, (k ≤ sample x ks ↔ k ≤ x) := by
  induction ks with
  | nil => simp [sample]
  | cons a as ih =>
    simp only [sample, List.mem_cons] at *
    split <;> grind

private theorem map_eq (items : List A) (f g : A → Option B)
    (h : ∀ item ∈ items, f item = g item) : items.filterMap f = items.filterMap g := by
  induction items with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filterMap_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

@[coder_level 1] theorem same_routes (arms : List (Arm T)) (fallback : Option T) (x y : Nat)
    (h : ∀ k ∈ cuts arms, (k ≤ y ↔ k ≤ x)) :
    route (table arms fallback) y = route (table arms fallback) x := by
  have eq : (table arms fallback).enabled y = (table arms fallback).enabled x := by
    unfold Edges.enabled table
    simp only [List.filterMap_map]
    apply map_eq
    intro arm mem
    have low := h arm.lower (by simp [cuts]; exact ⟨arm, mem, Or.inl rfl⟩)
    have high (k) (hk : k ∈ arm.upper) : k ≤ y ↔ k ≤ x :=
      h k (by simp [cuts]; exact ⟨arm, mem, Or.inr hk⟩)
    simp only [Function.comp_apply, Arm.test, low]
    have u : (∀ hi ∈ arm.upper, y < hi) ↔ (∀ hi ∈ arm.upper, x < hi) := by
      exact forall_congr' fun k => forall_congr' fun hk => by have := high k hk; omega
    simp only [u]
  unfold route
  rw [eq]

@[coder_level 1] def covered (arms : List (Arm T)) (fallback : Option T) : Bool :=
  (0 :: cuts arms).all fun x => (route (table arms fallback) x).isSome

@[coder_level 1] theorem covered_iff (arms : List (Arm T)) (fallback : Option T) :
    covered arms fallback = true ↔ ∀ x, ∃ t, Permits (table arms fallback) x t := by
  simp only [covered, List.all_eq_true, Option.isSome_iff_exists, ← route_iff]
  constructor
  · intro h x
    obtain ⟨mem, _, agrees⟩ := sample_spec x (cuts arms)
    rw [← same_routes arms fallback x _ agrees]
    exact h _ mem
  · exact fun h x _ => h x

end Coder.Sigil
