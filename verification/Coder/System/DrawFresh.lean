import Coder.System.DrawDemo

/-! A fresh desktop assigns authenticated aliases in arrival order.
There is no alias reuse, pruning or recovery within this interval. -/
namespace Coder.System.DrawOrder.Fresh
open Selection

@[coder_level 1] structure Registry where
  names : List Nat := []
  ui : Desktop := {}

@[coder_invariant, coder_level 2] def Bound (r : Registry) :=
  r.names.Nodup ∧ r.names.length = r.ui.count ∧ Aligned r.ui

@[coder_level 1] def current (r : Registry) : Option Nat :=
  if r.ui.window.graph = 0 then none else r.names[r.ui.window.graph - 1]?

variable (taps : Nat → Observe.Tap)

@[coder_level 3] def connect (r : Registry) (key : Nat) : Option Registry :=
  if key ∈ r.names then none else
    let i := r.ui.count + 1
    let d := edit taps r.ui (.arrive i)
    if d.count = i then some ⟨r.names ++ [key],d⟩ else none

@[coder_level 3] theorem opened {r u : Registry} {k : Nat} (v : Bound r)
    (h : connect taps r k = some u) :
    Bound u ∧ u.names = r.names ++ [k] ∧ current u = some k ∧
    u.ui.cameras = r.ui.cameras ∧ u.ui.saved = none ∧ u.ui.sidebar = true := by
  obtain ⟨unique,count,aligned⟩ := v
  simp only [connect] at h
  split at h
  · contradiction
  rename_i freshKey
  split at h
  · rename_i room
    cases h
    have admitted : ScopeHub.admit .other r.ui.count none = some (r.ui.count + 1) ∧
        (taps (r.ui.count + 1)).link = .live := by
      apply Classical.byContradiction; intro hn
      simp [edit,hn] at room
    have lt : r.ui.count < 16 := by simpa [ScopeHub.admit] using admitted.1
    obtain ⟨len,selected,visible,bar,views⟩ := fresh r.ui taps lt admitted.2
    refine ⟨⟨by simp [List.nodup_append,unique]; rintro _ ha rfl; exact freshKey ha,by simp [len,count],
      alignment r.ui aligned taps _⟩,rfl,?_,views,visible,bar⟩
    simp only [current,selected]; simp [← count]
  · contradiction

@[coder_level 3] theorem history {r u : Registry} {xs : List Nat} (v : Bound r)
    (h : xs.foldlM (connect taps) r = some u) :
    Bound u ∧ u.names = r.names ++ xs ∧ current u = (xs.getLast? <|> current r) ∧
    u.ui.cameras = r.ui.cameras := by
  induction xs generalizing r with
  | nil => simp at h; subst u; simp [v]
  | cons k xs ih =>
    cases edge : connect taps r k with
    | none => simp [List.foldlM,edge] at h
    | some mid =>
      simp [List.foldlM,edge] at h
      obtain ⟨ok,names,last,frame,_⟩ := opened taps v edge
      obtain ⟨good,order,chosen,still⟩ := ih ok h
      refine ⟨good,by simp [order,names],?_,still.trans frame⟩
      rw [chosen,last]
      cases xs with
      | nil => rfl
      | cons a l => simp [List.getLast?_eq_some_getLast (List.cons_ne_nil a l)]

end Coder.System.DrawOrder.Fresh

namespace Coder.System.DrawOrder.Fresh
open Selection

-- Use the taps of the two opened lanes. Only their live bits are read
-- by edit; the roster is not inferred from the display label.
@[coder_level 1] def pair := fun i => (DrawOrder.Demo.desk.lanes i).2

@[coder_level 4] theorem two (a b : Nat) (distinct : a ≠ b) :
    let final : Registry := ⟨[a,b],DrawOrder.Demo.desk.desk⟩
    [a,b].foldlM (connect pair) {} = some final ∧ Bound final ∧
    current final = some b ∧ connect pair final a = none := by
  intro final
  have path : [a,b].foldlM (connect pair) {} = some final := by
    have on : ∀ i : Nat, i = 1 ∨ i = 2 → (pair i).link = .live := by
      intro i h; rcases h with rfl|rfl <;> rfl
    simp [List.foldlM,connect,Ne.symm distinct,edit,ScopeHub.admit,choose,
      ScopeWorkspace.step,on 1 (.inl rfl),on 2 (.inr rfl)]
    <;> rfl
  have v : Bound {} := by simp [Bound,Aligned]
  obtain ⟨ok,_,selected,_⟩ := history pair v path
  exact ⟨path,ok,selected,by simp [connect,final]⟩

end Coder.System.DrawOrder.Fresh
