/-! Window-wide appearance and read-only session selection. A saved identity
is a catalog key, never an observation slot or an execution grant. -/
namespace Coder.ScopeWorkspace

inductive Tone where
  | light | dark
  deriving DecidableEq

def resolve (preference os : Option Tone) : Tone :=
  preference.getD (os.getD .dark)

theorem explicit (c : Tone) (os : Option Tone) : resolve (some c) os = c := rfl
theorem follow (os : Option Tone) : resolve none os = os.getD .dark := rfl

structure View where
  graph : Nat
  detail : Option Nat

inductive Action where
  | select (slot : Nat)
  | inspect (id : Nat)
  | refresh (ids : List Nat)

def step (v : View) : Action → View
  | .select slot => ⟨slot, none⟩
  | .inspect id => {v with detail := some id}
  | .refresh ids => {v with detail := v.detail.filter (fun id => ids.contains id)}

theorem inspect_keeps_graph (v : View) (id : Nat) :
    (step v (.inspect id)).graph = v.graph ∧ (step v (.inspect id)).detail = some id :=
  ⟨rfl, rfl⟩

theorem select_closes_details (v : View) (slot : Nat) :
    (step v (.select slot)).graph = slot ∧ (step v (.select slot)).detail = none :=
  ⟨rfl, rfl⟩

theorem refresh_identity (v : View) (ids : List Nat) (id : Nat) :
    (step v (.refresh ids)).detail = some id ↔ v.detail = some id ∧ id ∈ ids := by
  cases v with
  | mk graph detail => cases detail <;> simp [step, Option.filter] <;> grind

def history (v : View) : List Action → List View
  | [] => []
  | a :: rest => step v a :: history (step v a) rest

def selections := history ⟨0, none⟩ [.select 1, .inspect 1, .inspect 2, .select 2,
  .inspect 1, .refresh [2,1], .refresh [], .select 0]

end Coder.ScopeWorkspace

open Coder.ScopeWorkspace in
def Coder.scopeAppearance : List (List Nat) :=
  [some Tone.light, some .dark, none].zipIdx.flatMap fun (choice, i) =>
    [none, some Tone.light, some .dark].zipIdx.map fun (os, j) =>
      [i + 1, j, if resolve choice os == .light then 1 else 2]

def Coder.scopeSelection : List (List Nat) :=
  ScopeWorkspace.selections.zipIdx.map fun (view, i) => [i + 1, view.graph, view.detail.getD 0]
