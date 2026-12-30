import Coder.System.Levels
/-! Window-wide appearance and read-only session selection. A saved identity
is a catalog key, never an observation slot or an execution grant. -/
namespace Coder.ScopeWorkspace

@[coder_level 0] inductive Tone where
  | light | dark
  deriving DecidableEq

@[coder_level 1] def resolve (preference os : Option Tone) : Tone :=
  preference.getD (os.getD .dark)

@[coder_level 1] theorem explicit (c : Tone) (os : Option Tone) : resolve (some c) os = c := rfl
@[coder_level 1] theorem follow (os : Option Tone) : resolve none os = os.getD .dark := rfl

@[coder_level 1] structure View where
  graph : Nat
  detail : Option Nat

@[coder_level 0] inductive Action where
  | select (slot : Nat)
  | inspect (id : Nat)
  | refresh (ids : List Nat)

@[coder_level 1] def step (v : View) : Action → View
  | .select slot => ⟨slot, none⟩
  | .inspect id => {v with detail := some id}
  | .refresh ids => {v with detail := v.detail.filter (fun id => ids.contains id)}

@[coder_level 1] theorem inspect_keeps_graph (v : View) (id : Nat) :
    (step v (.inspect id)).graph = v.graph ∧ (step v (.inspect id)).detail = some id :=
  ⟨rfl, rfl⟩

@[coder_level 1] theorem select_closes_details (v : View) (slot : Nat) :
    (step v (.select slot)).graph = slot ∧ (step v (.select slot)).detail = none :=
  ⟨rfl, rfl⟩

@[coder_level 1] theorem refresh_identity (v : View) (ids : List Nat) (id : Nat) :
    (step v (.refresh ids)).detail = some id ↔ v.detail = some id ∧ id ∈ ids := by
  cases v with
  | mk graph detail => cases detail <;> simp [step, Option.filter] <;> grind

def history (v : View) : List Action → List View
  | [] => []
  | a :: rest => step v a :: history (step v a) rest

def selections := history ⟨0, none⟩ [.select 1, .inspect 1, .inspect 2, .select 2,
  .inspect 1, .refresh [2,1], .refresh [], .select 1]

end Coder.ScopeWorkspace

open Coder.ScopeWorkspace in
@[coder_level 1] def Coder.scopeAppearance : List (List Nat) :=
  [some Tone.light, some .dark, none].zipIdx.flatMap fun (choice, i) =>
    [none, some Tone.light, some .dark].zipIdx.map fun (os, j) =>
      [i + 1, j, if resolve choice os == .light then 1 else 2]

def Coder.scopeSelection : List (List Nat) :=
  ScopeWorkspace.selections.zipIdx.map fun (view, i) => [i + 1, view.graph, view.detail.getD 0]

namespace Coder.ScopeWorkspace

-- The selected surface owns the status. The link can be down while a
-- terminal has a paused display, or hidden while saved details are open.
@[coder_level 0] inductive Link where
  | unattached | connected | running | paused | recovering | lost | closed

@[coder_level 1] structure Footer where
  sessions : Bool := true
  saved : Bool := false
  link : Link := .unattached

@[coder_level 1] def toggle (v : Footer) := {v with sessions := !v.sessions}

@[coder_level 1] def report (v : Footer) : Nat × Bool :=
  if v.saved then (6,false) else
  match v.link with
  | .unattached => (0,false)
  | .connected => (1,false)
  | .running => (2,false)
  | .paused => (3,false)
  | .recovering => (4,false)
  | .lost => (5,true)
  | .closed => (7,false)

@[coder_level 1] theorem toggle_preserves (v : Footer) : report (toggle v) = report v := rfl

@[coder_level 1] theorem saved_offline (v : Footer) : report { v with saved := true } = (6,false) := rfl

@[coder_level 1] theorem repair_iff (v : Footer) : (report v).2 = true ↔ v.saved = false ∧ v.link = .lost := by
  cases v with
  | mk _ saved link => cases saved <;> cases link <;> simp [report]

@[coder_level 1] def footerRows : List Footer :=
  let initial : Footer := {}
  let reopened := toggle (toggle initial)
  let lost := {reopened with link := Link.lost}
  [initial, toggle initial, {reopened with link := .connected}, {reopened with link := .running},
   {reopened with link := .paused}, {reopened with link := .recovering}, lost,
   {lost with saved := true}, {reopened with link := .closed}]

end Coder.ScopeWorkspace

open Coder.ScopeWorkspace in
@[coder_level 1] def Coder.scopeFooter : List (List Nat) := footerRows.map fun v =>
  [v.sessions.toNat, (report v).1, (report v).2.toNat]

namespace Coder.ScopeWorkspace

-- Pointer activation is distinct from deliberate keyboard navigation.
@[coder_level 1] structure Toolbar where
  theme : Option Tone := none
  stacked : Bool := false
  themeFocus : Bool := false

@[coder_level 1] def layout (v : Toolbar) := {v with stacked := !v.stacked}
@[coder_level 1] def choose (v : Toolbar) (mode : Option Tone) :=
  {v with theme := mode, themeFocus := false}

@[coder_level 1] theorem layout_roundtrip (v : Toolbar) : layout (layout v) = v := by
  simp [layout]

@[coder_level 1] theorem choose_independent (v : Toolbar) (mode : Option Tone) :
    (choose v mode).stacked = v.stacked ∧ (choose v mode).themeFocus = false ∧
    choose (layout v) mode = layout (choose v mode) := ⟨rfl, rfl, rfl⟩

end Coder.ScopeWorkspace

open Coder.ScopeWorkspace in
@[coder_level 1] def Coder.scopeLayout : List (List Nat) :=
  let initial : Toolbar := {}
  let stacked := layout initial
  let dark := choose stacked (some .dark)
  let split := layout dark
  let light := choose split (some .light)
  [initial, stacked, dark, split, light, choose light none].map fun v =>
    let mode := match v.theme with | some .light => 1 | some .dark => 2 | none => 3
    [mode, v.stacked.toNat, v.themeFocus.toNat]

namespace Coder.ScopeWorkspace

@[coder_level 0] inductive Surface where
  | empty | saved | terminal | demo
  deriving DecidableEq

-- Saved details hide but do not replace connected terminals. Only the
-- separate developer window can select a bundled example.
@[coder_level 1] def sessions (terminals : Nat) (saved : Bool) : Surface :=
  if saved then .saved else if terminals = 0 then .empty else .terminal

@[coder_level 1] theorem no_demo (n : Nat) (saved : Bool) : sessions n saved ≠ .demo := by
  cases saved <;> cases n <;> simp [sessions]

@[coder_level 1] theorem graph_iff (n : Nat) (saved : Bool) :
    sessions n saved = .terminal ↔ 0 < n ∧ saved = false := by
  cases saved <;> cases n <;> simp [sessions]

@[coder_level 1] def sessionRow (n : Nat) (saved : Bool) : List Nat :=
  let view := sessions n saved
  let surface := match view with
    | .empty => 0 | .saved => 1 | .terminal => 2 | .demo => 3
  [surface, n, (decide (view = .demo)).toNat]

end Coder.ScopeWorkspace

open Coder.ScopeWorkspace in
@[coder_level 1] def Coder.scopeSessions : List (List Nat) :=
  [sessionRow 0 false, sessionRow 0 true, sessionRow 1 false,
   sessionRow 1 true, sessionRow 1 false]


namespace Coder.ScopeWorkspace

-- Header distances are logical points; the Dock inset is measured in image
-- pixels and already present in the ICNS, never added to the wordmark.
@[coder_level 0] def brandLeft : Option Nat → Nat
  | none => 6
  | some right => max 78 (right + 12)

@[coder_level 0] theorem clears_buttons (right : Nat) : right + 12 ≤ brandLeft (some right) := by
  exact Nat.le_max_right _ _

@[coder_level 0] def iconTop (mac : Bool) (side : Nat) := if mac then side * 100 / 1024 else 0

@[coder_level 0] theorem dock_grid (scale : Nat) : iconTop true (512 * scale) = 50 * scale := by
  simp [iconTop]; omega

end Coder.ScopeWorkspace

open Coder.ScopeWorkspace in
@[coder_level 0] def Coder.scopeHeader : List (List Nat) :=
  let icons := [false, true].map fun mac =>
    let side := if mac then 512 else 256
    [mac.toNat, side, iconTop mac side]
  let offsets := [none, some 58, some 82].map fun edge => [2, edge.getD 0, brandLeft edge]
  icons ++ offsets ++ [880,1400].map fun width => [width,48 / 2,34]
