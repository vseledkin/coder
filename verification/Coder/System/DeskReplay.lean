import Coder.ScopeActivity
import Coder.ScopeWorkspace
import Coder.System.Levels

/-! Paired, ordered desktop streams. Balanced evicted visit groups account for
exactly two notifications per ID. Totals and end markers are not visits.
The committed cursor is sampled only after draining the corresponding batch. -/
namespace Coder.System.DeskReplay
open ScopeActivity ScopeWorkspace

@[coder_level 1] structure Lane where
  feed : Feed := {}
  offset : Nat := 0
  closed : Bool := false
  focus : Option Nat := none

@[coder_level 0] def cursor (l : Lane) := l.feed.through - l.offset

@[coder_level 0] def expired (l : Lane) : Bool :=
  l.focus.any fun id => decide (2 * id ≤ l.offset)

@[coder_level 0] inductive Change where
  | link (base : Nat) (history : List (Nat × Bool))
  | tick (id : Nat) (edit : Bool)
  | focus (id : Nat)
  | disconnect | finish

@[coder_level 2] def update (l : Lane) : Change → Lane
  | .link base es =>
    {l with feed := resume l.feed base es,closed := false, offset :=
        if l.feed.through < 2 * base then 2 * base else l.offset}
  | .tick id edit => {l with feed := applyEvent l.feed (id,edit)}
  | .focus id => {l with focus := some id}
  | .disconnect => {l with feed := {l.feed with lost := true}}
  | .finish => {l with closed := true}

@[coder_level 1] theorem applied (s : Feed) (es : List (Nat × Bool)) :
    let r := es.foldl applyEvent s
    r.through = s.through + es.length ∧ r.gap = s.gap ∧ r.lost = s.lost := by
  induction es generalizing s with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons,List.length_cons]
    obtain ⟨h,a,b⟩ := ih (applyEvent s e)
    exact ⟨by rw [h]; simp [applyEvent]; omega,a,b⟩

@[coder_level 2] theorem overlap_once (l : Lane) (base : Nat) (es : List (Nat × Bool))
    (ok : 2 * base ≤ l.feed.through) :
    let r := update l (.link base es)
    r.offset = l.offset ∧ r.focus = l.focus ∧ r.feed.gap = l.feed.gap ∧
    r.feed.through = max l.feed.through (2 * base + es.length) := by
  have h := applied {l.feed with lost := false} (es.drop (overlap l.feed.through base))
  simp only [update,resume,ite_eq_right (Nat.not_lt_of_ge ok),h.1,h.2.1]
  refine ⟨trivial,trivial,trivial,?_⟩
  clear h
  change l.feed.through + (es.drop (overlap l.feed.through base)).length = _
  rw [List.length_drop]; unfold overlap; omega

@[coder_level 2] theorem missing (l : Lane) (base id : Nat) (es : List (Nat × Bool))
    (gap : l.feed.through < 2 * base) (selected : l.focus = some id) (old : id ≤ base) :
    let r := update l (.link base es)
    cursor r = es.length ∧ r.focus = some id ∧ expired r = true ∧
    r.feed.gap = true ∧ r.feed.lost = false := by
  have d : overlap l.feed.through base = 0 := by unfold overlap; omega
  have h := applied {through := 2 * base, gap := true} es
  simp [cursor,expired,update,resume,gap,d,selected,h.1,h.2.1,h.2.2] <;> omega

@[coder_level 2] theorem permanent (l : Lane) (xs : List Change) (h : l.feed.gap = true) :
    (xs.foldl update l).feed.gap = true := by
  induction xs generalizing l with
  | nil => exact h
  | cons a xs ih =>
    apply ih
    cases a with
    | link base es => simp only [update,resume,(applied _ _).2.1]; split <;> simp [h]
    | _ => exact h

@[coder_level 1] structure Screen where
  view : View := ⟨0,none⟩
  lanes : Nat → Lane := fun _ => {}

@[coder_level 0] inductive Message where
  | ui (a : Action)
  | feed (slot : Nat) (change : Change)

@[coder_level 3] def deliver (s : Screen) : Message → Screen
  | .ui a => {s with view := step s.view a}
  | .feed i a => {s with lanes := fun j => if i = j then update (s.lanes i) a else s.lanes j}

@[coder_level 0] def incoming (i : Nat) : Message → Option Change
  | .ui _ => none
  | .feed j a => if j = i then some a else none

@[coder_level 3] theorem local_only (s : Screen) (xs : List Message) (i : Nat) :
    (xs.foldl deliver s).lanes i = (xs.filterMap (incoming i)).foldl update (s.lanes i) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldl_cons,ih]
    cases a with
    | ui => rfl
    | feed j c => by_cases h : j = i <;> simp [incoming,deliver,h]

-- This script has no successful dispatch after a failed visit. The status
-- column distinguishes loss, a failed close, and an explicit stream end.
@[coder_level 1] def snapshot (l : Lane) : List Nat :=
  let f := l.feed
  let status := if f.lost then 2 else if l.closed then (if f.gap then 6 else 4)
    else if f.active != 0 then (if f.gap then 5 else 1) else 3
  [cursor l,f.iterations,status]

@[coder_level 3] def observe (s : Screen) : List (List Nat) :=
  let v := s.view
  [[v.graph,v.detail.getD 0,(v.detail.isNone && expired (s.lanes v.graph)).toNat],
   snapshot (s.lanes 1),snapshot (s.lanes 2)]

@[coder_level 3] def history (s : Screen) : List (List Message) → List (List Nat)
  | [] => []
  | batch :: rest => let t := batch.foldl deliver s; observe t ++ history t rest

@[coder_level 0] def script : List (List Message) :=
  let prior := [(1,true),(0,false),(2,false)]
  [[.ui (.select 1),.feed 1 (.link 0 [(1,false)]),.feed 1 (.focus 1),
    .ui (.select 2),.feed 2 (.link 0 [(1,true)]),.feed 2 (.focus 1)],
   [.ui (.select 1),.feed 2 (.tick 0 false),.feed 2 (.tick 2 false)],
   [.ui (.select 2),.feed 2 (.focus 2)],
   [.ui (.select 1),.feed 2 .disconnect],
   [.ui (.inspect 1),.feed 2 (.link 0 (prior ++ [(0,false)]))],
   [.ui (.inspect 2)], [.ui (.select 2)],
   [.ui (.select 1),.feed 2 .disconnect],
   [.feed 2 (.link 3 [(4,true)])], [.ui (.select 2)],
   [.feed 1 (.tick 0 false),.feed 1 .finish],
   [.ui (.select 1),.feed 2 (.tick 0 false),.feed 2 .finish], [.ui (.select 2)]]

@[coder_level 4] theorem witnesses :
    let s := script.flatten.foldl deliver {}
    s.view.graph = 2 ∧ s.view.detail = none ∧ cursor (s.lanes 2) = 2 ∧
    (s.lanes 2).feed.through = 8 ∧ expired (s.lanes 2) = true ∧
    expired (s.lanes 1) = false ∧ (s.lanes 1).feed.gap = false := by
  repeat first | exact rfl | constructor

end Coder.System.DeskReplay

open Coder.System.DeskReplay in
@[coder_level 4] def Coder.scopeBackground := history {} script
