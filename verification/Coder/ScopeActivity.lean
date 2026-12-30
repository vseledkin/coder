import Coder.System.Levels
/-! Live display and bounded, overlapping relay replay. The view location is
relative to a fixed target; neither mode is allowed to move it on receipt. -/
namespace Coder.ScopeActivity

structure Camera where
  expanded : Bool
  atTarget : Bool
  zoom : Nat

def jump (c : Camera) (running click : Bool) : Camera :=
  if running && click then {c with atTarget := true} else c

theorem manual (c : Camera) (running : Bool) : jump c running false = c := by
  simp [jump]

theorem scale (c : Camera) (running click : Bool) :
    (jump c running click).zoom = c.zoom := by unfold jump; split <;> rfl

@[coder_level 0] def display (c : Camera) (id : Nat) : List Nat :=
  [c.expanded.toNat, id, (id != 0 && !c.atTarget).toNat, c.atTarget.toNat, c.zoom]

-- A balanced omitted visit contributes two notifications, regardless of
-- whether it was top level or nested. Totals are not dispatch notifications.
@[coder_level 0] def overlap (through base : Nat) := through - 2 * base

@[coder_level 0] theorem replay_once (through base : Nat) (h : 2 * base ≤ through) :
    2 * base + overlap through base = through := by unfold overlap; omega

structure Feed where
  through : Nat := 0
  iterations : Nat := 0
  active : Nat := 0
  lost : Bool := false
  gap : Bool := false

-- Each pair is a new running ID (zero on return) and an iteration marker.
def applyEvent (s : Feed) (e : Nat × Bool) : Feed :=
  {s with through := s.through + 1, iterations := s.iterations + e.2.toNat, active := e.1}

@[coder_level 2] def resume (s : Feed) (base : Nat) (events : List (Nat × Bool)) : Feed :=
  let start : Feed := if s.through < 2 * base then {through := 2 * base, gap := true}
    else {s with lost := false}
  (events.drop (overlap s.through base)).foldl applyEvent start

theorem duplicate (s : Feed) (base : Nat) (es : List (Nat × Bool))
    (h : 2 * base + es.length = s.through) :
    resume s base es = {s with lost := false} := by
  have d : overlap s.through base = es.length := by unfold overlap; omega
  simp [resume, d, show ¬s.through < 2 * base by omega]

@[coder_level 0] def row (s : Feed) : List Nat :=
  [s.through, s.iterations, if s.lost then 0 else s.active, s.lost.toNat, s.gap.toNat]

-- At late attachment expose only the open stack, numbered from one. New
-- roots continue numbering and do not depend on the previous root's exit.
@[coder_level 0] def opened (sites : List Nat) : List (List Nat) :=
  sites.zipIdx.map fun (site, i) => [site,i+1,i,1]

@[coder_level 0] theorem nested (root child : Nat) : opened [root,child] =
    [[root,1,0,1],[child,2,1,1]] := rfl
end Coder.ScopeActivity

open Coder.ScopeActivity in
def Coder.scopeActivity : List (List Nat) :=
  [false,true].flatMap fun expanded =>
    let before := jump ⟨expanded,false,70⟩ true false
    let after := jump before true true
    [display before 33, display after 33, display (jump after false false) 0]

open Coder.ScopeActivity in
@[coder_level 2] def Coder.scopeResume : List (List Nat) :=
  let initial := [(1,true), (0,false), (2,false)]
  let longer := initial ++ [(0,false), (3,true)]
  let first := resume {} 0 initial
  let second := resume {first with lost := true} 0 longer
  let final := resume {second with lost := true} 1 (longer.drop 2 ++ [(0,false)])
  [first, {first with lost := true}, second, {second with lost := true}, final].map row

open Coder.ScopeActivity in
@[coder_level 0] def Coder.scopeLate : List (List Nat) :=
  let initial := opened [7,33]
  initial ++ (initial.reverse.map fun v => v.take 3 ++ [0]) ++ [[8,initial.length+1,0,1]]
