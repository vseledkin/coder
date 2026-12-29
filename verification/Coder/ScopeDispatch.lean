import Coder.System.Levels
/-! Dispatch notifications for the reviewed two-turn Coder fixture. The first
reply is cut off. The second send either fails at dispatch or yields a final
answer. No price, payload, or retry permission is modeled by a notification. -/
namespace Coder.ScopeDispatch

@[coder_level 0] inductive Phase | running | returned | failed
  deriving DecidableEq

@[coder_level 0] structure Event where
  id : Nat
  site : Nat
  phase : Phase

@[coder_level 1] def surround (id site : Nat) (inside : List Event) (failed : Bool) : List Event :=
  (⟨id, site, .running⟩ :: inside) ++ [⟨id, site, if failed then .failed else .returned⟩]

@[coder_level 1] theorem boundaries (id site : Nat) (inside : List Event) (failed : Bool) :
    (surround id site inside failed).length = inside.length + 2 ∧
    (surround id site inside failed).head?.map Event.phase = some .running ∧
    (surround id site inside failed).getLast?.map Event.phase =
      some (if failed then .failed else .returned) := by
  refine ⟨by simp [surround], rfl, ?_⟩
  unfold surround
  rw [List.getLast?_append]
  rfl

-- Aliases number the reviewed node declarations, not edges or source lines.
-- Site 7 (auto) calls CompactContext, whose first site 32 measures and fits.
-- ID allocation happens on entry, not on return.
@[coder_level 1] def trace (id : Nat) : List Nat → List Event
  | [] => []
  | site :: rest =>
    if site = 7 then
      surround id site (surround (id+1) 32 [] false) false ++ trace (id+2) rest
    else surround id site [] false ++ trace (id+1) rest

@[coder_level 0] def starts (events : List Event) : List Nat :=
  events.filterMap fun e => if e.phase = .running then some e.id else none

@[coder_level 1] theorem balanced (sites : List Nat) (id : Nat) :
    (trace id sites).length = 2 * (starts (trace id sites)).length := by
  induction sites generalizing id with
  | nil => rfl
  | cons site rest ih =>
    rw [trace]
    have step := ih (id+1)
    have nested := ih (id+2)
    split <;> simp [surround, starts] at * <;> omega

-- Prefix up to (but excluding) ask; accepted reply through FinishTurn.
@[coder_level 0] def prepare := [2,3,4,5,6,7,8,9,10,11]
@[coder_level 0] def accepted := [14,15,23,24,28]
def schedule (fail : Bool) :=
  let before := trace 1 ([1] ++ prepare ++ [12] ++ accepted ++ [29] ++ prepare)
  let next := (starts before).length + 1
  before ++ if fail then surround next 12 [] true
            else trace next ([12] ++ accepted ++ [30,31])

def rows (run : Nat) (fail : Bool) : List (List Nat) :=
  (schedule fail).zipIdx.map fun (e, i) =>
    let code := match e.phase with | .running => 1 | .returned => 2 | .failed => 3
    [run, i+1, e.id, e.site, code, 0]

end Coder.ScopeDispatch

def Coder.scopeDispatch := ScopeDispatch.rows 1 false ++ ScopeDispatch.rows 2 true


namespace Coder.ScopeDispatch

-- Independent specification for this pinned fixture: Measure is the only
-- nested admission. It neither consumes nor advances the caller's route.
@[coder_level 1] structure Spine where
  caller : Nat := 0
  rows : List (List Nat) := []

@[coder_level 1] def add (run : Nat) (s : Spine) (e : Event) : Spine :=
  if e.phase != .running then s else
    let child := e.site == 32
    let kind := if child then 2 else if s.caller == 0 then 0 else 1
    ⟨if child then s.caller else e.id, s.rows ++ [[run, e.id, s.caller, kind]]⟩

@[coder_level 1] theorem child_preserves_caller (run id : Nat) (s : Spine) :
    (add run s ⟨id,32,.running⟩).caller = s.caller := by simp [add]

@[coder_level 1] theorem terminal_no_edge (run : Nat) (e : Event) (s : Spine) (h : e.phase ≠ .running) :
    add run s e = s := by simp [add, h]

def edges (run : Nat) (fail : Bool) := ((schedule fail).foldl (add run) {}).rows

theorem always_forward (fail : Bool) :
    (edges 1 fail).all (fun r => r[2]! < r[1]!) = true := by
  cases fail <;> decide

end Coder.ScopeDispatch

def Coder.scopeEdges := ScopeDispatch.edges 1 false ++ ScopeDispatch.edges 2 true
