/-! Dispatch notifications for the reviewed two-turn Coder fixture. The first
reply is cut off. The second send either fails at dispatch or yields a final
answer. No price, payload, or retry permission is modeled by a notification. -/
namespace Coder.ScopeDispatch

inductive Phase | running | returned | failed
  deriving DecidableEq

structure Event where
  id : Nat
  site : Nat
  phase : Phase

def surround (id site : Nat) (inside : List Event) (failed : Bool) : List Event :=
  (⟨id, site, .running⟩ :: inside) ++ [⟨id, site, if failed then .failed else .returned⟩]

theorem boundaries (id site : Nat) (inside : List Event) (failed : Bool) :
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
def trace (id : Nat) : List Nat → List Event
  | [] => []
  | site :: rest =>
    if site = 7 then
      surround id site (surround (id+1) 32 [] false) false ++ trace (id+2) rest
    else surround id site [] false ++ trace (id+1) rest

def starts (events : List Event) : List Nat :=
  events.filterMap fun e => if e.phase = .running then some e.id else none

theorem balanced (sites : List Nat) (id : Nat) :
    (trace id sites).length = 2 * (starts (trace id sites)).length := by
  induction sites generalizing id with
  | nil => rfl
  | cons site rest ih =>
    rw [trace]
    have step := ih (id+1)
    have nested := ih (id+2)
    split <;> simp [surround, starts] at * <;> omega

-- Prefix up to (but excluding) ask; accepted reply through FinishTurn.
def prepare := [2,3,4,5,6,7,8,9,10,11]
def accepted := [14,15,23,24,28]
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
