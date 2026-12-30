import Coder.System.Levels
import Coder.Sigil.Activation
import Coder.Sigil.Compaction

/-! Synchronous call semantics. The enclosing activation's global serial
identifies its child frame. The shared ledger is never saved or restored
on the call stack. A callee receives bindings, not the caller's store. -/
namespace Coder.SigilFrames

structure State where
  left : Nat
  used : Nat := 0
  frame : Nat := 0
  parents : List Nat := []
  localPort : Nat → Option Nat := fun _ => none

def enter (s : State) (bindings : Nat → Option Nat) : Option State :=
  match s.left with
  | 0 => none
  | n+1 => some ⟨n, s.used+1, s.used+1, s.frame :: s.parents, bindings⟩

theorem enter_spec (s child : State) (b : Nat → Option Nat) (ok : enter s b = some child) :
    child.left + child.used = s.left + s.used ∧ child.frame > s.used ∧
    child.parents = s.frame :: s.parents ∧ child.localPort = b := by
  cases s with | mk left used frame parents ports =>
    cases left <;> simp [enter] at ok <;> subst child <;> simp <;> omega

-- A successful return binds exactly the caller's composite output. Failure
-- propagates instead, with no resumed parent and no new activation.
def resume (saved child : State) (site : Nat) (result : Option Nat) : Option State := do
  let value ← result
  guard (child.parents == saved.frame :: saved.parents)
  return { saved with left := child.left, used := child.used, localPort := fun k => if k = site then some value else saved.localPort k }

theorem no_resume (s c : State) (site : Nat) : resume s c site none = none := rfl

theorem returns (s c : State) (site value : Nat) (stack : c.parents = s.frame :: s.parents) :
    ∃ next, resume s c site (some value) = some next ∧ next.left = c.left ∧
      next.used = c.used ∧ next.frame = s.frame ∧ next.localPort site = some value ∧
      ∀ k, k ≠ site → next.localPort k = s.localPort k := by
  simp [resume, stack, guard]; grind

-- Parent needs and child needs are upper bounds, not fresh authority.
@[coder_level 0] def grants (parent requested : Nat → Bool) (cap : Nat) := parent cap && requested cap

@[coder_level 0] theorem bounded (p r : Nat → Bool) (cap : Nat) (h : grants p r cap = true) : p cap = true :=
  (Bool.and_eq_true _ _ |>.mp h).1

-- Independent projections of admission order. Root = 0. Each row starts
-- with status, scripted call count, then the frame of every admitted visit.
-- For NestedRetry: open, then turn → invoke → view → request → ask →
-- classify → finish. The host turn limit and script belong to the run.
@[coder_level 0] def roundFrames (prior : Nat) := [0,0,prior+2,prior+2,prior+4,0,0]
@[coder_level 0] def two := [0] ++ roundFrames 1 ++ roundFrames 8

@[coder_level 0] def nested : List (List Nat) := [
  [0,2] ++ two, [2,1] ++ [0] ++ roundFrames 1 ++ [0],
  [4,0] ++ two.take 5, [4,1] ++ two.take 6, [301,0], [5,0] ++ two.take 6]

-- A synthetic automatic probe exercises the actual CompactContext definition.
-- No prices or token estimates: these are supplied observations, not I/O.
-- Header: replacement, sends, reports, archives. Remaining entries are the
-- child sites (1..11 in definition order), excluding the probe wrapper.
@[coder_level 0] inductive Part | ok | pending | denied | lost | invalid
  deriving DecidableEq

@[coder_level 0] structure Trace where
  sent : Nat := 0
  reported : Nat := 0
  saved : Bool := false
  path : List Nat := []

@[coder_level 2] def parts (smaller same : Bool) : List Part → Trace
  | [] => if !smaller then {path := [4,9,11]} else
      if !same then {path := [4,9,10,11]} else {saved := true, path := [4,9,10]}
  | .ok :: ps =>
    let t := parts smaller same ps
    ⟨t.sent+1, t.reported+1, t.saved, [4,5,6,7,8] ++ t.path⟩
  | .pending :: _ | .denied :: _ => {path := [4,5,11]}
  | .lost :: _ => ⟨1,0,false,[4,5,6,7,11]⟩
  | .invalid :: _ => ⟨1,1,false,[4,5,6,7,8,11]⟩

@[coder_level 2] def probe (ps : List Part) (smaller same fits : Bool) : Trace :=
  let ctx : SigilCompaction.Context := ⟨.projected, false, true, fits⟩
  if !SigilCompaction.eligible ctx .automatic then {path := [1]} else
  if ps.isEmpty then {path := [1,2]} else
  if ps.contains .pending then {path := [1,2,3,11]} else
  let t := parts smaller same ps
  {t with path := [1,2,3] ++ t.path}

theorem pending_blocks (ps : List Part) (smaller same fits : Bool) (h : .pending ∈ ps) :
    (probe ps smaller same fits).sent = 0 := by
  simp [probe, h]; grind

@[coder_level 2] theorem commit_iff (ps : List Part) (smaller same : Bool) :
    (parts smaller same ps).saved = true ↔
      smaller = true ∧ same = true ∧ ∀ p ∈ ps, p = .ok := by
  induction ps with
  | nil => cases smaller <;> cases same <;> decide
  | cons p ps ih => cases p <;> simp [parts, ih]

@[coder_level 2] def row (ps : List Part) (smaller := true) (same := true) (fits := false) :=
  let t := probe ps smaller same fits
  [t.saved.toNat,t.sent,t.reported,t.saved.toNat] ++ t.path

end Coder.SigilFrames

open Coder.SigilFrames in
@[coder_level 2] def Coder.sigilFrames := nested ++ [row [.ok,.ok], row [.ok,.pending], row [.ok,.denied],
  row [.ok,.lost], row [.ok,.invalid], row [.ok] false, row [.ok] true false,
  row [.ok] true true true, row []]
