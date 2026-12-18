import Coder.Terminal

namespace Coder.Rendering

-- The terminal supplies the current preview line count after the activity
-- delay. A pending command can renew an existing slot but cannot open one.
inductive Slot | closed | held | quiet (untilMs : Nat)
  deriving DecidableEq

structure Poll where
  ms : Nat
  pending : Bool
  lines : Nat

def advance (slot : Slot) (p : Poll) : Slot :=
  if p.lines > 0 then .held else
  match slot with
  | .closed => .closed
  | .held => if p.pending then .held else .quiet (p.ms + 200)
  | .quiet untilMs => if p.pending then .held else
      if p.ms < untilMs then .quiet untilMs else .closed

theorem no_empty_open (ms : Nat) (pending : Bool) :
    advance .closed ⟨ms, pending, 0⟩ = .closed := by simp [advance]

theorem renew (s : Slot) (openSlot : s ≠ .closed) (ms lines : Nat) :
    advance s ⟨ms,true,lines⟩ = .held := by
  cases s <;> simp_all [advance]

theorem release_iff (ms stop : Nat) :
    advance (.quiet (stop + 200)) ⟨ms,false,0⟩ = .closed ↔ stop + 200 ≤ ms := by
  simp [advance]

-- Fixed viewport and composer, no expanded log, queued draft or overlay.
-- Charge for at most four preview lines, even on a very small terminal.
def layout (h : Nat) (s : Slot) := Terminal.activityLayout h 4 (if s = .closed then 1 else 5)

theorem no_bounce (h : Nat) (a b : Slot) (ha : a ≠ .closed) (hb : b ≠ .closed) :
    layout h a = layout h b := by simp [layout, ha, hb]

def preview (h : Nat) (s : Slot) : List Poll → List (List Nat)
  | [] => []
  | p :: rest =>
    let next := advance s p
    let (history, status) := layout h next
    [p.ms, history, status, min p.lines (status - history - 1)] :: preview h next rest

def previewHold := [6,8,12,24].flatMap fun h => preview h .closed [
  ⟨200,false,0⟩, ⟨300,true,0⟩, ⟨500,true,1⟩, ⟨510,true,4⟩, ⟨520,true,1⟩,
  ⟨530,false,0⟩, ⟨729,false,0⟩, ⟨730,true,0⟩, ⟨929,true,0⟩, ⟨930,true,1⟩,
  ⟨940,false,0⟩, ⟨1139,false,0⟩, ⟨1140,false,0⟩]

-- One block result includes all styled rows, copy breaks and link targets.
-- The splitter is responsible for independence of previously closed blocks.
-- Keep their exact output, not the previous mutable tail. A key change
-- (width, theme, or reply identity) invalidates the whole cache.
def reuse {Block Row : Type} (paint : Block → Row) (same : Bool)
    (cache : List Row) (stable : List Block) (tail : Block) :=
  if same then cache.take stable.length ++ [paint tail]
  else (stable ++ [tail]).map paint

theorem same_as_fresh {Block Row : Type} (paint : Block → Row) (same : Bool)
    (stable : List Block) (oldTail : List Row) (tail : Block) :
    reuse paint same (stable.map paint ++ oldTail) stable tail =
      (stable ++ [tail]).map paint := by
  cases same <;> simp [reuse]

theorem discard_on_change {Block Row : Type} (paint : Block → Row)
    (cache : List Row) (stable : List Block) (tail : Block) :
    reuse paint false cache stable tail = (stable ++ [tail]).map paint := rfl

-- For the measured stream, each nonempty prose block fits on one line.
-- Lengths are UTF-8 bytes, excluding the two LF bytes between blocks.
structure Snapshot where
  key : Nat × Nat × Nat
  blocks : List Nat
  deriving DecidableEq

def work (prev next : Snapshot) :=
  if prev = next then 0 else
  let skip := if prev.key = next.key then prev.blocks.length - 1 else 0
  (next.blocks.drop skip).sum

theorem unchanged_free (s : Snapshot) : work s s = 0 := by simp [work]

theorem reset_cost (a b : Snapshot) (changed : a.key ≠ b.key) :
    work a b = b.blocks.sum := by
  have different : a ≠ b := fun eq => changed (congrArg Snapshot.key eq)
  simp [work, different, changed]

def samples (prev : Snapshot) : List Snapshot → List (List Nat)
  | [] => []
  | s :: rest =>
    let gaps := 2 * (s.blocks.length - 1)
    [s.blocks.sum + gaps, s.blocks.dropLast.sum + gaps, work prev s, 2 * s.blocks.length] :: samples s rest

def streamCache := samples ⟨(0,0,0),[]⟩ [
  ⟨(23,0,0),[3,1]⟩, ⟨(23,0,0),[3,1]⟩, ⟨(23,0,0),[3,2]⟩, ⟨(23,0,0),[3,2,1]⟩,
  ⟨(20,0,0),[3,2,1]⟩, ⟨(20,1,0),[3,2,1]⟩, ⟨(20,1,0),[3,2,1]⟩,
  ⟨(20,1,0),[3,2,2]⟩, ⟨(20,1,1),[11]⟩]

end Coder.Rendering
