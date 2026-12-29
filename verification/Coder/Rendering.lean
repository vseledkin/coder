import Coder.System.Levels
import Coder.Terminal

namespace Coder.Rendering

-- Zero distance from the bottom follows live output. Otherwise, rebase the
-- requested distance on the previous top row, after any entry reflow.
namespace Scroll

@[coder_level 0] def distance (rows height top previous requested : Nat) : Nat :=
  if requested = 0 then 0 else rows - (top + previous - requested + height)

@[coder_level 0] def first (rows height back : Nat) := rows - back - height

/-- Inserting rows below a scrolled viewport preserves its first row. -/
@[coder_level 0] theorem pinned (rows height top back extra : Nat) (reading : 0 < back)
    (fits : top + height ≤ rows) :
    first (rows + extra) height (distance (rows + extra) height top back back) = top := by
  simp [first, distance, Nat.ne_of_gt reading]
  omega

/-- Scrolling up works even when the same frame also appends output. -/
@[coder_level 0] theorem up (rows height top back amount : Nat) (moves : 0 < amount)
    (fits : top + height ≤ rows) :
    first rows height (distance rows height top back (back + amount)) = top - amount := by
  unfold first distance
  split <;> omega

/-- End or scrolling back to the bottom restores automatic following. -/
@[coder_level 0] theorem follow (rows height top back : Nat) :
    first rows height (distance rows height top back 0) = rows - height := by
  simp [first, distance]

@[coder_level 0] inductive Key | stay | pageUp | pageDown | latest

-- Ten visible numbered lines. The first and last IDs are one-based.
def trace (top back : Nat) : List (Key × Nat) → List (List Nat)
  | [] => []
  | (key, rows) :: rest =>
    let requested := match key with
      | .stay => back
      | .pageUp => back + 10
      | .pageDown => back - 10
      | .latest => 0
    let next := distance rows 10 top back requested
    let start := first rows 10 next
    [rows, start + 1, rows - next] :: trace start next rest

def runs := trace 0 0 [(.stay,40), (.pageUp,42), (.stay,45), (.pageUp,47),
  (.pageDown,47), (.stay,60), (.latest,60), (.stay,63), (.pageUp,63),
  (.pageDown,63), (.stay,65)]

-- Each entry has a stable ID and a rendered height. A live reply is the
-- last entry until commitment, when it retains its ID in the cached log.
def locate (id offset : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (key, height) :: rest =>
    if key = id then some (min offset (height - 1))
    else (locate id offset rest).map (height + ·)

/-- An arbitrary prefix of unrelated entries cannot steal a reply anchor. -/
theorem retained (id offset height : Nat) (before after : List (Nat × Nat))
    (distinct : id ∉ before.map Prod.fst) (fits : offset < height) :
    locate id offset (before ++ (id, height) :: after) =
      some ((before.map Prod.snd).sum + offset) := by
  induction before with
  | nil => simp [locate, Nat.min_eq_left (show offset ≤ height - 1 by omega)]
  | cons entry rest ih =>
    rcases entry with ⟨key, lines⟩
    simp only [List.map_cons, List.mem_cons, not_or] at distinct
    simp [locate, Ne.symm distinct.1, ih distinct.2, Nat.add_assoc]

-- Project physical rows back to one-based line labels within the reply.
-- Its first row is a gutter, followed by 41 numbered lines. The completion
-- receipt adds two rows after it. The initial 40-line reply was paged up once.
@[coder_level 2] private def noticeFrame (redraw : Bool) (notices : List (Nat × Nat)) (done : Bool) :=
  let above := (notices.map Prod.snd).sum
  let receipt := if done then [(3, 2)] else []
  let rows := above + 42 + (receipt.map Prod.snd).sum
  let top := (locate 0 (41 - 10 - 10) (notices ++ (0, 42) :: receipt)).getD 0
  let start := first rows 10 (distance rows 10 top 10 10) - above
  [redraw.toNat, start, start + 9]

@[coder_level 2] def notices := [noticeFrame false [(1,1),(2,1)] true,
  noticeFrame true [(1,1)] false, noticeFrame true [(1,1),(2,1)] true]

-- In a log of one-line notes, entry IDs are the original zero-based row
-- numbers. Eviction moves the retained window, not the note being read.
@[coder_level 0] def visibleNote (dropped total height id back : Nat) :=
  let rows := total - dropped
  dropped + first rows height (distance rows height (id - dropped) back back)

@[coder_level 0] theorem eviction (dropped total height id back : Nat) (reading : 0 < back)
    (kept : dropped ≤ id) (fits : id + height ≤ total) :
    visibleNote dropped total height id back = id := by
  simp [visibleNote, first, distance, Nat.ne_of_gt reading]
  omega

@[coder_level 0] def retention := [10001, 10005, 10025].map fun total =>
  let start := visibleNote (total - 10000) total 11 (10000 - 11 - 11) 11
  [total, start, start + 10]

end Scroll

-- The terminal supplies the current preview line count after the activity
-- delay. A pending command can renew an existing slot but cannot open one.
@[coder_level 0] inductive Slot | closed | held | quiet (untilMs : Nat)
  deriving DecidableEq

@[coder_level 0] structure Poll where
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

@[coder_level 2] def preview (h : Nat) (s : Slot) : List Poll → List (List Nat)
  | [] => []
  | p :: rest =>
    let next := advance s p
    let (history, status) := layout h next
    [p.ms, history, status, min p.lines (status - history - 1)] :: preview h next rest

@[coder_level 2] def previewHold := [6,8,12,24].flatMap fun h => preview h .closed [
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
@[coder_level 0] structure Snapshot where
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

-- A context notice branches off the command rail. Every continuation keeps
-- the rail, but selecting the content must not copy any of the gutter.
@[coder_level 0] def gutter (first : Bool) := if first then " ├─ ".toList else " │  ".toList

@[coder_level 0] theorem notice_gutter (first : Bool) (text : List Char) :
    (gutter first).length = 4 ∧ (gutter first ++ text).drop 4 = text := by
  have size : (gutter first).length = 4 := by cases first <;> decide
  exact ⟨size, by rw [← size, List.drop_left]⟩

-- All characters in this screenshot example occupy one cell. At the tested
-- widths each word fits on its own. Greedily fill lines with whole words.
private def fill (room used : Nat) : List String → List Nat
  | [] => [used]
  | word :: rest =>
    let next := used + 1 + word.length
    if next ≤ room then fill room next rest else used :: fill room word.length rest

def contextGutter := [64,51,30,64].flatMap fun w =>
  let words := ["edited", "·", "140.1K", "→", "≈112.7K", "tokens", "(-20%)"]
  (fill (w - 4) "Context".length words).zipIdx.map fun (cells,i) =>
    [w, (gutter (i == 0)).length, 4, cells]

@[coder_level 0] inductive Marker | title | branch | continuation | interrupted | indent | rail | plain

@[coder_level 0] def Marker.chars : Marker → List Char
  | .title => gutter true ++ "◇ ".toList
  | .branch => gutter true
  | .continuation => gutter false
  | .interrupted => " ╰─ × ".toList
  | .indent => "      ".toList
  | .rail => " │".toList
  | .plain => []

@[coder_level 0] def Marker.offset : Marker → Nat
  | .title | .interrupted | .indent => 6
  | .branch | .continuation => 4
  | .rail => 2
  | .plain => 0

@[coder_level 0] theorem copy_notice (m : Marker) (text : List Char) :
    (m.chars ++ text).drop m.offset = text := by
  have h : m.chars.length = m.offset := by cases m <;> decide
  rw [← h, List.drop_left]

def noticeMarker (busy first : Bool) : Marker :=
  if busy then (if first then .branch else .continuation) else .plain

theorem fixed_margin (busy first : Bool) :
    (noticeMarker busy first).offset = if busy then 4 else 0 := by
  cases busy <;> cases first <;> rfl

-- The only suppressed diagnostic is a bare interruption with a TUI receipt.
def diagnostic (tui interrupted bare : Bool) := !(tui && interrupted && bare)

theorem single_interrupt (tui : Bool) :
    (diagnostic tui true true).toNat + tui.toNat = 1 := by cases tui <;> rfl

theorem keep_detail (tui interrupted : Bool) : diagnostic tui interrupted false = true := by
  simp [diagnostic]

@[coder_level 0] private def row (w : Nat) (m : Marker) (n : Nat) := [w, m.ctorIdx, m.offset, n]

private def wrapped (w : Nat) (first : Bool) (words : List String) :=
  let sizes := fill (w - 4) (words.headD "").length words.tail
  sizes.zipIdx.map fun (size, i) => row w (noticeMarker true (first && i == 0)) size

@[coder_level 2] def noticeRows := [64,22,16,64].flatMap fun w =>
  let room := w - Marker.interrupted.offset
  let n := "Interrupted".length
  [row w (noticeMarker false true) "Before".length, row w .title "Read files".length] ++
  wrapped w false ["First", "line", "and", "some", "more", "text."] ++ wrapped w false ["Second", "line."] ++
  wrapped w true ["Context", "warning:", "retry", "shortly."] ++ wrapped w false ["Next", "step"] ++
  wrapped w true ["-failure", "detail"] ++
  [row w .rail 0, row w .interrupted (min n room)] ++
  (if n > room then [row w .indent (n - room)] else []) ++
  [row w (noticeMarker false true) "After".length]

end Coder.Rendering
