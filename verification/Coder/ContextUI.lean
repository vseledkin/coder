import Coder.System.Levels
import Coder.Compaction

/- The renderer works in terminal cells. The input rate boundary is
   independent of the compaction trigger, which can be overridden. -/
namespace Coder.ContextUI
open Compaction

-- Coordinates are zero-based cells inside the two end caps. The first
-- higher-rate cell carries the divider. Zero denotes an absent marker.
@[coder_level 0] def project (window cells count : Nat) := (count * cells + window / 2) / window

@[coder_level 0] def interior (window cells count : Nat) :=
  min (cells - 1) (max 1 (project window cells count))

@[coder_level 0] structure Ruler where
  limit : Nat
  marker : Nat
  red : Nat
  reserveStart : Nat
  reserveEnd : Nat

def ruler (window cells green reserve : Nat) (enabled : Bool)
    (threshold : Option Nat) : Ruler :=
  let explicitLimit := if enabled then threshold else none
  let ceiling := if enabled && threshold.isNone then green else window
  let limit := priceLimit window reserve (some ceiling) explicitLimit
  let headroom := min reserve (ceiling - 1)
  let edge := if ceiling < window then interior window cells ceiling else cells
  let tick := if ceiling < window then edge
              else if limit < window - headroom then interior window cells limit else 0
  let custom := window ≤ ceiling ∧ limit < window - headroom
  let first := if custom then tick else min (edge - 1) (project window cells limit)
  let last := if custom then max (tick + 1) (project window cells (limit + headroom)) else edge
  ⟨limit, tick, interior window cells green,
   if headroom = 0 then cells else first, if headroom = 0 then cells else last⟩

@[coder_level 1] theorem default_divider (window cells green reserve : Nat) (h : green < window) :
    let r := ruler window cells green reserve true none
    r.marker = r.red := by
  simp [ruler, h]

theorem reserve_before_divider (window cells green reserve : Nat)
    (hw : green < window) (hc : 1 < cells) (hr : 0 < reserve) (hg : reserve < green) :
    let r := ruler window cells green reserve true none
    r.reserveStart < r.reserveEnd ∧ r.reserveEnd = r.marker ∧ r.limit + reserve = green := by
  have hm : min reserve (green - 1) = reserve := by omega
  simp [ruler, hw, Nat.not_le_of_gt hw, hm, Nat.ne_of_gt hr, priceLimit, interior] <;> omega

theorem custom_divider (window cells green reserve n : Nat)
    (hr : reserve < window) (hn : n < window - reserve) :
    let r := ruler window cells green reserve true (some n)
    r.marker = interior window cells n ∧ r.red = interior window cells green := by
  have hm : min reserve (window - 1) = reserve := by omega
  have hl : min (max 1 (window - reserve)) n = n := by omega
  simp [ruler, priceLimit, hm, hl, hn]

-- A nonzero custom reserve starts on the trigger cell and extends only to
-- the projected limit plus reserve (at least one cell, even after rounding).
theorem custom_reserve (window cells green reserve n : Nat)
    (hr : 0 < reserve) (hn : n < window - reserve) :
    let r := ruler window cells green reserve true (some n)
    r.reserveStart = r.marker ∧ r.reserveStart = interior window cells n ∧
    r.reserveEnd = max (r.marker + 1) (project window cells (n + reserve)) ∧
    r.reserveStart < r.reserveEnd := by
  have hm : min reserve (window - 1) = reserve := by omega
  have hl : min (max 1 (window - reserve)) n = n := by omega
  simp [ruler, priceLimit, hm, hl, hn, Nat.ne_of_gt hr] <;> omega

-- The label row uses absolute half-open ranges. A very early reserve
-- precedes usage. Otherwise put the countdown in the larger free interval.
@[coder_level 0] structure Slots where
  used : Nat
  reserve : Nat
  lo : Nat
  hi : Nat

@[coder_level 0] def padding (width : Nat) := if width ≥ 56 then 4 else 2

@[coder_level 1] def slots (width start stop used reserve : Nat) : Slots :=
  let pad := padding width
  let right := width - pad
  let first := pad + used + 1
  let last := right - reserve
  let target := (start + stop - reserve) / 2
  if reserve = 0 then ⟨pad, 0, first, right⟩
  else if stop ≤ first then
    let anchor := min last (max pad target)
    let x := anchor + reserve + 2
    ⟨x, anchor, x + used + 1, right⟩
  else
    let anchor := min last (max first target)
    if last - anchor > anchor - first then ⟨pad, anchor, anchor + reserve + 1, right⟩
    else ⟨pad, anchor, first, anchor - 1⟩

@[coder_level 0] theorem countdown_fits (lo hi len : Nat) (h : lo + len ≤ hi) :
    let x := lo + (hi - lo - len) / 2
    lo ≤ x ∧ x + len ≤ hi := by omega

-- The renderer only takes a candidate when both labels and the countdown fit.
@[coder_level 1] theorem labels_disjoint (w a b u z : Nat)
    (room : padding w + u + 1 + z < w - padding w)
    (fit : (slots w a b u z).lo < (slots w a b u z).hi) :
    let s := slots w a b u z
    s.used + u < w ∧ s.reserve + z ≤ w ∧ s.hi ≤ w ∧
    (s.used + u < s.reserve ∨ s.reserve + z < s.used) ∧
    s.used + u < s.lo ∧ (s.reserve + z < s.lo ∨ s.hi < s.reserve) := by
  have hp : padding w > 0 := by unfold padding; split <;> omega
  simp only [slots] at fit ⊢
  by_cases hz : z = 0
  · simp [hz] <;> omega
  by_cases he : b ≤ padding w + u + 1
  · simp [hz, he] at fit ⊢ <;> omega
  simp only [ite_eq_right hz, ite_eq_right he] at fit ⊢
  split <;> split at fit <;> simp only at fit ⊢ <;> omega

/- The rule above the input names any current goal. Widths exclude the two
   leading strokes, the spaces around the text and one closing stroke. A
   state that does not fit leaves the bare word, without an objective that
   could be mistaken for it. An objective needs at least eight cells. Neither depends on the footer's price, model or menu. -/
@[coder_level 0] structure GoalRule where
  title : Nat
  objective : Nat

@[coder_level 1] def goalRule (width state objective : Nat) : GoalRule :=
  let room := width - 5
  let left := room - (7 + state + 3)
  ⟨if 7 + state ≤ room then 7 + state else 4,
   if 8 ≤ left then 3 + min objective left else 0⟩

-- The renderer draws no chat below twelve columns.
@[coder_level 1] theorem goal_visible (width state objective : Nat) (h : 12 ≤ width) :
    let r := goalRule width state objective
    4 ≤ r.title ∧ r.title + r.objective + 5 ≤ width := by
  simp only [goalRule]
  split <;> split <;> omega

@[coder_level 1] theorem goal_state_shown (width state objective : Nat) (h : state + 12 ≤ width) :
    (goalRule width state objective).title = 7 + state := by
  have : 7 + state ≤ width - 5 := by omega
  simp [goalRule, this]

@[coder_level 1] theorem objective_needs_state (width state objective : Nat)
    (h : (goalRule width state objective).objective ≠ 0) :
    (goalRule width state objective).title = 7 + state := by
  simp only [goalRule] at h ⊢
  split at h
  · split <;> omega
  · contradiction

-- Active, paused, blocked, usage limited, budget limited and complete, each
-- with an empty draft and an open command menu. The objective has 30 cells.
@[coder_level 1] def goalCases : List (List Nat) :=
  [6, 6, 7, 13, 14, 8].zipIdx.flatMap fun (state, i) =>
    [12, 24, 32, 40, 80, 120].flatMap fun width =>
      let r := goalRule width state 30
      List.replicate 2 [i, width, width, r.title, r.objective]

-- Window label widths include the two end caps, zero, and outer padding.
@[coder_level 0] structure Scenario where
  window : Nat
  overhead : Nat
  threshold : Option Nat
  reserve : Option Nat
  keep : Option Nat
  used : Nat

@[coder_level 3] def windowCases : List (List Nat) :=
  let scenarios : List Scenario := [
    ⟨1050000,12,none,none,none,0⟩,
    ⟨1050000,12,some 50000,none,none,809⟩,
    ⟨1050000,12,some 520000,none,none,300000⟩,
    ⟨1050000,12,some 800000,some 32768,none,750000⟩,
    ⟨1050000,12,none,some 0,none,272000⟩,
    ⟨1050000,12,none,none,none,272001⟩,
    ⟨1050000,12,none,some 64000,none,180000⟩,
    ⟨8192,9,none,none,none,2048⟩,
    ⟨128000,11,none,none,none,120000⟩,
    ⟨272000,11,none,none,none,40000⟩,
    ⟨273000,11,none,none,none,128000⟩,
    ⟨512000,11,none,none,none,64000⟩,
    ⟨2000000,9,none,none,none,123000⟩,
    ⟨8192,9,some 3000,some 512,some 2999,2000⟩,
    ⟨8192,9,some 3000,some 512,some 3000,0⟩,
    ⟨8192,9,none,some 8192,none,0⟩,
    ⟨8192,9,some 8193,none,none,0⟩,
    ⟨1050000,12,none,some 272000,none,0⟩,
    -- Legacy cache, Codex maximum, explicit setting, isolated gateway
    -- update, invalid maximum with documented fallback, gateway unchanged.
    ⟨872000,11,none,none,none,0⟩,
    ⟨872000,11,none,none,none,0⟩,
    ⟨128000,11,none,none,none,0⟩,
    ⟨872000,11,none,none,none,0⟩,
    ⟨872000,11,none,none,none,0⟩,
    ⟨512000,11,none,none,none,0⟩]
  scenarios.zipIdx.flatMap fun (s,i) =>
    let green := min s.window 272000
    match Compaction.resolve s.window green s.threshold s.reserve s.keep with
    | none => [[i]]
    | some budget => [40,80,121].map fun width =>
      let cells := width - s.overhead
      let r := ruler s.window cells green budget.reserve true s.threshold
      let red := if green < s.window then r.red else cells
      let filled := if s.used = 0 then 0 else max 1 (project s.window cells (min s.used s.window))
      [i, width, budget.limit, budget.reserve, cells, r.marker, red, r.reserveStart, r.reserveEnd, filled]

end Coder.ContextUI
