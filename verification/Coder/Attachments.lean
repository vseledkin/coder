import Coder.System.Levels
/- Journal positions stay reserved after deletion or rewind. Files are
   addressed by number. Ambiguous file numbers are excluded before replay. -/
namespace Coder.Attachments

@[coder_level 0] def largest := 2^64 - 1
@[coder_level 0] def advance (start count named : Nat) :=
  max (min largest (start + count)) named

@[coder_level 0] theorem monotone (start count named : Nat) (h : start ≤ largest) :
    start ≤ advance start count named ∧ named ≤ advance start count named := by
  unfold advance
  omega

@[coder_level 0] def owns (start stop n : Nat) : Bool := decide (start < n ∧ n ≤ stop)

@[coder_level 0] theorem disjoint (start mid stop n : Nat) (h : owns start mid n = true) :
    owns mid stop n = false := by
  simp [owns] at *
  omega

@[coder_level 0] def visible (start stop : Nat) (files : List Nat) := files.filter (owns start stop)

@[coder_level 0] theorem missing (start stop n : Nat) (files : List Nat) :
    n ∉ files → n ∉ visible start stop files := by
  simp [visible]
  grind

@[coder_level 0] theorem no_shift (start stop n : Nat) (files : List Nat) (h : stop < n) :
    n ∉ visible start stop files := by
  simp [visible, owns]
  omega

structure History where
  last : Nat := 0
  rows : List (List Nat) := []

def append (s : History) (id count : Nat) (named : List Nat) (files : List Nat) : History :=
  let stop := advance s.last count (named.foldl max 0)
  let shown := if named.isEmpty then visible s.last stop files else named.filter files.contains
  ⟨stop, s.rows ++ [id :: shown]⟩

def rewind (s : History) (keep : Nat) := { s with rows := s.rows.take keep }

theorem rewind_keeps_numbers (s : History) (keep : Nat) :
    (rewind s keep).last = s.last := rfl

@[coder_level 2] theorem never_reuse (s : History) (keep id count n : Nat) (files : List Nat)
    (past : n ≤ s.last) :
    n ∉ visible (rewind s keep).last (append (rewind s keep) id count [] files).last files := by
  simp [visible, owns, rewind_keeps_numbers]
  omega

@[coder_level 2] def runs : List (List Nat) :=
  let files := [1,3,5,7,8]
  let first := [1,2,3].foldl (fun s id => append s id 1 [] files) {}
  let kept := rewind (append first 4 2 [] files) 3
  let handoff := append kept 5 1 [7] files
  (append handoff 6 1 [] files).rows

end Coder.Attachments
