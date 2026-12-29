import Coder.System.Levels
/-! Negative controls are indexed by plan position, not theorem name. A verdict
is true only for the intended refutation. Process execution and diagnostic
classification are observed inputs, not claims about the Lean executable. -/
namespace Coder.ControlPool

@[coder_level 0] abbrev Result := Nat × Bool

-- The executor yields submission order. Compare the complete index sequence,
-- so a duplicate cannot stand in for a missing result, even with equal counts.
def accept (count : Nat) (report : List Result) : Bool :=
  count > 0 && report.map Prod.fst == List.range count && report.all Prod.snd

theorem coverage (n : Nat) (xs : List Result) (ok : accept n xs = true) :
    xs.map Prod.fst = List.range n ∧ (xs.map Prod.fst).Nodup ∧
    ∀ x ∈ xs, x.2 = true := by
  simp only [accept, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨ok.1.2, by rw [ok.1.2]; exact List.nodup_range, ok.2⟩

-- For any completion order of the same indexed verdicts, the checked report
-- agrees with requiring every refutation in serial plan order.
theorem serial_equivalent (n : Nat) (verdict : Nat → Bool) (finished report : List Result)
    (jobs : finished.Perm ((List.range n).map (fun i => (i, verdict i))))
    (gather : report.Perm finished) (ordered : report.map Prod.fst = List.range n) :
    accept n report = (n > 0 && (List.range n).all verdict) := by
  have same : report.all Prod.snd = ((List.range n).map (fun i => (i, verdict i))).all Prod.snd :=
    (gather.trans jobs).all_eq
  simp [accept, ordered, same, Function.comp_def]

theorem failed (n : Nat) (xs : List Result) (i : Nat) (bad : (i, false) ∈ xs) :
    accept n xs = false := by
  cases ok : accept n xs with
  | false => rfl
  | true => exact (Bool.false_ne_true ((coverage n xs ok).2.2 _ bad)).elim

def runs : List (List Nat) :=
  let a := (0,true)
  let b := (1,true)
  let reports : List (List Result) := [[a,b], [a], [a,a], [b,a], [a,b,b], [a,(1,false)]]
  [reports.map (fun xs => (accept 2 xs).toNat), [(accept 0 []).toNat]]

end Coder.ControlPool
