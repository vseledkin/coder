import Coder.System.Levels
/- A zero count is omitted. A bare zero following an operator is the
   start-of-line motion. Both written counts are bounded decimal inputs. -/
namespace Coder.Vim

def limit := 999
def digit (n v : Nat) := min (n * 10 + v) limit
def combine (op motion : Nat) := min (max op 1 * max motion 1) limit

theorem digit_bound (n v : Nat) : digit n v ≤ limit := Nat.min_le_right ..

theorem product_bound (op motion : Nat) :
    1 ≤ combine op motion ∧ combine op motion ≤ limit := by
  have positive := Nat.mul_pos (show 0 < max op 1 by omega) (show 0 < max motion 1 by omega)
  unfold combine limit
  omega

theorem swap (op motion : Nat) : combine op motion = combine motion op := by
  simp [combine, Nat.mul_comm]

theorem exact_count (op motion : Nat) (a : op > 0) (b : motion > 0)
    (fits : op * motion ≤ limit) : combine op motion = op * motion := by
  simp [combine, Nat.max_eq_left a, Nat.max_eq_left b, Nat.min_eq_left fits]

-- The intermediate results fit even on a 32-bit target.
theorem machine_bounds (op motion v : Nat) (a : op ≤ limit) (b : motion ≤ limit)
    (h : v < 10) : op * 10 + v < 2^32 ∧ max op 1 * max motion 1 < 2^32 := by
  unfold limit at a b
  have := Nat.mul_le_mul (show max op 1 ≤ 999 by omega) (show max motion 1 ≤ 999 by omega)
  omega

-- At the first word, dw consumes whole words and d0 is empty.
@[coder_level 1] def cut (op : Nat) (motion : Option Nat) (xs : List Nat) :=
  xs.drop (motion.map (combine op) |>.getD 0)

theorem retains_suffix (op : Nat) (motion : Option Nat) (xs : List Nat) :
    (cut op motion xs).length ≤ xs.length := by simp [cut]

@[coder_level 1] def runs : List (List Nat) :=
  let cases : List (Nat × Option Nat) := [(0,some 0), (2,some 0), (0,some 3),
    (2,some 3), (3,some 2), (99,some 999), (0,none), (2,none)]
  let original := List.range 9
  cases.map fun (op, motion) => [(cut op motion original).length, original.length]

def source := r#"//! Combine normal-mode operator and motion counts.

// Rust guideline compliant 2026-08-12

// Limit work per keystroke, including counts supplied on both sides of an operator.
const LIMIT: usize = "# ++ toString limit ++ r#";

pub(super) fn digit(value: usize, next: usize) -> usize {
    (value * 10 + next).min(LIMIT)
}

pub(super) fn combine(operator: usize, motion: usize) -> usize {
    (operator.max(1) * motion.max(1)).min(LIMIT)
}
"#

end Coder.Vim
