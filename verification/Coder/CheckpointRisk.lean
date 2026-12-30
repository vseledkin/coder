import Coder.System.Levels
import Coder.Continuation
import Coder.CoreContext

/-! Downside is the sum of losses at each stopping time, not the loss of
an averaged path. Compare integer numerators with a common denominator. -/
namespace Coder.CheckpointRisk
open ProviderCache Adaptive

@[coder_level 0] def downside (cost : Action → List Nat → Option Nat) (xs : List Nat) : Option Nat := do
  let losses ← xs.mapM fun n => do
    let keep ← cost .keep [n]
    let change ← cost .reset [n]
    return change - keep
  return losses.sum

@[coder_level 1] def accept (cost : Action → List Nat → Option Nat) (xs : List Nat) (risk : Nat) :=
  if risk = 0 then rewrite (cost .keep xs) (cost .reset xs)
  else rewrite (cost .keep xs) (do return (← cost .reset xs) + risk * (← downside cost xs))

@[coder_level 3] def decision (c : Config) (m : Mode) (h : History) (i : Input) (xs : List Nat) (risk : Nat) :=
  guardAction c m h i (h.measured && accept (Continuation.price c h (delta m i)) xs risk)

@[coder_level 3] theorem neutral (c : Config) (m : Mode) (h : History) (i : Input) (xs : List Nat) :
    decision c m h i xs 0 = Continuation.pick c m h i xs := rfl

@[coder_level 1] theorem monotone (cost : Action → List Nat → Option Nat) (xs : List Nat) (a b : Nat)
    (le : a ≤ b) (win : accept cost xs b = true) : accept cost xs a = true := by
  cases k : cost .keep xs <;> cases r : cost .reset xs <;> cases d : downside cost xs <;>
    by_cases az : a = 0 <;> by_cases bz : b = 0 <;>
    simp [accept,k,r,d,az,bz,rewrite] at win ⊢ <;> try omega
  rename_i loss
  have := Nat.mul_le_mul_right loss le
  omega

@[coder_level 1] theorem fewer (c : Config) (m : Mode) (h : History) (i : Input) (xs : List Nat) (a b : Nat)
    (le : a ≤ b) (win : decision c m h i xs b = .reset) : decision c m h i xs a = .reset := by
  have less := monotone (Continuation.price c h (delta m i)) xs a b le
  simp only [decision,guardAction,Bool.and_eq_true] at *
  split at win <;> split <;> grind

@[coder_level 1] theorem voluntary (c : Config) (m : Mode) (h : History) (i : Input) (xs : List Nat) (risk : Nat)
    (room : h.size + delta m i ≤ c.cap) (win : decision c m h i xs risk = .reset) :
    h.measured = true ∧ ∃ k r, Continuation.price c h (delta m i) .keep xs = some k ∧
       Continuation.price c h (delta m i) .reset xs = some r ∧ r < k :=
  Continuation.strict_reset c m h i xs room (fewer c m h i xs 0 risk (Nat.zero_le _) win)

@[coder_level 1] theorem capacity (c : Config) (h : History) (i : Input) (xs : List Nat) (risk : Nat)
    (valid : i.pin ≤ i.growth ∧ h.pinned ≤ h.size) (over : h.size + delta .hybrid i > c.cap) :
    decision c .hybrid h i xs risk = if fits c h (delta .hybrid i) then .reset else .stop := by
  simp [decision, guardAction, Nat.not_lt.mpr valid.1, Nat.not_lt.mpr valid.2, over, Nat.not_le.mpr over]

theorem safe (c : Config) (m : Mode) (h : History) (r : Row) (xs : List Nat) (risk : Nat)
    (go : decision c m h r.now xs risk ≠ .stop) :
    let next := advance c m h r (decision c m h r.now xs risk)
    h.pinned + r.now.pin ≤ next.size ∧ next.size ≤ c.cap := safe_guard c m h r _ go

-- A deterministic host checkpoint has no summary generation request. Its
-- first demand loses reuse, then both branches model repeated demand using
-- their own tier and explicit reads. Reject any unmodeled write forecast.
@[coder_level 1] structure Branch where
  first : Request
  later : Request

@[coder_level 1] def costs (keep reset : Branch) (a : Action) (xs : List Nat) :=
  let b := if a = .reset then reset else keep
  Continuation.weighted [b.first] b.later xs 31

@[coder_level 1] def native (m : Mode) (pressure : Bool) (writes : Nat) (keep reset : Branch) (xs : List Nat) :=
  pressure || (writes == 0 && match m with
    | .economic => accept (costs keep reset) [7] 0
    | .hybrid => accept (costs keep reset) xs 1
    | _ => false)

@[coder_level 1] theorem preserve_prefix (writes : Nat) (keep reset : Branch) (xs : List Nat) :
    native .first false writes keep reset xs = false := by simp [native]

@[coder_level 1] theorem no_writes (m : Mode) (writes : Nat) (keep reset : Branch) (xs : List Nat)
    (w : 0 < writes) : native m false writes keep reset xs = false := by
  simp [native, Nat.ne_of_gt w]

@[coder_level 3] theorem unmeasured (m : Mode) (writes : Nat) (keep reset : Branch) (xs : List Nat)
    (missing : keep.first.reads = none) : native m false writes keep reset xs = false := by
  cases m <;> simp [native,accept,costs,Continuation.weighted,total,List.mapM_cons,charge,missing,rewrite]

-- One adverse stopping point, one favorable. At weight two, the exact
-- penalty equals expected savings, so the original prefix must survive.
@[coder_level 0] def pair : Branch × Branch :=
  let rates : List Int := [2,1,2,4,1]
  (⟨⟨2,some 2,0,0,0,rates⟩,⟨2,some 0,0,0,0,rates⟩⟩,
   ⟨⟨2,some 0,0,0,0,rates⟩,⟨0,some 0,0,0,0,rates⟩⟩)

@[coder_level 1] def receipt :=
  let f := costs pair.1 pair.2
  [[(f .keep [0,2]).getD 0, (f .reset [0,2]).getD 0, (downside f [0,2]).getD 0],
   [0,1,2,3].map fun w => (accept f [0,2] w).toNat,
   [0,1,2,3].map fun w => (accept f [1,1] w).toNat]

@[coder_level 1] theorem risk_tie : receipt = [[12,8,2],[1,1,0,0],[1,1,1,1]] := by decide

-- A repeated nontrivial file. These representative token counts lie in the
-- same decision regions as the loopback requests; serialization is not proved.
@[coder_level 1] def wire :=
  let rates : List Int := [10,1,10,20,40]
  [Mode.first,.economic,.hybrid].flatMap fun m =>
    [some 9000,some 0,none].map fun hits =>
      let keep : Branch := ⟨⟨10000,hits,0,0,25,rates⟩, ⟨10000,some 10000,0,0,25,rates⟩⟩
      let reset : Branch := ⟨⟨9300,some 0,0,0,25,rates⟩, ⟨9300,some 9300,0,0,25,rates⟩⟩
      let edit := native m false 0 keep reset [7]
      [(!edit).toNat, edit.toNat, 1, 1]
end Coder.CheckpointRisk

@[coder_level 1] def Coder.riskReplay := Coder.CheckpointRisk.receipt
@[coder_level 1] def Coder.nativePolicies := Coder.CheckpointRisk.wire
