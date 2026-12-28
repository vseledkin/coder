import Coder.System.Levels
import Coder.Sigil.Recovery

/-! The stored count is a measurement of a specific request and history
prefix, not of the current session in general. Identity checks are abstract:
this model makes no assumption about how the identities are computed. -/
namespace Coder.SigilCheckpoint

@[coder_level 1] def estimate (request prefixMatches : Bool) (prior tail raw : Nat) :=
  if request && prefixMatches && prior > 0 then prior + tail else raw

@[coder_level 1] theorem stale (r p : Bool) (prior tail raw : Nat) (h : r = false ∨ p = false) :
    estimate r p prior tail raw = raw := by rcases h with h|h <;> simp [estimate,h]

@[coder_level 1] theorem zero_unknown (r p : Bool) (tail raw : Nat) : estimate r p 0 tail raw = raw := by
  simp [estimate]

-- For the fixture, the measured 40 plus the short tail fits. A raw
-- 8,200-character assistant item alone exceeds the 1,000-token threshold.
def row (request prefixMatches : Bool) (prior := 40) :=
  let fits := decide (estimate request prefixMatches prior 100 2050 ≤ 1000)
  let t := if fits then ({path := [1]} : SigilFrames.Trace) else SigilRecovery.batch [.ok]
  [t.sent, t.reported, t.saved.toNat] ++ t.path

@[coder_level 1] theorem decision (r p : Bool) (tail raw : Nat) (small : tail ≤ 960) (big : 1000 < raw) :
    estimate r p 40 tail raw ≤ 1000 ↔ r = true ∧ p = true := by
  cases r <;> cases p <;> simp [estimate] <;> omega
end Coder.SigilCheckpoint

open Coder.SigilCheckpoint in
def Coder.sigilCheckpoint := [row true true, row true false, row false true, row true true 0]
