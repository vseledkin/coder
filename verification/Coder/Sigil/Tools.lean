import Coder.System.Levels
import Coder.Journal
import Coder.Sigil.Loopback

/-! Ordered fixture effects. The durable prefix counts recorded results, not
actual launches: the worker may die after an observable effect but before
writing its result. Restoring a pending tail never authorizes a replay. -/
namespace Coder.SigilTools

@[coder_level 0] inductive Call | alpha | beta | nonzero | incomplete | malformed | unknown | denied
  deriving DecidableEq

@[coder_level 1] def runnable : Call → Bool
  | .alpha | .beta | .nonzero => true
  | _ => false

@[coder_level 1] def release (grant : Bool) (seen ids : List Nat) (calls : List Call) : List Call :=
  if grant && (seen ++ ids).Nodup && ids.length == calls.length then calls.filter runnable else []

@[coder_level 1] theorem no_grant (seen ids : List Nat) (cs : List Call) : release false seen ids cs = [] := by
  simp [release]

@[coder_level 1] theorem duplicate_blocks (seen ids : List Nat) (cs : List Call) (bad : ¬(seen ++ ids).Nodup) :
    release true seen ids cs = [] := by simp [release,bad]

@[coder_level 1] theorem incomplete_blocked (grant : Bool) (seen ids : List Nat) (cs : List Call) :
    .incomplete ∉ release grant seen ids cs := by
  unfold release; split <;> simp [runnable]

theorem prefix_once (s : Journal.Ledger) (xs : List Bool) :
    let p := Journal.checkpoint s xs
    Journal.recover (Journal.recover s p) p =
      ⟨s.generation + 1, ⟨s.totals.tools + xs.length, s.totals.bash + xs.count true⟩,s.replies + 1⟩ := by
  dsimp only
  rw [Journal.once, Journal.recovered_prefix]

@[coder_level 0] def code : Call → Nat
  | .alpha => 1 | .beta => 2 | .nonzero => 3 | .incomplete => 4
  | .malformed => 5 | .unknown => 6 | .denied => 8

-- Status, HTTP replies, durable model calls, tool results, recorded Bash
-- exits, observed process logs, recoveries and the final ordered output slots.
@[coder_level 1] def row (status replies : Nat) (calls : List Call) (interrupted := 0) :=
  let counters := (calls.map runnable).foldl Journal.record {}
  let crashed := decide (interrupted > 0)
  [status,replies,replies,counters.tools,counters.bash,counters.bash + crashed.toNat,crashed.toNat] ++
    calls.map code ++ List.replicate interrupted 7

-- SIGINT is not process death: the shell returns an interruption without
-- an exit code even though the external sink changed. Keep
-- the suffix pending and close the turn in the same invocation.
@[coder_level 0] def cancelled (suffix : Nat) :=
  let counters := Journal.record {} false
  [4,1,1,counters.tools,counters.bash,1,0,9] ++ List.replicate suffix 7

@[coder_level 0] theorem cancelled_suffix (n : Nat) : (cancelled n).drop 8 = List.replicate n 7 := by
  simp [cancelled]

-- The failed write follows a visible second launch. Only the earlier result
-- is durable. The reservation retains its debit until recovery on reopen.
@[coder_level 1] def writeFailure := row 0 2 [.alpha] 1 ++ [1,0]

@[coder_level 0] theorem writeFailure_prefix : writeFailure.drop 7 = [1,7,1,0] := by decide

@[coder_level 1] def cases := [row 0 2 [.alpha,.beta], row 0 2 [.alpha,.incomplete],
  row 0 2 [.alpha,.incomplete], row 0 2 [.malformed,.unknown,.nonzero],
  row 1 1 [], row 1 2 [.alpha], row 2 1 [.alpha], row 0 2 [.denied],
  row 0 2 [] 2, row 0 2 [.alpha] 1, cancelled 1, writeFailure]
end Coder.SigilTools

@[coder_level 1] def Coder.sigilTools := SigilTools.cases
