import Coder.System.Levels
import Coder.Sigil.Frames
import Coder.ProviderCache

/-! Full HTTP fixture. Project a single planned batch and the surrounding
outer iterations. A transport overflow is a physical main request, not a
settled model turn. Admission is supplied by the native spending policy;
no conversion from token counters to money is assumed here. -/
namespace Coder.SigilRecovery
open SigilFrames SigilCompaction

@[coder_level 0] inductive Retry | answer | overflow | exhausted deriving DecidableEq

@[coder_level 0] def full : Context := ⟨.full, false, false, false⟩

@[coder_level 0] structure Scenario where
  counters : List Nat
  summaries : Nat
  turns : Nat
  uncertain : Bool := false

-- Exit, main sends, summary sends, reported summaries, archives, settled
-- ordinary turns, skipped automatic probes, post-probe checks, child visits.
@[coder_level 0] def row (exit main turns skips checks : Nat) (t : Trace) : Scenario :=
  { counters := [exit, main, t.sent, t.reported, t.saved.toNat, turns, skips, checks] ++ t.path
    summaries := t.reported, turns := turns }

@[coder_level 1] def automatic (t : Trace) (blocked := false) :=
  let main := (!blocked).toNat
  row (if blocked then 3 else 0) main main 0 1 t

def forced (t : Trace) (next : Retry) :=
  let batch := {t with path := 1 :: t.path} -- initial automatic probe fits
  match graphOverflow full (if t.saved then .replaced else .unchanged) with
  | .nextIteration => match next with
    | .answer => row 0 2 1 1 1 batch
    | .overflow => row 1 2 0 1 1 batch
    | .exhausted => row 2 1 0 0 1 batch
  | _ => row 1 1 0 0 1 batch

@[coder_level 1] theorem failed_no_retry (t : Trace) (next : Retry) (h : t.saved = false) :
    (forced t next).counters.take 2 = [1,1] := by
  simp [forced, graphOverflow, full, eligible, h, row]

theorem retry_needs_turn (t : Trace) (h : t.saved = true) :
    (forced t .exhausted).counters.take 2 = [2,1] ∧ (forced t .overflow).counters.take 2 = [1,2] := by
  simp [forced, graphOverflow, full, eligible, h, row]

@[coder_level 1] theorem blocked_never_sends_main (t : Trace) : (automatic t true).counters[1]? = some 0 := rfl

def batch (ps : List Part) (smaller := true) (same := true) := probe ps smaller same false

-- After recovery, a decoded cutoff re-arms automatic probing. The next
-- iteration below threshold measures again before sending the final request.
def rearmed :=
  let t := batch [.ok]
  let ctx := update (update full .forcedReplacement) .decoded
  let check := (eligible ctx .overflow).toNat
  row 0 3 2 1 (1+check) {t with path := 1 :: t.path ++ List.replicate check 1}

def cases := [automatic (batch [.ok]), automatic (batch [.invalid]),
  automatic (batch [.ok] false), automatic (batch [.ok] true false),
  {automatic (batch [.lost]) with uncertain := true}, automatic (batch [.ok,.pending]),
  automatic (batch [.ok]) true, automatic (batch [.ok,.ok]),
  automatic (batch [.ok,.denied]) true, forced (batch []) .answer,
  forced (batch [.ok]) .answer, forced (batch [.ok]) .overflow,
  forced (batch [.ok]) .exhausted, forced (batch [.invalid]) .answer,
  automatic (batch [.lost]), automatic {batch [.lost] with reported := 1},
  automatic (batch [.ok,.ok,.ok]), rearmed,
  {automatic (batch [.ok,.pending]) with uncertain := true}, automatic (batch [.denied])]

-- Microdollars for the synthetic tariff only. Every completed fixture call
-- reports 40 total input (below the 4800-token tier), five writes including
-- two extended, and two output. The summary reports eight reads, main zero.
@[coder_level 1] def expense (summaries ordinary : Nat) (uncertain : Bool) : Option Nat :=
  let request (reads : Option Nat) : ProviderCache.Request := ⟨40, reads, 5, 2, 2, [2,1,3,5,4]⟩
  let calls := List.replicate summaries (request (some 8)) ++ List.replicate ordinary (request (some 0))
  if uncertain then none else ProviderCache.total calls

@[coder_level 1] theorem fixture_cap : (expense 1 0 false).any (· ≥ 50) = true ∧ expense 0 1 true = none := by decide

-- A definitive rejection and a timeout take the same graph path. Only
-- the timeout (or an unresolved intent at restart) leaves cost unknown.
@[coder_level 3] def priced (s : Scenario) :=
  let charge := expense s.summaries s.turns s.uncertain
  s.counters ++ [charge.isSome.toNat] ++ charge.toList
end Coder.SigilRecovery

@[coder_level 3] def Coder.sigilRecovery := SigilRecovery.cases.map SigilRecovery.priced
