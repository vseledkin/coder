import Coder.System.GoalResume

/-! Connect the durable goal receipt to explicit restarts. Reopening is
not user intent; only the subsequent Restart events may request work. -/
namespace Coder.System.GoalResume
open Session

-- No later successful reply repairs missing price evidence for an earlier one.
@[coder_level 2] theorem unpriced_history (c : Config) (events : List Restart) (s : Saved)
    (missing : s.state.bill.priced = false) :
    (events.foldl (restart c) s).state.bill.priced = false := by
  induction events generalizing s with
  | nil => exact missing
  | cons e es ih =>
    rw [List.foldl_cons]
    apply ih
    unfold restart
    rw [submit_eq]
    split
    · exact missing
    · simp [posted,dispatched,reset,Accounting.record,missing]

variable (j : Recovery.Job) (cut : Recovery.Cut)

-- The ordered model identifiers of earlier calls are supplied by the
-- journal. The new one belongs to the reserved request, not to a restart.
def recovered (prior : List Nat) (model : Nat) : Saved :=
  {state := (Recovery.reopen j (Recovery.interrupt j cut)).session, models := prior ++ [model]}

theorem handoff (prior : List Nat) (model : Nat)
    (reach : Reachable (machine j.config) j.source) (owed : j.source.pending = true)
    (matched : prior.length = j.source.bill.calls) :
    Consistent j.config (recovered j cut prior model) := by
  have durable := Recovery.durable j cut reach owed
  refine ⟨?_,durable.1.1,Recovery.balanced j cut reach owed,?_⟩
  · rw [recovered,Recovery.normalize]; rfl
  · simp [calls,recovered,Recovery.normalize,Recovery.settled,Recovery.park,posted,
      Accounting.record,matched]

theorem capped_after_recovery (prior : List Nat) (model : Nat) (events : List Restart)
    (reach : Reachable (machine j.config) j.source) (owed : j.source.pending = true)
    (unknown : j.receipt.charge = none) (attempt : Restart) (limit : Nat)
    (cap : attempt.cap = some limit) :
    let t := events.foldl (restart j.config) (recovered j cut prior model)
    spent t.state = none ∧ restart j.config t attempt = t := by
  have active := (Session.balanced j.config reach).1 owed
  have bill := (Recovery.usage_once j cut active).2.1
  have lost : (recovered j cut prior model).state.bill.priced = false := by
    simp [recovered,bill,Accounting.record,Receipt.call,unknown]
  have noPrice := unpriced_history j.config events _ lost
  have absent : spent (events.foldl (restart j.config) (recovered j cut prior model)).state = none := by
    simp [spent,Accounting.publish,noPrice]
  refine ⟨absent,denied _ _ _ _ _ ?_⟩
  simp [cap,absent,Spending.policy,Spending.rules,Spending.Pattern.test]

end Coder.System.GoalResume

namespace Coder.System.Handoff
open GoalResume

-- The capped requests are refused before sending. The one uncapped
-- request has a provider-supplied two-cent charge and explicitly pauses.
@[coder_level 4] def stages (graph : Bool) (cut : Recovery.Cut) :=
  let c := Recovery.fixture.config
  let saved := recovered Recovery.fixture cut [] 0
  let attempt := fun run cap => Restart.mk graph 0 run cap (billed .pause 2)
  let first := restart c saved (attempt 43 (some 1000000000))
  let priced := restart c first (attempt 44 none)
  let last := restart c priced (attempt 45 (some 1000000000))
  [saved,first,priced,last]

@[coder_level 0] def snapshot (s : Saved) : List Nat :=
  [calls s,s.state.goal.used,s.models.length,s.state.bill.priced.toNat,s.state.bill.cost / 10000000]

@[coder_level 4] def row (graph : Bool) (code : Nat) (cut : Recovery.Cut) :=
  [graph.toNat,code] ++ (stages graph cut).flatMap snapshot

@[coder_level 4] theorem witnesses :
    Consistent Recovery.fixture.config (recovered Recovery.fixture .recorded [] 0) ∧
    (stages true .recorded).map calls = [1,1,2,2] ∧
    (stages false .reserved).map (fun s => Session.spent s.state) = [none,none,none,none] := by
  exact ⟨handoff _ _ _ _ Recovery.witnesses.1 Recovery.witnesses.2.1 rfl, by decide⟩

end Coder.System.Handoff

open Coder.System.Handoff in
@[coder_level 4] def Coder.goalHandoff := [false,true].flatMap fun graph =>
  [row graph 1 .reserved,row graph 4 .recorded]
