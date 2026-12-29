import Coder.System.ActiveReplay

/-! Goal ownership at manual compaction. A killed ordinary main has no
summary intent, while a killed summary does. Account for the old intent
under the saved status before parking the run. A fresh manual command
checks spending on that recovered meter and has no goal-running privilege. -/
namespace Coder.System.ManualReplay
open ActiveReplay (beginState first summary)
open Session (Receipt)
open AccountedGoal (Joint)

@[coder_level 0] def partialUsage : Receipt :=
  let fallback := Pricing.call none 0 ActiveReplay.tariff (some 30000)
  {summary with output := none, charge := fallback.charge,quote := some fallback.quote}

@[coder_level 1] structure Snapshot where
  owner : Joint := beginState 123
  estimated : Bool := false
  wire : Nat := 1
  attempts : Nat := 0
  parts : List Receipt := []
  installed : Nat := 0

@[coder_level 1] inductive Event where
  | park
  | cutMain
  | purchase (manual : Bool) (cap : Option Nat) (reply : Option Receipt) (install : Bool)

@[coder_level 2] def restart (s : Snapshot) :=
  {s with owner := MultiWindow.step s.owner (.boundary .reopen none)}

-- The first turn supplied the objective, every summary is one part and
-- only completed usable text is eligible to replace the history.
@[coder_level 3] def act (s : Snapshot) : Event → Snapshot
  | .park => restart s
  | .cutMain => restart {s with wire := s.wire + 1}
  | .purchase manual cap answer install =>
    let a := {s with attempts := s.attempts + 1}
    if manual == Lifecycle.active s.owner.localState || !AccountedGoal.allowed s.owner.meter cap then a
    else
      let r := answer.getD SummaryCut.absent
      let t := {a with
          owner := SummaryCut.post s.owner r,
          estimated := SummaryCut.estimated s.estimated s.owner r,
          wire := s.wire + 1, parts := s.parts ++ [r],
          installed := s.installed + (answer.isSome && install).toNat}
      if answer.isSome then t else restart t

@[coder_level 1] def purchase (r : Receipt) := Event.purchase true none (some r) true
@[coder_level 1] def histories : List (List Event) :=
  [[.park,purchase summary], [.park,purchase partialUsage],
   [.cutMain,.purchase true none (some summary) false,.purchase true (some 40000000) (some summary) true],
   [.park,.purchase true none none false,purchase summary],
   [.purchase false none none false,purchase summary],
   [.purchase false none (some summary) false,.park,purchase summary]]

@[coder_level 4] def row (events : List Event) : List Nat :=
  let s := events.foldl act {}
  let l := s.owner.meter.bill
  let g := s.owner.localState.goal
  let status := match g.map (·.status) with
    | some .paused => 1
    | some .usageLimited => 2
    | some .budgetLimited => 3
    | _ => 0
  let writes := ((first :: s.parts).map fun r => (r.sample.map (·.written)).getD 0).sum
  [s.wire,status,Lifecycle.used s.owner.localState,s.estimated.toNat,l.calls,s.attempts,
    s.parts.length,s.installed,l.input,l.cached,writes,l.output,l.cost / 1000,l.extra / 1000,
    l.priced.toNat,l.complete.toNat]

@[coder_level 3] theorem different_owner :
    let s := act {} (.purchase false none none false)
    let t := act (restart {}) (.purchase true none none false)
    s.owner.meter.bill = t.owner.meter.bill ∧
    s.owner.localState.goal.map (·.status) = some .usageLimited ∧
    t.owner.localState.goal.map (·.status) = some .paused ∧
    s.estimated ∧ ¬ t.estimated ∧
    (act s (purchase summary)).owner.meter.bill.priced = false ∧
    (act t (purchase summary)).owner.meter.bill.priced = false := by
  exact ⟨rfl,rfl,rfl,rfl,by decide,rfl,rfl⟩

@[coder_level 3] theorem capped :
    let s := act (act {} .cutMain) (.purchase true none (some summary) false)
    let t := act s (.purchase true (some 40000000) (some summary) true)
    s.owner.meter.bill.cost < 40000000 ∧ 40000000 < s.owner.meter.bill.cost + s.owner.meter.bill.extra ∧
    t.owner = s.owner ∧ t.attempts = s.attempts + 1 ∧ t.parts = s.parts ∧ t.wire = s.wire := by
  exact ⟨by decide,by decide,rfl,rfl,rfl,rfl⟩
end Coder.System.ManualReplay

@[coder_level 4] def Coder.manualOwnership :=
  System.ManualReplay.histories.flatMap fun xs => List.replicate 2 (System.ManualReplay.row xs)
