import Coder.System.GoalDelivery
import Coder.System.DelayedReplay

/-! The two guards need not coincide. Compare the actual four fixture
prefixes and separately test cases that distinguish the stronger policy. -/
namespace Coder.System.Goal.Controls
open Lifecycle AccountedGoal

@[coder_level 2] def launch : Input := .work ⟨none,.command (.replace ⟨9,13⟩ (some 100) .plain) {}⟩
@[coder_level 2] def park : Input := .work ⟨none,.stop false⟩
@[coder_level 2] def change (n : Nat) : Input := .work ⟨none,.command (.edit (some ⟨n,11⟩)) {}⟩
@[coder_level 2] def gap (pause peer : Bool) : List Input :=
  [.work ⟨none,.dispatch true⟩,
   .work ⟨none,.reply ⟨⟨7,1,1,1⟩,DelayedReplay.receipt pause⟩⟩,park] ++
  if peer then [change 10,.work ⟨none,.reopen⟩] else []

@[coder_level 2] def seen : Token := ⟨7,1,1⟩

-- The advisory monitor supplies the panel; authority comes only from the
-- successful start, and every book is compared including unknown prices.
@[coder_level 3] theorem schedules (pause peer : Bool) :
    let v : BusyGoal.Verb := if pause then .pause else .clear
    let base := step (initial 7) launch
    let s := execute base (gap pause peer)
    let u := step s (.delayed seen v true {})
    let f := GuardedBusy.run (BusyGoal.start 7) (DelayedReplay.launchReply pause ++
      [.input (.interrupt v),.stop false] ++
      if peer then [.peerEdit true ⟨10,11⟩ {}] else [])
    let g := GuardedBusy.step f (.deliver true {})
    base.slot = some seen ∧ active base.book.localState ∧
    f.ui.delayed = some ⟨v,sample base⟩ ∧ f.book = s.book ∧
    admits s seen true = !peer ∧ u.book = g.book ∧ u.slot = none ∧
    u.book.meter.bill.calls = 1 ∧
    (if peer then (GuardedBusy.route f (.deliver true {})).notice = .rejected ∧ u.book = s.book
     else (GuardedBusy.route f (.deliver true {})).notice = .owner .saved) := by
  cases pause <;> cases peer <;> refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  all_goals simp only [Bool.false_eq_true,↓reduceIte]
  all_goals first | exact ⟨rfl,rfl⟩ | rfl

@[coder_level 3] theorem disallowed :
    let a := step (initial 7) launch
    let s := execute a (gap false false)
    let resume := Input.work ⟨none,.command .resume {}⟩
    let next := execute s [resume,park]
    let d : BusyGoal.Intent := ⟨.clear,sample a⟩
    let reloaded := step s (.work ⟨none,.reopen⟩)
    let edited := execute s [change 10,change 9]
    let other := step (step (initial 8) launch) park
    let failed := step s (.delayed seen .clear true {persist := false})
    GuardedBusy.agrees d next.book.localState ∧ next.slot = some ⟨7,1,2⟩ ∧
    GuardedBusy.agrees d reloaded.book.localState ∧ edited.book.localState.revision = 3 ∧
    edited.book.localState.goal = s.book.localState.goal ∧
    other.slot = some ⟨8,1,1⟩ ∧ failed.book.localState = s.book.localState ∧
    admits s seen true ∧ !admits s seen false ∧
    [a,next,reloaded,edited,other,failed].all (fun t => !admits t seen true) := by decide

end Coder.System.Goal.Controls
