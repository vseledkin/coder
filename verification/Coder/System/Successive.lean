import Coder.System.ContinueCut

/-! One prepared native response with a supplied one-cent provider quote.
The early interruption prevents the completion tool, not the debit. The
preview, interruption return and OS lock probes are schedule expectations.
A writer verdict of `saved` predicts replacement even at equal contents. -/
namespace Coder.System.Successive
open Lifecycle ContinueCut

@[coder_level 1] def receipt (i : Nat) : Session.Receipt :=
  {counts := some ⟨100,80,5,0⟩, output := if i == 2 then none else some (if i == 1 then 80 else 79),
   charge := none,quote := some 10000000,update := if i == 3 then .progress else .complete}

@[coder_level 2] def code (s : RunVeto.State) : Nat :=
  match s.ui.driver.box.writer.book.localState.goal with
  | none => 0
  | some g => match g.status with
    | .active => 1 | .paused => 2 | .usageLimited => 3 | .complete => 6 | .budgetLimited => 7
    | _ => 8

@[coder_level 2] def entered := run Demo.live [.input (.indicator true),.input (.issue true none),
    .input (.key (some .pause)),.input (.key (some .clear))]

@[coder_level 3] def paid (i : Nat) := step entered (.input (.reply ⟨⟨7,1,1,1⟩,receipt i⟩))

@[coder_level 3] def deliver (s : RunVeto.State) (v : BusyGoal.Verb) (busy : Bool) :=
  let t := step s (.input (.acquire (if busy then .failed else .current)))
  let cmd := LeasedMail.Action.deliver (some v) {}
  let post := (ParkedDriver.route (LeasedMail.frame t.ui.driver) (.deliver (some v) {})).post
  let saved := post.any fun a => (Goal.route t.ui.driver.box.writer a).any fun p =>
    AccountedGoal.result t.ui.driver.box.writer.book p.1 == .saved
  (run t [.input cmd,.input .release],post.isSome,saved)

@[coder_level 3] def row (i : Nat) : List Nat :=
  let p := paid i
  let q := run p [.input (.park false),.input .release]
  let (a,gate1,write1) := deliver q .pause (i == 4)
  let (b,gate2,write2) := deliver a .clear false
  let need := code b != 0
  let z := if need then run b [.input (.acquire .current),.input (.direct .clear {} none)] else b
  let book := p.ui.driver.box.writer.book
  let bill := z.ui.driver.box.writer.book.meter.bill
  [i,if i == 3 then 1 else 4,if i == 3 then 0 else code p,entered.veto.toNat,1,
    code p,used book.localState,book.meter.bill.complete.toNat,1,code q,gate1.toNat,code a,
    write1.toNat,gate2.toNat,code b,write2.toNat,(need && code z == 0).toNat,code z,
    bill.calls,(bill.cost + bill.extra) / 10000000,221111]

@[coder_level 3] theorem twins :
    entered.ui.driver.box.mail.length = 2 ∧ entered.ui.driver.box.writer.book.localState.pending ∧
    (row 0)[11]? = some 6 ∧ (row 4)[11]? = some 6 ∧ (row 0)[13]? = some 0 ∧
    (row 4)[13]? = some 1 ∧ (row 0).drop 17 = (row 4).drop 17 := by
  decide +kernel
end Coder.System.Successive

@[coder_level 4] def Coder.successiveStops := (List.range 5).map System.Successive.row
