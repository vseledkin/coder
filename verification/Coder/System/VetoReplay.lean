import Coder.System.ContinueCut

/-! Compare pre-busy Enter with the same input on an already retired run.
The first answer is supplied, not inferred from the key. The two pre-busy
cuts differ in when Control begins, not when the screen applies Active.
Both project to the same enter/indicator order. A reminder is predicted
for a successful logical continuation, not for an HTTP retry. -/
namespace Coder.System.VetoReplay
open ContinueCut

@[coder_level 1] def answer : Session.Receipt :=
  {counts := some ⟨10,2,0,0⟩,output := some 1,charge := none,quote := some 10000000,
   update := .progress}

@[coder_level 2] def again := run Demo.live [.input (.park false),.input .release,
  .input (.acquire .current),.input (.direct .resume {} none)]

@[coder_level 2] def pay (s : RunVeto.State) :=
  let t := run s [.input (.indicator true),.input (.issue true none)]
  step t (.input (.reply ⟨Lifecycle.key t.ui.driver.box.writer.book.localState,answer⟩))

@[coder_level 3] def row (pause : Bool) (i : Nat) :=
  let v : BusyGoal.Verb := if pause then .pause else .clear
  let stop := PaintGuard.Event.input (.key (some v))
  let s := if i == 1 || i == 2 then again else Demo.live
  let t := if i == 0 then pay s else if i == 3 then step (pay s) stop else pay (step s stop)
  let book := t.ui.driver.box.writer.book
  let go := step t (.input (.issue true none))
  let next := go.ui.driver.box.writer.book.localState.issued == 2
  -- Rust stops the synthetic run after the reminder check without another
  -- provider request; use the pre-dispatch writer to check the parked slot.
  let idle := run t [.input (.park false),.input .release,.input (.acquire .current)]
  let frame := LeasedMail.frame idle.ui.driver
  let accepted := (ParkedDriver.route frame (.deliver (some v) {})).post.isSome
  let cancel := i == 3 && (pay s).ui.driver.box.busy && RunVeto.signal (pay s).ui stop
  [pause.toNat,i,cancel.toNat,next.toNat,next.toNat,Lifecycle.used book.localState,
    t.ui.driver.box.mail.length,accepted.toNat]

@[coder_level 3] theorem distinct :
    again.ui.painted = Demo.live.ui.painted ∧ RunVeto.key again.ui ≠ RunVeto.key Demo.live.ui ∧
    row true 1 = [1,1,0,1,1,9,1,0] ∧ row true 4 = [1,4,0,0,0,9,1,1] ∧
    row false 3 = [0,3,1,0,0,9,1,1] ∧ row false 0 = [0,0,0,1,1,9,0,0] := by
  exact ⟨rfl,by decide,rfl,rfl,rfl,rfl⟩
end Coder.System.VetoReplay

@[coder_level 4] def Coder.prebusyGoal := [false,true].flatMap fun p =>
  (List.range 6).map (System.VetoReplay.row p)
