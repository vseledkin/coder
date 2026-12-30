import Coder.System.ResumeParts

/-! The concrete history generator uses real one-send segments even at a
capped restart. No assumption of legality for the synthesized main turns. -/
namespace Coder.System.PartReplay
open SummaryIntent EstimateRestart
open SettledTurns (Delivered)

@[coder_level 3] theorem send (d : Disk) (cap : Option Nat) (packet : Exchanges.Packet)
    (last : packet.tools = [] ∨ packet.tools = [.update .complete]) :
    Legal d.read (dispatch d cap packet) := by
  unfold dispatch
  cases h : d.owner.goal with
  | none => exact trivial
  | some g =>
    let b := segment d cap g packet
    let before := AccountedGoal.advance d.read.joint ⟨cap,.dispatch true⟩
    let here := {g with turn := d.owner.issued + 1}
    let u := Posting.beginTurn before here d.seen
    change Legal d.read (if (MultiWindow.admit d.read.joint b.job).isSome then
      [.span [.delivered b]] else [])
    cases hit : MultiWindow.admit d.read.joint b.job with
    | none => exact trivial
    | some current =>
      obtain ⟨sent,_,_,_⟩ := (MultiWindow.admitted ..).mp hit
      obtain ⟨allow,_,active,_⟩ := MultiWindow.dispatch hit
      have pass : AccountedGoal.allowed d.meter cap := allow
      have on : g.status = .active := by simpa [Lifecycle.active,Disk.read,h] using active
      have free : d.owner.pending = false := (Lifecycle.issued_key d.owner
        (true && AccountedGoal.allowed d.meter cap) sent).2.1
      have held : before.localState.goal = some here := by
        simp [before,AccountedGoal.advance,AccountedGoal.authorize,Lifecycle.next,Lifecycle.apply,
          Lifecycle.send,Disk.read,free,h,pass,on,here]
      have ask : Physical.perform cap u (.ask true) = (.send (Physical.stamp u),{u with phase := .owed}) := by
        have paid : AccountedGoal.allowed before.meter cap := pass
        simp [Physical.perform,Physical.admit,u,Posting.beginTurn,paid,here,on]
      have delivery : Delivered d.read.joint b here := by
        refine ⟨sent,held,⟨d.seen,.cons (e := (Physical.Event.ask true,
          Physical.Effect.send (Physical.stamp u))) ask .nil⟩,rfl,?_⟩
        rcases last with empty | done
        · simp [Physical.record,show b.last.tools = [] from empty]
        · have closed : (Exchanges.pay b.waiting.data b.last).goal.status ≠ .active := by
            change (Exchanges.finish here packet).status ≠ .active
            unfold Exchanges.finish Exchanges.update Exchanges.batch
            rw [done]
            exact (GoalBatch.stop_closes here packet.receipt.amount false {} .complete rfl rfl).2
          simp [Physical.record,closed]
      exact ⟨fun _ => ⟨⟨_,delivery⟩,trivial⟩,trivial⟩

@[coder_level 3] theorem begun (mode : Nat) : Legal seed.read (begin mode) := by
  apply (SummaryIntent.split ..).mpr
  exact ⟨(SummaryIntent.split ..).mpr ⟨⟨fun _ => ⟨trivial,trivial⟩,trivial⟩,
    send (applyInputs seed (launch mode)) none _ (.inl rfl)⟩,⟨fun _ => ⟨trivial,trivial⟩,trivial⟩⟩

@[coder_level 3] theorem returned (d : Disk) (model : Basis.Tariff) (cap : Option Nat) :
    Legal d.read (complete (restore d model) cap true).inputs := by
  apply (SummaryIntent.split ..).mpr
  exact ⟨⟨trivial,⟨fun _ => ⟨trivial,trivial⟩,trivial⟩⟩,
    send (applyInputs (restore d model).image [wakeAt cap]) cap _ (.inr rfl)⟩

@[coder_level 3] def history (mode : Nat) := (stages mode).flatMap Stage.inputs

@[coder_level 3] theorem schedule (mode : Nat) : Legal seed.read (history mode) := by
  let a := begin mode
  let d := applyInputs seed a
  let b := restore d temporary
  let first := [Input.recover,wakeAt none] ++ part b.current 2 mode
  let e := applyInputs d first
  let second := part b.current 3 mode
  let f := applyInputs e second
  have initial : Legal seed.read (a ++ first) := (SummaryIntent.split ..).mpr
    ⟨begun mode,trivial,⟨fun _ => ⟨trivial,trivial⟩,trivial,trivial,trivial⟩⟩
  have eq : execute seed.read (a ++ first) = e.read := read_save seed.read false a first
  have endLegal (s : State) : Legal s [Input.recover,wakeAt none] :=
    ⟨trivial,⟨fun _ => ⟨trivial,trivial⟩,trivial⟩⟩
  unfold history stages
  dsimp only
  split
  · simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    refine (SummaryIntent.split ..).mpr ⟨initial,?_⟩
    rw [eq]
    refine (SummaryIntent.split ..).mpr ⟨⟨trivial,trivial,trivial⟩,?_⟩
    exact (SummaryIntent.split ..).mpr ⟨send f none _ (.inr rfl),endLegal _⟩
  · let low := some (if mode == 2 then 28000000 else 40000000)
    let attempt := complete (restore f saved) low true
    let next := applyInputs f attempt.inputs
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    refine (SummaryIntent.split ..).mpr ⟨initial,?_⟩
    rw [eq]
    rw [List.append_assoc second]
    refine (SummaryIntent.split ..).mpr ⟨⟨trivial,trivial,trivial⟩,?_⟩
    exact (SummaryIntent.split ..).mpr ⟨returned f saved low,(SummaryIntent.split ..).mpr
      ⟨returned next saved _,endLegal _⟩⟩

end Coder.System.PartReplay
