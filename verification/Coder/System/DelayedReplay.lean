import Coder.System.GuardedBusy

/-! The displayed sample predates payment. Both variants reuse the same paid
state and intervening edit. Only the first delivery decision differs. The
lock probes, journal boundaries, frame publication and successful joins are
schedule expectations, not consequences of the command model. -/
namespace Coder.System.DelayedReplay
open BusyGoal

@[coder_level 1] def code (s : Frame) : Nat :=
  match s.book.localState.goal with
  | none => 0
  | some g => if g.status == Goal.Status.active then 1 else
    (if g.objective == 9 then 2 else 4) + (g.status == Goal.Status.usageLimited).toNat

@[coder_level 1] def receipt (pause : Bool) : Session.Receipt :=
  {counts := some ⟨100,80,5,0⟩,output := if pause then none else some 7,
   charge := none,update := .progress}

@[coder_level 2] def launchReply (pause : Bool) : List Action :=
  [.locked true (.replace ⟨9,13⟩ (some 100) .plain) {} none,.publish,.issue true none,
   .reply ⟨⟨7,1,1,1⟩,receipt pause⟩]

@[coder_level 3] def row (guarded : Bool) (i : Nat) : List Nat :=
  let pause := decide (i ≥ 2)
  let peer := i % 2 == 1
  let v : Verb := if pause then .pause else .clear
  let n := 1 + pause.toNat
  let paid := GuardedBusy.run (BusyGoal.start 7) (launchReply pause)
  let q := GuardedBusy.step paid (.input (.interrupt v))
  let parked := GuardedBusy.step q (.stop false)
  let edit := Action.peerEdit true ⟨10,11⟩ {}
  let gap := if peer then GuardedBusy.step parked edit else parked
  let changed := gap.book.localState.revision != parked.book.localState.revision
  let deliver := Action.deliver true {}
  let delayed := if guarded then GuardedBusy.step gap deliver else BusyGoal.step gap deliver
  let first := if guarded then GuardedBusy.route gap deliver else BusyGoal.route gap deliver
  let wrote := first.notice == .owner .saved
  let fresh := peer && !wrote && code delayed == code gap
  let submit := Action.locked true v.cmd {} none
  let last := if fresh then GuardedBusy.step delayed submit else delayed
  let wroteAgain := fresh && (GuardedBusy.route delayed submit).notice == .owner .saved
  let b := paid.book.meter.bill
  let calls := last.book.meter.bill.calls
  [i,n,peer.toNat,(paid.ui.busy && paid.ui.sample.goal.any (·.status == Goal.Status.active)).toNat,
   code paid,Lifecycle.used paid.book.localState,b.complete.toNat,q.ui.cancel.toNat,1,
   if q.ui.delayed.isSome then n else 0,code parked,code gap,changed.toNat,1,
   1+changed.toNat,code gap,21121,code delayed,code delayed,wrote.toNat,(!wrote).toNat,
   code delayed,if wrote then n else if first.notice == .rejected then 3 else 4,
   fresh.toNat,code last,wroteAgain.toNat,if wroteAgain then n else 0,
   calls,b.calls,1+peer.toNat,(calls == b.calls && last.book.meter.bill.input == b.input).toNat,
   1+peer.toNat]

@[coder_level 3] theorem same_final :
    ∀ i ∈ [1,3], (row false i).drop 27 = (row true i).drop 27 ∧
      (row false i)[24]? = (row true i)[24]? ∧
      (row false i)[18]? ≠ (row true i)[18]? ∧ (row true i)[22]? = some 3 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl|rfl) <;> decide

end Coder.System.DelayedReplay

@[coder_level 3] def Coder.delayedGoal := (List.range 4).map (System.DelayedReplay.row true)
