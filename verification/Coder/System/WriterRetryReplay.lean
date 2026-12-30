import Coder.System.WriterRetry

/-! Physical POST numbers are global to this trace; attempt keys restart at
one on the second visit. Advice becomes visible in saved timing with the
first posting. The final response line has no turn field. -/
namespace Coder.System.WriterRetryReplay
open PairReplay (profile plan ledger)
open SecondWriter (one two waiting pending)
open ResponsesPort (Key)

@[coder_level 0] inductive Cut where
  | sent | resent | continued | saved

@[coder_level 1] def launches (p : Bridge.Profile) : List Key :=
  [⟨one p,1⟩,⟨one p,2⟩,⟨two p plan,1⟩]

@[coder_level 4] theorem path (graph : Bool) :
    let p := profile graph
    let d := WriterStop.desk p
    let a : WriterPort.Policy := ⟨1,some 0⟩
    let k := Key.mk (one p) 2
    let j := Key.mk (two p plan) 1
    let i := PublishPair.image p plan ledger
    ∃ (xs ys : List ResponsesPort.Event) (s : ResponsesPort.State),
      WriterPort.Trace p plan a (WriterPort.start p plan a d)
        (WriterPort.prefixOf xs k ++ ys.map WriterPort.Event.wire ++ [.reserve j,.settle j]) ⟨d,.done ledger,s⟩ ∧
      xs.filterMap ResponsesPort.delay = [0] ∧ ys.filterMap ResponsesPort.delay = [] ∧
      xs.filterMap ResponsesPort.wire ++ ys.filterMap ResponsesPort.wire = launches p ∧
      s.live.bill.calls = 2 ∧ s.live.goal.used = 38 ∧
      PublishPair.Submit p plan (d,.done ledger) plan.key i true (PublishPair.close d plan.key i) ∧
      s.live.bill = i.saved.state.bill ∧ s.live.goal = i.saved.state.goal := by
  intro p d a k j i
  obtain ⟨xs,ys,s,run,dx,dy,x,y,c,g⟩ := WriterPort.witness graph 0 0 (Nat.le_refl _)
  have live := (WriterPort.paid p plan a ⟨d,((SecondWriter.safe p plan).reachable
    (PairReplay.example_run graph).1).1,rfl⟩ run).2.1
  refine ⟨xs,ys,s,run,dx,dy,by rw [x,y]; rfl,c,g,(PairReplay.example_run graph).2.1,?_,?_⟩
  · rw [live]; rfl
  · rw [live]; rfl

@[coder_level 4] def row (graph : Bool) (cut : Cut) : List Nat :=
  let p := profile graph
  let d := WriterStop.desk p
  let i := PublishPair.image p plan ledger
  let (n,s,done) := match cut with
    | .sent => (1,waiting p plan,false)
    | .resent => (2,waiting p plan,false)
    | .continued => (3,pending p plan ledger,false)
    | .saved => (3,i.saved.state,true)
  let desk := if done then PublishPair.close d plan.key i else d
  let visited := (launches p).take n
  let turn := (visited.getLast?.map fun k => k.visit.serial).getD 0
  let paid := s.bill.calls
  let stamps := (i.journal.take paid).map Lineage.Entry.stamp
  let distinct := stamps.length == 2 && decide stamps.Nodup
  let tools := if done then [plan.turn.receipt.update] else []
  [graph.toNat,done.toNat,visited.length,if done then 0 else turn,
   (desk.lock.core.epoch == d.lock.core.epoch).toNat,desk.lock.core.held.isSome.toNat,
   if done then 0 else 1 + (turn == 1).toNat,if n > 1 then 503 else 0,
   s.tickets.used.length,paid,if paid == 0 then 0 else 1 + paid,paid,distinct.toNat,
   s.goal.used,s.bill.cost / 1000,(s.goal.status == .complete).toNat,turn-1,
   tools.length,done.toNat,(paid > 0 : Bool).toNat]

end Coder.System.WriterRetryReplay

open Coder.System.WriterRetryReplay in
@[coder_level 4] def Coder.writerRetry := [false,true].flatMap fun graph =>
  [Cut.sent,.resent,.continued,.saved].map (row graph)
