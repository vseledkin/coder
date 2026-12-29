import Coder.System.Lineage

namespace Coder.System.Mixed
open Session Recovery
open Reservation (Phase)
open Lineage (Node Entry)

@[coder_level 1] def origin : Lineage.Origin := ⟨9,Selective.Demo.supply.stamp,Selective.Demo.supply.unique⟩
@[coder_level 0] def cfg := {Session.fixture 100 with limit := 3}
@[coder_level 1] def seed := initial cfg
@[coder_level 0] def first := fresh cfg seed
@[coder_level 1] def waiting := dispatched seed ⟨2,[first]⟩
@[coder_level 0] def text := measured .progress
@[coder_level 1] def progress := posted cfg waiting text
@[coder_level 0] def second := fresh cfg progress
@[coder_level 1] def source := dispatched progress ⟨1,[second,first]⟩
@[coder_level 0] def finalReply := {measured .complete with output := some 8}
@[coder_level 1] def binding := Selective.bind origin.supply source second finalReply
@[coder_level 1] def reserved := binding.job cfg source
@[coder_level 0] def pending := Image.capture reserved
@[coder_level 1] def prior : Entry := ⟨origin.stamp 0,text.call⟩
@[coder_level 1] def start : Node := (.live seed,[])
@[coder_level 1] def ready : Node := (.held source binding pending,[prior])
@[coder_level 2] def down (k : Cut) : Node := (.down reserved k (interrupt reserved k) pending,[prior])
@[coder_level 2] def finish (k : Cut) : Node :=
  (.stopped reserved k (settled reserved k) pending,[prior,Lineage.debit reserved])

@[coder_level 4] theorem reach : Reachable (Lineage.system cfg origin) ready := by
  have initial : Reachable (Lineage.system cfg origin) start :=
    .start ⟨⟨seed,⟨rfl,by simp [Admissible,cfg,Session.fixture,Option.mem_def]⟩,rfl⟩,rfl⟩
  have a : Selective.Step cfg origin.supply (.live seed) (.accept (.send first)) (.live waiting) :=
    .accept trivial rfl
  have b : Selective.Step cfg origin.supply (.live waiting) (.direct .text first text) (.live progress) :=
    .direct ⟨rfl,rfl⟩ rfl
  have paid : Reachable (Lineage.system cfg origin) (.live progress,[prior]) :=
    .next (.next initial (Lineage.Step.run a)) (Lineage.Step.run b)
  have host := Turns.enabled cfg progress 17 finalReply rfl
  obtain ⟨_,_,l,grant,_,send,_⟩ := Lineage.continuation cfg origin paid rfl (Nat.succ_pos _) host
  have expected : ticket cfg progress = some ⟨1,[second,first]⟩ := rfl
  rw [expected] at grant
  cases grant
  have d : Selective.Step cfg origin.supply (.live source) (.reserve Selective.singleton binding) ready.1 :=
    .reserve ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩
  exact .next (.next paid send) (Lineage.Step.run d)

@[coder_level 3] theorem reopenTwice (k : Cut) :
    Lineage.Trace cfg origin (down k) [.run .recover,.run .recover] (finish k) := by
  have first : Selective.Step cfg origin.supply (down k).1 .recover (finish k).1 := by
    have h : Selective.Step cfg origin.supply (down k).1 .recover
        (.stopped reserved k (Image.load cfg (interrupt reserved k) pending) pending) := .recover
    have eq : Image.load cfg (interrupt reserved k) pending = settled reserved k :=
      Image.sufficient reserved k
    rwa [eq] at h
  have again : Selective.Step cfg origin.supply (finish k).1 .recover (finish k).1 := by
    have h : Selective.Step cfg origin.supply (finish k).1 .recover
        (.stopped reserved k (Image.load cfg (settled reserved k) pending) pending) := .again
    have eq : Image.load cfg (settled reserved k) pending = settled reserved k :=
      Image.closed reserved k pending
    rwa [eq] at h
  exact .cons (Lineage.Step.run first) (.cons (Lineage.Step.run again) .nil)

@[coder_level 4] theorem witness :
    Lineage.Trace cfg origin ready [.run (.crash binding .debited),.repairLoss,
      .run .recover,.run .recover] (finish .cleared) ∧
    Reachable (Lineage.system cfg origin) (finish .cleared) ∧
    let d := settled reserved .cleared
    d.session.bill.calls = 2 ∧ d.session.goal.used = 55 ∧ d.session.goal.status = .complete ∧
    d.transcript.replies = 2 ∧ d.transcript.generation = 12 ∧
    (finish .cleared).2.map Entry.stamp = [70,71] ∧ ticket cfg d.session = none := by
  have hit : Selective.Step cfg origin.supply ready.1 (.crash binding .debited) (down .debited).1 := .crash
  have run : Lineage.Trace cfg origin ready [.run (.crash binding .debited),.repairLoss,
      .run .recover,.run .recover] (finish .cleared) :=
    .cons (Lineage.Step.run hit) (.cons Lineage.Step.repairLoss (reopenTwice .cleared))
  exact ⟨run,run.reachable reach,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Wire held before either reply. The durable prefix includes a saved
reminder on the second request. Billing identities use first-seen ordinals. -/
@[coder_level 0] def counters (s : State) :=
  [s.bill.calls,s.bill.output,s.goal.used,match s.goal.status with
    | .active => 0 | .paused => 1 | .complete => 2 | _ => 3]

@[coder_level 1] def asking (s : State) : List Nat :=
  let requests := s.tickets.used.length
  let size := 1 + 2 * s.bill.calls
  [requests,size,size,0,0] ++ counters s ++
    [s.bill.calls,0,0,0,0,requests,s.bill.calls,s.bill.calls,0,0,0,1]

/-- Only the second reply has a tool slot. The result checkpoint precedes
`tool_end`, which in turn precedes the metadata debit. A receipt can still
be outstanding while metadata already names the second billing ID. -/
@[coder_level 2] def sample (cut : Cut) (opens : Nat) (d : Disk) : List Nat :=
  let latest := if d.billing.last == some reserved.stamp then 2 else 1
  let same := d.transcript.generation == pending.generation
  let merged := d.transcript.replies - reserved.base.replies
  let usage := if d.billing.entries == 0 then 1 else 12
  let tools := if d.billing.last.isSome && d.saved then 1 else 0
  [source.tickets.used.length,3 + 2 * merged,3,1 + d.saved.toNat,tools] ++ counters d.session ++
    [latest,if d.billing.receipt then latest else 0,(pending.stamp != prior.stamp).toNat,
     same.toNat,d.pending.toNat,source.tickets.used.length,reserved.base.replies,usage,
     (cut != .reserved).toNat,(committed cut).toNat,d.repairs,1 + opens]

@[coder_level 4] def history (graph : Bool) (code : Nat) (cut : Cut) : List (List Nat) :=
  let loss := interrupt reserved cut
  let retry := cut == .debited
  let state := if retry then repair loss else loss
  let d := Image.load cfg state pending
  let row := fun stage data => graph.toNat :: code :: stage :: data
  [row 0 (asking waiting),row 1 (asking source),row 2 (sample cut 0 loss)] ++
    (if retry then [row 3 (sample cut 1 state)] else []) ++
    [row 4 (sample cut (retry.toNat + 1) d),
     row 5 (sample cut (retry.toNat + 2) (Image.load cfg d pending))]

end Coder.System.Mixed

open Coder.System.Mixed in
@[coder_level 4] def Coder.mixedRecovery : List (List Nat) :=
  [false,true].flatMap fun graph =>
    history graph 1 .reserved ++ history graph 4 .recorded ++ history graph 8 .debited
