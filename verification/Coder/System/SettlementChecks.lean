import Coder.System.Settlement

/-! A single selected owner. The start command is a local accounted-goal
step only. All subsequent states are related by the actual issue, launch,
observe, change and post operations, not a separate command machine. -/
namespace Coder.System.SettlementChecks
open Ownership

@[coder_level 0] def binding : Binding :=
  ⟨⟨1,2,⟨3,4⟩⟩,⟨5,17,⟨3,6⟩⟩,⟨8,2⟩,⟨3,7⟩,10,12⟩

@[coder_level 0] def selection : Selection := ⟨binding,9,4,some (31,false)⟩

@[coder_level 0] def command : AccountedGoal.Proposal :=
  ⟨none,.command (.replace ⟨23,7⟩ (some 81) .plain) {}⟩

@[coder_level 3] def ready : State :=
  let s := initial selection
  {s with goal := AccountedGoal.advance s.goal command}

-- These optional visit fields witness the required session and invocation
-- coordinates, not VM production or a new graph authorization theorem.
@[coder_level 0] def question : Question :=
  ⟨⟨binding,4,31,false⟩,⟨17,1,1,1⟩,41,some ⟨⟨17,41⟩,"root","ask",7,2⟩,0⟩

@[coder_level 0] def first : Exchange := ⟨question,0,50⟩
@[coder_level 0] def retry : Exchange := ⟨question,1,51⟩

-- A normalized supplied charge, not a token-to-price conversion.
@[coder_level 0] def answer : Answer := ⟨retry,63,71,90,GoalResume.billed .progress 1,[]⟩

@[coder_level 2] def active (refused : List Exchange) (channel : Channel) : State :=
  {ready with
    goal := AccountedGoal.advance ready.goal (propose none)
    outstanding := some ⟨question,refused,channel⟩}

@[coder_level 1] def opened := active [] .ready
@[coder_level 1] def flight := active [] (.waiting first)
@[coder_level 1] def declined := active [first] .ready
@[coder_level 1] def second := active [first] (.waiting retry)

@[coder_level 3] theorem started :
    AccountedGoal.result (initial selection).goal command = .started ∧ Coherent ready ∧
    ready.goal.localState.pending = false ∧ ready.goal.localState.issued = 0 ∧
    ready.journal = [] ∧ authority ready.selection = some question.grant := by
  have ok := AccountedGoal.preserve (start selection).1 command
  exact ⟨rfl,⟨ok,rfl,.nil,rfl⟩,rfl,rfl,rfl,rfl⟩

@[coder_level 4] theorem dispatch :
    issue ready none question = some opened ∧ Coherent opened ∧
    launch opened first = some flight ∧ Coherent flight ∧
    flight.goal.localState.pending = true ∧ flight.goal.localState.issued = 1 ∧
    flight.journal = [] ∧ flight.goal.meter.bill.calls = 0 := by
  have hit : issue ready none question = some opened := rfl
  have ok := (issued started.2.1 hit).1
  have send : launch opened first = some flight := rfl
  exact ⟨hit,ok,send,(waiting ok send).1,rfl,rfl,rfl,rfl⟩

@[coder_level 4] theorem retried :
    observe flight first .declined = some declined ∧ Coherent declined ∧
    declined.outstanding = some ⟨question,[first],.ready⟩ ∧
    launch declined retry = some second ∧ Coherent second ∧
    second.goal = flight.goal ∧ second.journal = flight.journal ∧
    (∀ x t, launch declined x = some t → x.request = question ∧ x.ordinal = 1) := by
  have observedFirst : observe flight first .declined = some declined := rfl
  obtain ⟨ok,_,_,only⟩ := recorded dispatch.2.2.2.1 observedFirst
  have next : launch declined retry = some second := rfl
  exact ⟨observedFirst,ok,rfl,next,(waiting ok next).1,rfl,rfl,fun x t go => (only x t go).2⟩

-- Uncertainty is not retirement. These are all the modeled settlement
-- operations, not a claim about future manual reconciliation.
@[coder_level 2] theorem stranded {s : State} {p : Open} {x : Exchange}
    (slot : s.outstanding = some p) (lost : p.channel = .uncertain x) :
    (∀ y, launch s y = none) ∧ (∀ cap q, issue s cap q = none) ∧
    (∀ y a, observe s y a = none) ∧ post s = none := by
  refine ⟨fun y => ?_,fun cap q => ?_,fun y a => ?_,?_⟩ <;>
    simp [launch,issue,observe,post,slot,lost]

@[coder_level 1] def unknown := active [] (.uncertain first)

@[coder_level 4] theorem unresolved :
    observe flight first .unknown = some unknown ∧ Coherent unknown ∧
    unknown.goal = declined.goal ∧ unknown.journal = declined.journal ∧
    authority unknown.selection = some question.grant ∧
    unknown.outstanding = some ⟨question,[],.uncertain first⟩ ∧
    launch declined retry = some second ∧
    (∀ y, launch unknown y = none) ∧ (∀ cap q, issue unknown cap q = none) ∧
    (∀ y a, observe unknown y a = none) ∧ post unknown = none ∧
    ∀ policy, let s := change unknown policy
              Coherent s ∧ (∀ y, launch s y = none) ∧ (∀ cap q, issue s cap q = none) ∧
              (∀ y a, observe s y a = none) ∧ post s = none := by
  have hit : observe flight first .unknown = some unknown := rfl
  have ok := (recorded dispatch.2.2.2.1 hit).1
  have slot : unknown.outstanding = some ⟨question,[],.uncertain first⟩ := rfl
  obtain ⟨no,blocked,closed,unpaid⟩ := stranded slot rfl
  refine ⟨hit,ok,rfl,rfl,rfl,slot,retried.2.2.2.1,no,blocked,closed,unpaid,?_⟩
  intro policy s
  obtain ⟨good,same,_⟩ := renew ok policy
  exact ⟨good,stranded (same.trans slot) rfl⟩

-- Match the entire exchange, not just the ordinal. A different channel
-- is a possible launch from ready, not the one the waiting state owns.
@[coder_level 4] theorem substitution :
    let other := {retry with channel := 52}
    let old := {retry with ordinal := 0}
    launch declined old = none ∧ launch declined retry = some second ∧
    (launch declined other).isSome = true ∧
    (∀ a, observe second other a = none) ∧
    (∀ a, observe second first a = none) ∧
    observe second retry (.paid {answer with source := other}) = none ∧
    observe second retry (.paid {answer with source := old}) = none ∧
    (observe second retry (.paid answer)).isSome = true := by
  exact ⟨rfl,rfl,rfl,fun _ => rfl,fun _ => rfl,rfl,rfl,rfl⟩

-- Identical grant flags, different effect epoch. This comparison is
-- made in the ready-to-retry state, not after a pending launch.
@[coder_level 4] theorem regrant :
    let t := change declined declined.selection.policy
    Coherent t ∧ t.selection.policy = declined.selection.policy ∧
    t.selection.binding = declined.selection.binding ∧ t.selection.checkpoint = declined.selection.checkpoint ∧
    t.selection.epoch = declined.selection.epoch + 1 ∧
    authority t.selection = some {question.grant with epoch := 5} ∧
    authority t.selection ≠ some question.grant ∧ t.outstanding = declined.outstanding ∧
    launch declined retry = some second ∧ (∀ x, launch t x = none) ∧
    (∀ cap q, issue t cap q = none) := by
  intro t
  have ok := retried.2.1
  obtain ⟨good,eq,_,off⟩ := renew ok declined.selection.policy
  have slot : declined.outstanding = some ⟨question,[first],.ready⟩ := rfl
  refine ⟨good,rfl,rfl,rfl,rfl,rfl,off _ slot,eq,retried.2.2.2.1,revoked ok _,?_⟩
  intro cap q
  simp [issue,show t.outstanding = _ from eq.trans slot]

@[coder_level 1] def held := active [first] (.due answer)

@[coder_level 3] def booked : State :=
  {held with
    goal := AccountedGoal.advance held.goal (entry answer)
    journal := [answer]
    outstanding := none}

-- A rotation between launch and return has exactly the same settlement
-- as a rotation between return and post. No sampled flags authorize a retry.
@[coder_level 4] theorem rotation (policy : Option (Nat × Bool)) :
    let t := change second policy
    let h := change held policy
    let u := change booked policy
    Coherent t ∧ authority t.selection ≠ some question.grant ∧
    observe second retry (.paid answer) = some held ∧
    observe t retry (.paid answer) = some h ∧ Coherent h ∧
    h.goal = flight.goal ∧ h.journal = [] ∧ h.outstanding = some ⟨question,[first],.due answer⟩ ∧
    post h = some u ∧ Coherent u ∧ u.outstanding = none ∧ post u = none := by
  intro t h u
  have slot : second.outstanding = some ⟨question,[first],.waiting retry⟩ := rfl
  obtain ⟨valid,_,_,off⟩ := renew retried.2.2.2.2.1 policy
  have paid : observe t retry (.paid answer) = some h := rfl
  have ok := (recorded valid paid).1
  have hit : post h = some u := rfl
  obtain ⟨done,empty,no,_⟩ := posted ok hit
  exact ⟨valid,off _ slot,rfl,paid,ok,rfl,rfl,rfl,hit,done,empty,no⟩

-- The whole path shares its concrete intermediate states. No authority
-- remains at either the paid return or its unique consumption.
@[coder_level 4] theorem revokedPayment :
    let t := change second none
    let h := change held none
    let u := change booked none
    issue ready none question = some opened ∧ launch opened first = some flight ∧
    observe flight first .declined = some declined ∧ launch declined retry = some second ∧
    authority t.selection = none ∧ observe t retry (.paid answer) = some h ∧
    h.outstanding = some ⟨question,[first],.due answer⟩ ∧ h.goal.meter.bill.calls = 0 ∧
    post h = some u ∧ Coherent u ∧ u.journal = [answer] ∧
    u.goal.meter.bill = Accounting.record ready.goal.meter.bill answer.payload.call ∧
    u.goal.meter.bill.calls = 1 ∧ u.goal.meter.bill.cost = 10000000 ∧
    Lifecycle.used u.goal.localState = 27 ∧ u.goal.localState.issued = 1 ∧
    u.goal.localState.pending = false ∧ u.outstanding = none ∧ post u = none ∧
    (∀ x a, observe u x a = none) ∧ (∀ x, launch u x = none) ∧
    (∀ cap q, issue u cap q = none) := by
  intro t h u
  obtain ⟨_,_,_,paid,ok,_,_,slot,hit,done,empty,no⟩ := rotation none
  obtain ⟨_,_,_,p,r,eq,due,_,_,log,bill,units⟩ := posted ok hit
  have same := Option.some.inj (eq.symm.trans slot)
  subst p
  cases due
  refine ⟨dispatch.1,dispatch.2.2.1,retried.1,retried.2.2.2.1,rfl,paid,slot,rfl,hit,done,
    log,bill,rfl,?_,units,rfl,rfl,empty,no,fun _ _ => rfl,fun _ => rfl,?_⟩
  · rw [show u.goal.meter.bill = _ from bill]
    change (Accounting.record {} answer.payload.call).cost = 10000000
    simp [Accounting.record,answer,GoalResume.billed,Session.Receipt.call,Accounting.rounded]
  · intro cap q
    have off : authority u.selection = none := rfl
    simp [issue,off]

-- Fresh display of the same policy does not rehabilitate a previously
-- issued question. For the next positive control, issue a new one instead.
@[coder_level 2] def restored := change (change booked none) selection.policy

@[coder_level 0] def newer : Question :=
  ⟨⟨binding,6,31,false⟩,⟨17,1,1,2⟩,42,some ⟨⟨17,42⟩,"root","ask",8,2⟩,1⟩

-- Reuse the channel number and reset the physical ordinal for a genuinely
-- new turn. Neither coordinate suffices by itself to identify an answer.
@[coder_level 0] def third : Exchange := ⟨newer,0,50⟩

@[coder_level 2] def nextTurn (channel : Channel) : State :=
  {restored with
    goal := AccountedGoal.advance restored.goal (propose none)
    outstanding := some ⟨newer,[],channel⟩}

@[coder_level 2] theorem duplicate {s : State} {r : Answer}
    (old : r.stamp ∈ s.journal.map Answer.stamp) (x : Exchange) :
    observe s x (.paid r) = none := by
  cases eq : observe s x (.paid r) with
  | none => rfl
  | some t =>
    obtain ⟨_,_,_,_,hit,_⟩ := observed eq
    simp [update,old] at hit

@[coder_level 4] theorem stampControl :
    let s := nextTurn .ready
    let t := nextTurn (.waiting third)
    let old := {answer with source := third}
    let fresh := {old with stamp := 72}
    Coherent restored ∧ authority restored.selection = some newer.grant ∧
    issue restored none {newer with grant := question.grant} = none ∧
    issue restored none newer = some s ∧ launch s third = some t ∧ Coherent t ∧
    t.journal = [answer] ∧ t.goal.meter.bill.calls = 1 ∧
    third.channel = first.channel ∧ third.ordinal = first.ordinal ∧
    observe t first .declined = none ∧
    observe t third (.paid old) = none ∧
    observe t third (.paid fresh) = some (nextTurn (.due fresh)) ∧
    Coherent (nextTurn (.due fresh)) := by
  intro s t old fresh
  obtain ⟨_,_,_,_,_,_,_,_,_,ok,_⟩ := rotation none
  have valid : Coherent restored := (renew ok selection.policy).1
  have hit : issue restored none newer = some s := rfl
  have send : launch s third = some t := rfl
  have good := (waiting (issued valid hit).1 send).1
  have oldStamp : old.stamp ∈ t.journal.map Answer.stamp := List.mem_cons_self
  have paid : observe t third (.paid fresh) = some (nextTurn (.due fresh)) := rfl
  exact ⟨valid,rfl,rfl,hit,send,good,rfl,rfl,rfl,rfl,rfl,duplicate oldStamp third,
    paid,(recorded good paid).1⟩

end Coder.System.SettlementChecks
