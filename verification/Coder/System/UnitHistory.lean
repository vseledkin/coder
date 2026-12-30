import Coder.System.SummaryIntent
import Coder.System.PartBill
import Coder.System.IntentReplay

/-! Unit accounting, not provider pricing. Follow the exact intent decisions
and the original ordered receipts. Missing amounts contribute no increment,
not a measured zero. Retire only on a committed lifetime boundary. -/
namespace Coder.System.UnitHistory
open AccountedGoal (Joint)
open Lifetime (Change Meter)
open Session (Receipt)
open MultiWindow (Action Control Job Ready)
open SummarySequence (Block)
open SummaryIntent (State Input Decision)
open PartFuel (units)

@[coder_level 1] def pair (s : Joint) := (s.meter,Lifecycle.used s.localState)
@[coder_level 1] def total (s : Joint) :=
  Lifecycle.used s.localState + s.meter.retired + s.meter.ordinary

-- Unlike Lifetime.observation this keeps the original receipt, including
-- whether the amount exists, rather than just its ledger call.
@[coder_level 1] def receipt : Change → Option Receipt
  | .keep | .retire => none
  | .goal r | .other r => some r

@[coder_invariant, coder_level 3] def Link (s t : Joint) (cs : List Change) (rs : List Receipt) : Prop :=
  pair t = cs.foldl Lifetime.advance (pair s) ∧ cs.filterMap receipt = rs

variable {s t u : Joint} {i : Nat} {cs ds : List Change} {rs rt : List Receipt}

@[coder_level 2] theorem join (a : Link s t cs rs) (b : Link t u ds rt) :
    Link s u (cs ++ ds) (rs ++ rt) := by
  simp only [Link,List.foldl_append,List.filterMap_append,← a.1,b.1,a.2,b.2,and_self]

-- Replay of an arbitrary goal-only subword; no validity or completeness
-- premise. The harder connection to actual admitted packets is below.
@[coder_level 2] theorem goals (m : Meter) (n : Nat) (rs : List Receipt) :
    (rs.map Change.goal).foldl Lifetime.advance (m,n) =
      ({m with bill := (rs.map Receipt.call).foldl Accounting.record m.bill},n + units rs) := by
  induction rs generalizing m n with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons,List.foldl_cons]
    change (rs.map Change.goal).foldl Lifetime.advance
      (Lifetime.step m n (.goal r),n + r.amount.getD 0) = _
    rw [ih]; simp [units,Lifetime.step,Nat.add_assoc]

@[coder_level 1] theorem receipts (rs : List Receipt) :
    (rs.map Change.goal).filterMap receipt = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [List.map_cons,List.filterMap_cons,ih]; rfl

-- In particular .resume and .edit are not resets, even if the command
-- starts a run. Use impact after authorization, never a syntactic reset.
@[coder_level 3] def command (s : Joint) (c : Control) (cap : Option Nat) : Change :=
  AccountedGoal.impact s.localState (AccountedGoal.authorize s.meter ⟨cap,MultiWindow.localEvent c⟩)

@[coder_level 3] def action (s : Joint) : Action → List Change
  | .boundary c cap => [command s c cap]
  | .turn j => (MultiWindow.receipts s (.turn j)).map Change.goal
  | .ordinary cap r => (MultiWindow.receipts s (.ordinary cap r)).map Change.other

@[coder_level 3] def committed (s : Joint) (c : Control) (cap : Option Nat) :=
  let verdict := AccountedGoal.result s ⟨cap,MultiWindow.localEvent c⟩
  match c with
  | .command .clear _ => verdict == Lifecycle.Verdict.saved
  | .command (.replace ..) _ => verdict == Lifecycle.Verdict.started
  | _ => false

@[coder_level 3] theorem retirement (s : Joint) (c : Control) (cap : Option Nat) :
    command s c cap = if committed s c cap then .retire else .keep := by
  cases c with
  | command cmd checks => cases cmd <;>
      simp [command,committed,MultiWindow.localEvent,AccountedGoal.authorize,AccountedGoal.result,
        AccountedGoal.impact] <;> split <;> simp_all
  | _ => rfl

@[coder_level 3] theorem boundary (ok : Ready i s) (c : Control) (cap : Option Nat) :
    Link s (MultiWindow.step s (.boundary c cap)) [command s c cap] [] := by
  let a : AccountedGoal.Proposal := ⟨cap,MultiWindow.localEvent c⟩
  refine ⟨(AccountedGoal.project ok.1 [a]).2,?_⟩
  rw [retirement]; cases committed s c cap <;> rfl

@[coder_level 3] theorem window (ok : Ready i s) {j : Job} {g : Goal.State}
    (hit : MultiWindow.admit s j = some g) :
    Link s (MultiWindow.step s (.turn j)) (action s (.turn j)) (MultiWindow.receipts s (.turn j)) := by
  let h := MultiWindow.hold s j
  let t := MultiWindow.step s (.turn j)
  let w := j.packets.foldl Exchanges.pay ⟨g,h.meter⟩
  obtain ⟨_,_,goal,legal⟩ := (MultiWindow.admitted s j g).mp hit
  have held : AccountedGoal.Valid i h := AccountedGoal.preserve ok.1 j.ask
  have bal : Lifetime.Balanced h.meter g.used := by simpa [Lifecycle.used,goal,h] using held.2
  have same : g.used = Lifecycle.used s.localState := by
    have eq := AccountedGoal.local_use i s.localState (AccountedGoal.authorize s.meter j.ask) ok.1.1
    change Lifecycle.used (MultiWindow.hold s j).localState = Lifecycle.used s.localState at eq
    simpa [Lifecycle.used,goal] using eq
  obtain ⟨_,_,_,_,num,_,_⟩ := Exchanges.history j.cap ⟨g,h.meter⟩ j.packets bal legal
  obtain ⟨_,_,_,last,_,book,ret,ord⟩ := MultiWindow.paid ok hit
  have used : Lifecycle.used t.localState = Lifecycle.used s.localState +
      units (j.packets.map Exchanges.Packet.receipt) := by
    change t.localState.goal = some w.goal at last
    change w.goal.used = g.used + _ at num
    rw [Lifecycle.used,last,Option.map_some,Option.getD_some,num,same]
    unfold units; rw [List.map_map]; rfl
  have meter : t.meter = {s.meter with
      bill := ((j.packets.map Exchanges.Packet.receipt).map Receipt.call).foldl Accounting.record s.meter.bill} := by
    rw [List.map_map]
    change t.meter = Lifetime.Meter.mk s.meter.retired s.meter.ordinary
      ((j.packets.map Exchanges.charge).foldl Accounting.record s.meter.bill)
    rw [← ret,← ord,← book]
  refine ⟨?_,receipts _⟩
  change (t.meter,Lifecycle.used t.localState) = _
  rw [used,meter]; simp only [action,MultiWindow.receipts,hit,Option.isSome_some,ite_true,pair,goals]

@[coder_level 3] theorem single (ok : Ready i s) (a : Action) :
    Link s (MultiWindow.step s a) (action s a) (MultiWindow.receipts s a) := by
  cases a with
  | boundary c cap => exact boundary ok c cap
  | turn j =>
    cases hit : MultiWindow.admit s j with
    | none =>
      obtain ⟨keep,no,_⟩ := MultiWindow.ignored hit
      rw [keep,action,no]; exact ⟨rfl,rfl⟩
    | some g => exact window ok hit
  | ordinary cap r =>
    cases h : MultiWindow.outside s cap <;>
      simp only [action,MultiWindow.step,MultiWindow.receipts,h,Bool.false_eq_true,↓reduceIte] <;>
      exact ⟨rfl,rfl⟩

@[coder_level 3] theorem windows (ok : Ready i s) (xs : List Action) :
    Link s (MultiWindow.execute s xs) (MultiWindow.project action s xs)
      (MultiWindow.project MultiWindow.receipts s xs) := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih => exact join (single ok a) (ih (MultiWindow.single ok a).1)

-- Reach a summary only on the active side of SummaryCut.post. No
-- fabricated goal update; unusable text is independent of billing.
@[coder_level 3] theorem post (on : Lifecycle.active s.localState) (r : Receipt) :
    Link s (SummaryCut.post s r) [.goal r] [r] := by
  obtain ⟨g,goal,live⟩ : ∃ g, s.localState.goal = some g ∧ g.status = .active := by
    cases h : s.localState.goal <;> simp [Lifecycle.active,h] at on ⊢; exact on
  obtain ⟨eq,_,_,_,num,_⟩ := SummaryCut.live_goal goal live r
  have meter : (SummaryCut.post s r).meter = Lifetime.step s.meter (Lifecycle.used s.localState)
      (.goal r) := by simp [SummaryCut.post,on]
  refine ⟨?_,rfl⟩
  simp only [pair,List.foldl_cons,List.foldl_nil,Lifetime.advance,meter,Lifecycle.used,eq,goal,
    Option.map_some,Option.getD_some,num,Lifetime.current]

@[coder_level 3] def block (s : Joint) : Block → List Change
  | .span xs => MultiWindow.project action s (xs.flatMap SettledTurns.Cut.actions)
  | .part _ a => (SummaryCut.debit a).toList.map Change.goal
  | .refused _ => []

@[coder_level 3] theorem linked (ok : Ready i s) {b : Block} (allowed : b.allowed s) :
    Link s (SummarySequence.next s b) (block s b) b.billed := by
  cases b with
  | span xs =>
    have replay := windows ok (xs.flatMap SettledTurns.Cut.actions)
    rw [(SettledTurns.project_all ok (xs := xs) allowed).1] at replay
    exact replay
  | part q a =>
    have live := (SummarySequence.authorized allowed).2.1
    simp only [SummarySequence.next,block,Block.billed,SummaryCut.settle]
    cases SummaryCut.debit a with
    | none => exact ⟨rfl,rfl⟩
    | some r => exact post live r
  | refused _ => exact ⟨rfl,rfl⟩

@[coder_level 3] def changes (s : Joint) : List Block → List Change
  | [] => []
  | b :: bs => block s b ++ changes (SummarySequence.next s b) bs

@[coder_level 3] theorem sequence (ok : Ready i s) {bs : List Block} (run : SummarySequence.Run s bs) :
    Link s (bs.foldl SummarySequence.next s) (changes s bs) (bs.flatMap Block.billed) := by
  induction bs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    have valid : Ready i (SummarySequence.next s b) :=
      (SummarySequence.history ok (xs := [b]) ⟨run.1,trivial⟩).1
    exact join (linked ok run.1) (ih valid run.2)

@[coder_level 3] def blocks (a : State) (xs : List Input) :=
  (SummaryIntent.trace a xs).flatMap Decision.blocks
@[coder_level 3] def trail (a : State) (xs : List Input) := changes a.joint (blocks a xs)
@[coder_level 3] def billed (a : State) (xs : List Input) := (blocks a xs).flatMap Block.billed

variable {a : State} {xs ys : List Input}

@[coder_level 3] theorem replay (ok : SummaryIntent.Valid i a) (legal : SummaryIntent.Legal a xs) :
    Link a.joint (SummaryIntent.execute a xs).joint (trail a xs) (billed a xs) := by
  obtain ⟨run,_,final,_⟩ := SummaryIntent.history ok legal
  rw [final]; exact sequence ok.1 run

-- Goal attribution is determined by whether a later committed
-- retirement exists. No comparison of objective labels, revisions or IDs.
@[coder_level 0] def reset : Change → Bool
  | .retire => true
  | _ => false

@[coder_level 1] def objective (previous : Bool) : List Change → List Receipt
  | [] => []
  | .goal r :: cs => if cs.any reset = previous then r :: objective previous cs
                     else objective previous cs
  | _ :: cs => objective previous cs

@[coder_level 0] def outside : Change → Option Receipt
  | .other r => some r
  | _ => none

@[coder_level 0] def pursuit : Change → Option Receipt
  | .goal r => some r
  | _ => none

@[coder_level 2] theorem same (quiet : cs.any reset = false) :
    objective true cs = [] ∧ objective false cs = cs.filterMap pursuit := by
  induction cs with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    simp only [List.any_cons,Bool.or_eq_false_iff] at quiet
    obtain ⟨old,now⟩ := ih quiet.2
    cases c <;> simp [objective,quiet.2,old,now,List.filterMap_cons,pursuit]

-- A last cut can occur inside a multi-command span. Resolve it on the
-- actual projected change word, not just at an input or block boundary.
@[coder_level 2] theorem last (cs : List Change) (quiet : ds.any reset = false) :
    objective true (cs ++ .retire :: ds) = cs.filterMap pursuit ∧
    objective false (cs ++ .retire :: ds) = ds.filterMap pursuit := by
  induction cs with
  | nil => exact same (cs := ds) quiet
  | cons c cs ih =>
    have later : (cs ++ .retire :: ds).any reset = true := by simp [reset]
    cases c <;> simp [objective,later,ih.1,ih.2,List.filterMap_cons,pursuit]

@[coder_level 1] theorem cons (r : Receipt) (rs : List Receipt) :
    units (r :: rs) = r.amount.getD 0 + units rs := rfl

@[coder_level 2] theorem partition (cs : List Change) :
    units (cs.filterMap receipt) = units (objective false cs) + units (objective true cs) +
      units (cs.filterMap outside) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> cases h : cs.any reset <;>
      simp [List.filterMap_cons,receipt,outside,objective,h,cons] <;> omega

-- Initial used belongs to the current objective until the first retirement.
-- Initial retired and ordinary are never reclassified.
@[coder_invariant, coder_level 2] def Split (m : Meter) (n : Nat) (cs : List Change)
    (t : Meter × Nat) : Prop :=
  t.2 = (if cs.any reset then 0 else n) + units (objective false cs) ∧
  t.1.retired = m.retired + (if cs.any reset then n else 0) + units (objective true cs) ∧
  t.1.ordinary = m.ordinary + units (cs.filterMap outside)

@[coder_level 2] theorem separate (m : Meter) (n : Nat) (cs : List Change) :
    Split m n cs (cs.foldl Lifetime.advance (m,n)) := by
  induction cs generalizing m n with
  | nil => simp [Split,objective,units]
  | cons c cs ih =>
    obtain ⟨here,old,other⟩ := ih (Lifetime.step m n c) (Lifetime.current n c)
    simp only [Split,List.foldl_cons,Lifetime.advance,here,old,other]
    cases c <;> cases h : cs.any reset <;>
      simp [List.filterMap_cons,outside,objective,h,cons,reset,Lifetime.step,Lifetime.current] <;> omega

@[coder_level 3] theorem exact_units (link : Link s t cs rs) :
    Split s.meter (Lifecycle.used s.localState) cs (pair t) ∧
    total t = total s + units rs := by
  have split := separate s.meter (Lifecycle.used s.localState) cs
  change Split _ _ _ (cs.foldl Lifetime.advance (pair s)) at split
  rw [← link.1] at split
  refine ⟨split,?_⟩
  obtain ⟨here,old,other⟩ := split
  have all := partition cs
  rw [link.2] at all
  simp only [pair] at here old other
  unfold total; rw [here,old,other,all]; split <;> omega

-- The billed list comes from the existing decision/block projection, NOT
-- the lifetime reconstruction. Validity need not imply bill completeness.
@[coder_level 3] theorem history (ok : SummaryIntent.Valid i a) (legal : SummaryIntent.Legal a xs) :
    let t := (SummaryIntent.execute a xs).joint
    let bs := (SummaryIntent.trace a xs).flatMap Decision.blocks
    let rs := bs.flatMap Block.billed
    Lifecycle.used t.localState + t.meter.retired + t.meter.ordinary =
      Lifecycle.used a.joint.localState + a.joint.meter.retired + a.joint.meter.ordinary +
        (rs.map fun r => r.amount.getD 0).sum ∧
    Split a.joint.meter (Lifecycle.used a.joint.localState) (trail a xs) (pair t) ∧
    Lifetime.Balanced t.meter (Lifecycle.used t.localState) ∧
    t.meter.bill = (rs.map Receipt.call).foldl Accounting.record a.joint.meter.bill ∧
    t.meter.ordinary = a.joint.meter.ordinary + SummarySequence.outsideUnits a.joint bs ∧
    t.meter.bill.calls = a.joint.meter.bill.calls + rs.length ∧
    (t.meter.bill.complete = true ↔ a.joint.meter.bill.complete = true ∧
      ∀ r ∈ rs, r.amount.isSome = true) := by
  intro t bs rs
  obtain ⟨split,all⟩ := exact_units (replay ok legal)
  obtain ⟨effect,_,calls⟩ := SummaryIntent.accounting ok legal
  obtain ⟨run,_,final,_⟩ := SummaryIntent.history ok legal
  refine ⟨all,split,effect.1.1.2,effect.2.2.1,effect.2.2.2.2.1,calls,?_⟩
  unfold t; rw [final]; exact (SummarySequence.ledger ok.1 run).2.2.2.1

@[coder_level 3] theorem retained (ok : SummaryIntent.Valid i a) (legal : SummaryIntent.Legal a xs)
    (quiet : (trail a xs).any reset = false) :
    let t := (SummaryIntent.execute a xs).joint
    Lifecycle.used t.localState = Lifecycle.used a.joint.localState +
      units ((trail a xs).filterMap pursuit) ∧
    t.meter.retired = a.joint.meter.retired ∧
    t.meter.ordinary = a.joint.meter.ordinary + units ((trail a xs).filterMap outside) := by
  obtain ⟨now,old,other⟩ := (history ok legal).2.1
  obtain ⟨empty,current⟩ := same quiet
  simp only [quiet,Bool.false_eq_true,↓reduceIte,empty,current] at now old
  exact ⟨now,old,other⟩

@[coder_level 3] theorem lifetimes (ok : SummaryIntent.Valid i a) (legal : SummaryIntent.Legal a xs)
    (cut : trail a xs = cs ++ .retire :: ds) (quiet : ds.any reset = false) :
    let t := (SummaryIntent.execute a xs).joint
    Lifecycle.used t.localState = units (ds.filterMap pursuit) ∧
    t.meter.retired = a.joint.meter.retired + Lifecycle.used a.joint.localState +
      units (cs.filterMap pursuit) ∧
    t.meter.ordinary = a.joint.meter.ordinary + units ((trail a xs).filterMap outside) := by
  obtain ⟨now,old,other⟩ := (history ok legal).2.1
  obtain ⟨pre,post⟩ := last cs quiet
  have changed : (trail a xs).any reset = true := by simp [cut,reset]
  simp only [changed,↓reduceIte,Nat.zero_add] at now
  rw [cut,post] at now
  simp only [changed,↓reduceIte] at old
  rw [cut,pre] at old
  exact ⟨now,old,other⟩

@[coder_level 2] theorem changes_append (s : Joint) (bs more : List Block) :
    changes s (bs ++ more) = changes s bs ++ changes (bs.foldl SummarySequence.next s) more := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append,changes,ih,List.append_assoc,List.foldl_cons]

-- Restarting the calculation at a raw input cut, even with an open
-- reservation and an already incomplete ledger, loses no earlier evidence.
@[coder_level 3] theorem splice (ok : SummaryIntent.Valid i a)
    (legal : SummaryIntent.Legal a (xs ++ ys)) :
    let b := SummaryIntent.execute a xs
    let t := SummaryIntent.execute a (xs ++ ys)
    trail a (xs ++ ys) = trail a xs ++ trail b ys ∧
    billed a (xs ++ ys) = billed a xs ++ billed b ys ∧
    total b.joint = total a.joint + units (billed a xs) ∧
    total t.joint = total b.joint + units (billed b ys) := by
  intro b t
  obtain ⟨pre,post⟩ := (SummaryIntent.split ..).mp legal
  obtain ⟨_,valid,final,_⟩ := SummaryIntent.history ok pre
  have eq : blocks a (xs ++ ys) = blocks a xs ++ blocks b ys := by
    unfold blocks; rw [SummaryIntent.split_trace,List.flatMap_append]
  refine ⟨?_,by simp only [billed,eq,List.flatMap_append],(exact_units (replay ok pre)).2,?_⟩
  · unfold trail; rw [eq,changes_append,← show b.joint = (blocks a xs).foldl SummarySequence.next a.joint from final]
  · unfold t SummaryIntent.execute; rw [List.foldl_append]; exact (exact_units (replay valid post)).2

-- Why raw token arithmetic fails. On an uncounted row some input or
-- output can still reach the ledger. This is a discrepancy in retained
-- counters, NOT an estimate of actual missing work.
@[coder_level 0] def raw (b : Accounting.Ledger) := b.input - b.cached + b.output
@[coder_level 1] def residual (r : Receipt) :=
  if r.amount.isSome then 0 else r.call.input - r.call.cached + r.call.output

@[coder_level 1] theorem row (r : Receipt) :
    r.call.input - r.call.cached + r.call.output = r.amount.getD 0 + residual r := by
  obtain ⟨le,eq⟩ := r.balance
  unfold residual; split
  next full => have := eq full; omega
  next miss => cases h : r.amount <;> simp [h] at miss ⊢

@[coder_level 2] theorem discrepancy (b : Accounting.Ledger) (bound : b.cached ≤ b.input)
    (rs : List Receipt) :
    raw ((rs.map Receipt.call).foldl Accounting.record b) = raw b + units rs +
      (rs.map residual).sum := by
  induction rs generalizing b with
  | nil => rfl
  | cons r rs ih =>
    let c := Accounting.record b r.call
    have le := r.balance.1
    have one : raw c = raw b + r.amount.getD 0 + residual r := by
      have eq := row r
      simp only [c,raw,Accounting.record]; omega
    rw [List.map_cons,List.foldl_cons,ih c (Nat.add_le_add bound le),one,cons,List.map_cons,List.sum_cons]
    omega

@[coder_level 3] theorem difference (ok : SummaryIntent.Valid i a) (legal : SummaryIntent.Legal a xs) :
    let s := a.joint
    let t := (SummaryIntent.execute a xs).joint
    let excess := ((billed a xs).map residual).sum
    raw t.meter.bill + total s = raw s.meter.bill + total t + excess ∧
    (s.meter.bill.complete = true →
      raw t.meter.bill = total t + excess ∧ (raw t.meter.bill = total t ↔ excess = 0)) := by
  intro s t excess
  have count : total t = total s + units (billed a xs) := (history ok legal).1
  have bal : Lifetime.Balanced s.meter (Lifecycle.used s.localState) := ok.1.1.2
  have rawEq : raw t.meter.bill = raw s.meter.bill + units (billed a xs) + excess := by
    exact (congrArg raw (history ok legal).2.2.2.1).trans (discrepancy _ bal.1 _)
  refine ⟨by omega,fun complete => ?_⟩
  have base : raw s.meter.bill = total s := by
    obtain ⟨le,all⟩ := bal
    have := all complete
    unfold total raw; omega
  omega

namespace Witness
open SummaryIntent (execute Legal Valid)
open SummaryIntent.Demo (seed seed_valid ticket)
open IntentReplay (request progress)
open SettledTurns (Segment Cut)

-- A real delivered progress turn in the first lifetime, not a fabricated
-- meter with a preloaded retired or incomplete balance.
@[coder_level 1] def launch : Cut :=
  .command (.command (.replace ⟨9,17⟩ none .plain) {}) none

@[coder_level 3] def turn : Segment :=
  let s := MultiWindow.execute seed.joint launch.actions
  let h := AccountedGoal.advance s ⟨none,.dispatch true⟩
  let w := Posting.beginTurn h ⟨9,.active,none,0,1⟩ false
  ⟨none,true,[(.ask true,.send (Physical.stamp w))],{w with phase := .owed},⟨progress,[]⟩⟩

@[coder_level 1] def lead : List Input := [.span [launch,.delivered turn],.submit request]

@[coder_level 3] theorem reached :
    Valid 17 seed ∧ Legal seed lead ∧ execute seed lead = IntentReplay.held false ∧
    billed seed lead = [progress] ∧ total (execute seed lead).joint = 27 := by
  have path : SettledTurns.Delivered (MultiWindow.execute seed.joint launch.actions) turn
      ⟨9,.active,none,0,1⟩ := by
    refine ⟨rfl,rfl,⟨false,?_⟩,rfl,rfl⟩
    exact .cons (e := (Physical.Event.ask true,Physical.Effect.send (Physical.stamp turn.waiting))) rfl .nil
  exact ⟨seed_valid,⟨fun _ => ⟨trivial,⟨_,path⟩,trivial⟩,trivial,trivial⟩,rfl,rfl,rfl⟩

-- Malformed: reads and writes overlap the available input. The rejected
-- sample keeps its raw input/output fields on the call but no cached read.
-- The valid alternative has measured zero reads, with the same call totals.
@[coder_level 1] def small (good : Bool) : Receipt :=
  ⟨some (if good then ⟨10,0,3,1⟩ else ⟨10,8,3,1⟩),some 2,none,.progress,none,true⟩
@[coder_level 1] def large (good : Bool) : Receipt :=
  ⟨some (if good then ⟨20,0,4,1⟩ else ⟨20,17,4,1⟩),some 5,none,.progress,none,true⟩
@[coder_level 1] def estimate : Receipt :=
  ⟨some ⟨6,5,1,0⟩,some 1,none,.progress,none,false⟩

@[coder_level 1] theorem readings :
    (small true).amount = some 12 ∧ (large true).amount = some 25 ∧
    (small false).sample = none ∧ (large false).sample = none ∧
    (small false).amount = none ∧ (large false).amount = none ∧
    residual (small false) = 12 ∧ residual (large false) = 25 ∧
    SummaryCut.absent.amount = none ∧ residual SummaryCut.absent = 0 ∧
    estimate.cacheMeasured = false ∧ estimate.amount = some 7 ∧ residual estimate = 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Recovery of 72 produces the absent receipt. Its late callback is stale.
-- A committed clear, an ordinary call, then a fresh objective with the
-- same label demonstrate why labels cannot partition the evidence.
@[coder_level 1] def tail (first : Bool) : List Input := [
  .callback 71 (.response (small first) false),
  .submit (ticket 72 28 9),.recover,.callback 72 (.response progress true),
  .span [.command (.command .clear {}) none,.ordinary none (small true),launch],
  .submit (ticket 73 30 10),.callback 73 (.response (large (!first)) true),
  .submit (ticket 74 31 11),.callback 74 (.response estimate true),
  .submit (ticket 75 32 12)]

@[coder_level 1] def word (first : Bool) := lead ++ tail first
@[coder_level 3] def result (first : Bool) := execute seed (word first)

@[coder_level 3] theorem legal (first : Bool) : Legal seed (word first) := by
  unfold word; rw [SummaryIntent.split]
  refine ⟨reached.2.1,?_⟩
  rw [reached.2.2.1]
  refine ⟨trivial,trivial,trivial,trivial,fun _ => ⟨trivial,?_,trivial,trivial⟩,
    trivial,trivial,trivial,trivial,trivial,trivial⟩
  cases first <;> rfl

@[coder_level 3] theorem evidence (first : Bool) :
    let t := result first
    let cs := trail seed (word first)
    t.pending = some (ticket 75 32 12) ∧ SummaryIntent.paid t.closed = [71,72,73,74] ∧
    billed seed (word first) =
      [progress,small first,SummaryCut.absent,small true,large (!first),estimate] ∧
    objective true cs = [progress,small first,SummaryCut.absent] ∧
    cs.filterMap outside = [small true] ∧ objective false cs = [large (!first),estimate] := by
  cases first <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Compute only the common six-call fold, not the entire owner trace.
@[coder_level 1] def book := PartFuel.ledger {} [progress,small true,SummaryCut.absent,
  small true,large false,estimate]

@[coder_level 3] theorem seeded (run : Legal seed xs) :
    let t := execute seed xs
    Valid 17 t ∧ t.joint.meter.bill = PartFuel.ledger {} (billed seed xs) ∧
    total t.joint = units (billed seed xs) := by
  have h := history seed_valid run
  exact ⟨(SummaryIntent.history seed_valid run).2.1,h.2.2.2.1,h.1.trans (Nat.zero_add _)⟩

@[coder_level 3] theorem readback (first : Bool) : (result first).joint.meter.bill = book := by
  unfold result
  rw [(seeded (legal first)).2.1,(evidence first).2.2.1]
  cases first <;> rfl

@[coder_level 3] theorem buckets (first : Bool) :
    let t := (result first).joint
    t.meter.retired = (if first then 39 else 27) ∧ t.meter.ordinary = 12 ∧
    Lifecycle.used t.localState = (if first then 7 else 32) := by
  intro t
  obtain ⟨now,old,other⟩ := (history seed_valid (legal first)).2.1
  obtain ⟨_,_,_,past,ordinary,present⟩ := evidence first
  have empty : Lifecycle.used seed.joint.localState = 0 := rfl
  simp only [pair,empty,ite_self,past,ordinary,present] at now old other
  cases first <;> exact ⟨old,other,now⟩

@[coder_level 2] theorem totals (first : Bool) (t : Joint) (read : t.meter.bill = book)
    (eq : total t = units [progress,small first,SummaryCut.absent,small true,large (!first),estimate]) :
    t.meter.bill.complete = false ∧ t.meter.bill.calls = 6 ∧
    total t = (if first then 58 else 71) ∧ raw t.meter.bill = 83 ∧ raw t.meter.bill ≠ total t := by
  rw [read,eq]
  cases first <;> exact ⟨rfl,rfl,rfl,rfl,by decide⟩

@[coder_level 3] theorem counted (first : Bool) :
    let t := (result first).joint
    Valid 17 (result first) ∧ t.meter.bill.complete = false ∧ t.meter.bill.calls = 6 ∧
    total t = (if first then 58 else 71) ∧ raw t.meter.bill = 83 ∧ raw t.meter.bill ≠ total t := by
  obtain ⟨valid,_,eq⟩ := seeded (legal first)
  rw [(evidence first).2.2.1] at eq
  exact ⟨valid,totals first _ (readback first) eq⟩

@[coder_level 3] theorem contrast :
    let a := (result true).joint
    let b := (result false).joint
    a.meter.bill = b.meter.bill ∧ total a = 58 ∧ total b = 71 ∧
    ¬ ∃ f : Accounting.Ledger → Nat,
      f a.meter.bill = total a ∧ f b.meter.bill = total b := by
  intro a b
  have same : a.meter.bill = b.meter.bill := (readback true).trans (readback false).symm
  have left : total a = 58 := (counted true).2.2.2.1
  have right : total b = 71 := (counted false).2.2.2.1
  refine ⟨same,left,right,?_⟩
  rintro ⟨f,l,r⟩
  have bad : 58 = 71 := left.symm.trans (l.symm.trans ((congrArg f same).trans (r.trans right)))
  contradiction

end Witness
end Coder.System.UnitHistory
