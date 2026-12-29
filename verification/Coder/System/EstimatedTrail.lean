import Coder.System.SummaryIntent

/-! Thread an estimate through the existing serialized pursuit projections.
Only retirement ends an accounting lifetime. The estimate is not a field of
Joint; segment logs are observations, not trusted opening estimates. -/
namespace Coder.System.EstimatedTrail
open AccountedGoal (Joint)
open MultiWindow (Ready)
open SettledTurns (Segment Cut)
open SummarySequence (Block Request)
open Session (Receipt)

@[coder_level 1] def gap (r : Receipt) := Physical.estimate ⟨r,[]⟩

section Replay
open Physical
variable {cap : Option Nat} {s t : State} {xs : List (Event × Effect)}

-- The estimate is not consulted for admission, matching or payment.
@[coder_level 2] theorem rebase (run : Posting.Attempts cap s xs t) (prior : Bool) :
    ∃ out, Posting.Attempts cap {s with estimated := prior} xs {t with estimated := out} := by
  induction run generalizing prior with
  | nil => exact ⟨prior,.nil⟩
  | @cons a e u ys v hit _ ih =>
    suffices ∃ b, perform cap {a with estimated := prior} e.1 =
        (e.2,{u with estimated := b}) by
      obtain ⟨b,h⟩ := this
      obtain ⟨out,tail⟩ := ih b
      exact ⟨out,.cons (e := e) h tail⟩
    change perform cap a e.1 = (e.2,u) at hit
    obtain ⟨ev,f⟩ := e
    cases ev
    case' ask enabled => by_cases cond : Physical.admit cap a enabled = true
    case' callback tag p => by_cases cond : a.phase = .owed ∧ tag = stamp a
    case' stop => by_cases cond : a.phase = .ready
    all_goals
      simp only [perform,cond,↓reduceIte] at hit
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hit
      try simp only [Physical.admit,stamp] at cond
      simp only [perform,Physical.admit,stamp,cond,↓reduceIte,record]
      exact ⟨_,rfl⟩

@[coder_level 3] theorem replay (ok : Valid cap s) (run : Posting.Attempts cap s xs t)
    (prior : Bool) :
    let rs := ((xs.map Prod.snd).filterMap packet).map Exchanges.Packet.receipt
    Posting.Attempts cap {s with estimated := prior} xs
      {t with estimated := prior || rs.any gap} := by
  intro rs
  obtain ⟨out,path⟩ := rebase run prior
  have init : Valid cap {s with estimated := prior} := ok
  have bit : out = (prior || rs.any gap) := by
    unfold rs; rw [List.any_map]
    exact (Physical.history init (Posting.effects path)).2.2.2.2.1
  rwa [bit] at path
end Replay

-- Full log, not just an equal charge or a list of successful callbacks.
@[coder_level 3] def Linked (s : Joint) (b : Segment) (prior out : Bool) : Prop :=
  let t := MultiWindow.step s (.turn b.job)
  let u := Physical.record b.waiting b.last
  ∃ g, MultiWindow.admit s b.job = some g ∧ t.localState.goal = some u.data.goal ∧
    t.meter = u.data.meter ∧ u.phase = .closed ∧
    Posting.Attempts b.cap (Posting.beginTurn (MultiWindow.hold s b.job) g prior)
      b.events {u with estimated := out}

variable {i : Nat} {s : Joint} {b : Segment} {g : Goal.State}

@[coder_level 3] theorem segment (ok : Ready i s) (path : SettledTurns.Delivered s b g)
    (prior : Bool) : Linked s b prior (prior || (Cut.delivered b).billed.any gap) := by
  obtain ⟨hit,goal,meter,⟨seen,run⟩,_⟩ := SettledTurns.project_turn ok path
  have valid := AccountedGoal.preserve ok.1 b.job.ask
  exact ⟨g,hit,goal,meter,path.2.2.2.2,replay (Posting.initial valid path.2.1) run prior⟩

-- Only scheduled spans and admitted summary outcomes can contribute.
-- Refusals before reservation remain visible as no-ops.
@[coder_level 1] inductive Event where
  | owner (c : Cut)
  | part (q : Request) (a : SummaryCut.Result)
  | refused (q : Request)

@[coder_level 1] def events : Block → List Event
  | .span cs => cs.map Event.owner
  | .part q a => [.part q a]
  | .refused q => [.refused q]

@[coder_level 3] def move (s : Joint) : Event → Joint
  | .owner c => MultiWindow.execute s c.actions
  | .part _ a => SummaryCut.settle s a
  | .refused _ => s

@[coder_level 1] def evidence : Event → List Receipt
  | .owner (.delivered b) => (Cut.delivered b).billed
  | .part _ a => (SummaryCut.debit a).toList
  | _ => []

@[coder_level 3] def reset (s : Joint) : Event → Bool
  | .owner (.command ctl cap) =>
    match AccountedGoal.impact s.localState
        (AccountedGoal.authorize s.meter ⟨cap,MultiWindow.localEvent ctl⟩) with
    | .retire => true
    | _ => false
  | _ => false

@[coder_level 3] def carry (s : Joint) (prior : Bool) : Event → Bool
  | .part _ a => match SummaryCut.debit a with
    | none => prior
    | some r => SummaryCut.estimated prior s r
  | .owner (.delivered b) => prior || (Cut.delivered b).billed.any gap
  | e => if reset s e then false else prior

@[coder_level 3] def scan (s : Joint) (prior : Bool) : List Event → Bool
  | [] => prior
  | e :: es => scan (move s e) (carry s prior e) es

@[coder_invariant, coder_level 3] def Same (s : Joint) : List Event → Prop
  | [] => True
  | e :: es => reset s e = false ∧ Same (move s e) es

@[coder_invariant, coder_level 3] def Thread (s : Joint) (prior : Bool) : List Event → Prop
  | [] => True
  | e :: es =>
    (match e with
     | .owner (.delivered b) => Linked s b prior (carry s prior e)
     | .part q _ => SummarySequence.accepts s q = true
     | _ => True) ∧ Thread (move s e) (carry s prior e) es

variable {xs ys : List Event} {prior : Bool}

@[coder_level 2] theorem append (s : Joint) (prior : Bool) (xs ys : List Event) :
    scan s prior (xs ++ ys) = scan (xs.foldl move s) (scan s prior xs) ys ∧
    (Thread s prior (xs ++ ys) ↔ Thread s prior xs ∧
      Thread (xs.foldl move s) (scan s prior xs) ys) := by
  induction xs generalizing s prior with
  | nil => simp [scan,Thread]
  | cons e es ih =>
    obtain ⟨eq,split⟩ := ih (move s e) (carry s prior e)
    simp only [List.cons_append,List.foldl_cons,scan,Thread,eq,split,and_assoc,true_and]

@[coder_level 3] theorem forced (ok : Ready i s) {out : Bool} (run : Linked s b prior out) :
    out = (prior || (Cut.delivered b).billed.any gap) := by
  obtain ⟨g,hit,_,_,_,path⟩ := run
  have held := AccountedGoal.preserve ok.1 b.job.ask
  have goal := ((MultiWindow.admitted _ _ _).mp hit).2.2.1
  have law := (Physical.history (Posting.initial held goal) (Posting.effects path)).2.2.2.2.1
  rw [Cut.billed,List.any_map]; exact law

@[coder_level 3] theorem opening (run : Thread s prior
    (xs ++ .owner (.delivered b) :: ys)) :
    let seen := scan s prior xs
    Linked (xs.foldl move s) b seen (seen || (Cut.delivered b).billed.any gap) := by
  have tail := ((append ..).2.mp run).2
  exact tail.1

@[coder_level 3] theorem span (ok : Ready i s) {cs : List Cut}
    (run : SettledTurns.Schedule s cs) (prior : Bool) :
    let es := cs.map Event.owner
    es.foldl move s = MultiWindow.execute s (cs.flatMap Cut.actions) ∧ Thread s prior es := by
  induction cs generalizing s prior with
  | nil => exact ⟨rfl,trivial⟩
  | cons c cs ih =>
    obtain ⟨here,tail⟩ := run
    obtain ⟨eq,more⟩ := ih (MultiWindow.history ok c.actions).1 tail (carry s prior (.owner c))
    simp only [List.map_cons,List.foldl_cons,List.flatMap_cons,MultiWindow.execute,List.foldl_append]
    refine ⟨eq,?_,more⟩
    cases c with
    | delivered b => obtain ⟨g,path⟩ := here; exact segment ok path prior
    | _ => trivial

@[coder_level 3] theorem blocks (ok : Ready i s) {bs : List Block}
    (run : SummarySequence.Run s bs) (prior : Bool) :
    let es := bs.flatMap events
    es.foldl move s = bs.foldl SummarySequence.next s ∧ Thread s prior es := by
  induction bs generalizing s prior with
  | nil => exact ⟨rfl,trivial⟩
  | cons a bs ih =>
    obtain ⟨here,later⟩ := run
    have one : (events a).foldl move s = SummarySequence.next s a ∧ Thread s prior (events a) := by
      cases a with
      | span cs => exact span ok here prior
      | part q ans => exact ⟨rfl,here,trivial⟩
      | refused q => exact ⟨rfl,trivial,trivial⟩
    have good : Ready i (SummarySequence.next s a) :=
      (SummarySequence.history ok (xs := [a]) ⟨here,trivial⟩).1
    obtain ⟨eq,more⟩ := ih good later (scan s prior (events a))
    simp only [List.flatMap_cons,List.foldl_cons,List.foldl_append,(append ..).2,one.1]
    exact ⟨eq,one.2,more⟩

@[coder_level 3] theorem contribution {e : Event}
    (run : Thread s prior (e :: xs)) (same : reset s e = false) :
    carry s prior e = (prior || (evidence e).any gap) := by
  cases e with
  | part q a =>
    have pass : SummarySequence.accepts s q = true := run.1
    have live := (SummarySequence.authorized (a := a) pass).2.1
    cases h : SummaryCut.debit a <;>
      simp [carry,evidence,h,SummaryCut.estimated,live,gap,Physical.estimate]
  | refused q => simp [carry,evidence,reset]
  | owner c => cases c <;> simp [carry,evidence,same]

@[coder_level 3] theorem exact_or (run : Thread s prior xs) (same : Same s xs) :
    scan s prior xs = (prior || (xs.flatMap evidence).any gap) := by
  induction xs generalizing s prior with
  | nil => simp [scan]
  | cons e es ih =>
    rw [scan,ih run.2 same.2,contribution run same.1,List.flatMap_cons,List.any_append,Bool.or_assoc]

@[coder_level 3] theorem retained (run : Thread s prior (xs ++ ys))
    (same : Same (xs.foldl move s) ys) :
    scan s prior (xs ++ ys) = (scan s prior xs || (ys.flatMap evidence).any gap) := by
  rw [(append ..).1,exact_or (((append ..).2.mp run).2) same]

-- Even when only the last callback is measured, retain uncertainty
-- introduced by earlier tool responses within that very turn.
@[coder_level 3] theorem terminal (run : Thread s prior (xs ++ [.owner (.delivered b)]))
    (reads : b.last.receipt.cacheMeasured = true) (units : b.last.receipt.amount.isSome = true) :
    let ps := (b.log.map Prod.snd).filterMap Physical.packet
    scan s prior (xs ++ [.owner (.delivered b)]) = (scan s prior xs || ps.any Physical.estimate) := by
  have paid : (Cut.delivered b).billed =
      ((b.log.map Prod.snd).filterMap Physical.packet).map Exchanges.Packet.receipt ++ [b.last.receipt] := by
    simp [Cut.billed,Segment.events,Physical.packet]
  have known : gap b.last.receipt = false := by
    obtain ⟨n,eq⟩ := Option.isSome_iff_exists.mp units
    simp [gap,Physical.estimate,reads,eq]
  rw [retained run ⟨rfl,trivial⟩]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,evidence,paid,List.any_append,
    List.any_cons,known,List.any_nil,Bool.or_false,List.any_map]
  rfl

-- After any physical prefix and summary interleaving, a measured closing
-- segment preserves both possible values, not just the true case.
@[coder_level 3] theorem measured (run : Thread s prior (xs ++ [.owner (.delivered b)]))
    (known : ∀ r ∈ (Cut.delivered b).billed, r.cacheMeasured = true ∧ r.amount.isSome = true) :
    Linked (xs.foldl move s) b (scan s prior xs) (scan s prior xs) ∧
    scan s prior (xs ++ [.owner (.delivered b)]) = scan s prior xs := by
  have none : (Cut.delivered b).billed.any gap = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨r,mem,h⟩ := List.any_eq_true.mp hit
    obtain ⟨meas,some⟩ := known r mem
    simp [gap,Physical.estimate,meas,Option.isNone_iff_eq_none] at h
    simp [h] at some
  have path := opening run
  simp only [none,Bool.or_false] at path
  exact ⟨path,by rw [(append ..).1]; simp [scan,carry,none]⟩

@[coder_level 3] theorem retirement (s : Joint) (ctl : MultiWindow.Control) (cap : Option Nat) :
    let v := AccountedGoal.result s ⟨cap,MultiWindow.localEvent ctl⟩
    reset s (.owner (.command ctl cap)) = true ↔
      match ctl with
      | .command .clear _ => v = .saved
      | .command (.replace ..) _ => v = .started
      | _ => False := by
  cases ctl with
  | command cmd checks =>
    cases cmd <;> simp [reset,AccountedGoal.impact,AccountedGoal.result,AccountedGoal.authorize,
      MultiWindow.localEvent] <;> grind
  | _ => simp [reset,AccountedGoal.impact,AccountedGoal.authorize,MultiWindow.localEvent]

@[coder_level 3] theorem restart {e : Event} (run : Thread s prior (xs ++ e :: ys))
    (cut : reset (xs.foldl move s) e = true) (same : Same (move (xs.foldl move s) e) ys) :
    scan s prior (xs ++ e :: ys) = (ys.flatMap evidence).any gap := by
  have zero : carry (xs.foldl move s) (scan s prior xs) e = false := by
    cases e with
    | owner c => cases c <;> first | cases cut | simp [carry,cut]
    | _ => cases cut
  have tail := ((append ..).2.mp run).2.2
  rw [(append ..).1,scan,exact_or tail same,zero,Bool.false_or]

section Intent
open SummaryIntent (State Input Decision trace execute Legal Valid)

@[coder_level 3] def trail (u : State) (as : List Input) :=
  ((trace u as).flatMap Decision.blocks).flatMap events

variable {u : State} {as bs : List Input}

@[coder_level 3] theorem history (ok : Valid i u) (legal : Legal u as) (prior : Bool) :
    let t := execute u as
    let es := trail u as
    let parts := (trace u as).flatMap Decision.blocks
    t.joint = es.foldl move u.joint ∧ Thread u.joint prior es ∧
    (Same u.joint es → scan u.joint prior es = (prior || (es.flatMap evidence).any gap)) ∧
    MultiWindow.Effect i u.joint t.joint (parts.flatMap Block.billed) (parts.flatMap Block.turns)
      (SummarySequence.outsideUnits u.joint parts) ∧ (SummaryIntent.paid t.closed).Nodup := by
  obtain ⟨run,_,eq,_⟩ := SummaryIntent.history ok legal
  obtain ⟨endEq,path⟩ := blocks ok.1 run prior
  obtain ⟨effect,ids,_⟩ := SummaryIntent.accounting ok legal
  exact ⟨eq.trans endEq.symm,path,exact_or path,effect,ids⟩

@[coder_level 3] theorem resume (ok : Valid i u) (legal : Legal u (as ++ bs)) (prior : Bool) :
    let v := execute u as
    let seen := scan u.joint prior (trail u as)
    scan u.joint prior (trail u (as ++ bs)) = scan v.joint seen (trail v bs) ∧
    Thread v.joint seen (trail v bs) := by
  have eq := (history ok ((SummaryIntent.split ..).mp legal).1 prior).1
  have path := (history ok legal prior).2.1
  simp only [trail,SummaryIntent.split_trace,List.flatMap_append] at path ⊢
  unfold trail at eq
  rw [(append ..).1,eq]
  exact ⟨rfl,((append ..).2.mp path).2⟩
end Intent

namespace Witness
open SummaryIntent (Input execute Legal Valid)
open SummaryCut.Demo (live)

-- A supplied debit, not a price computed from counters.
@[coder_level 1] def receipt (reads : Bool) : Receipt :=
  ⟨some ⟨1,0,0,0⟩,some 1,some 2,.progress,none,reads⟩

@[coder_level 1] def start : SummaryIntent.State := {joint := live}

-- The bare schedule uses false for *both* cached waiting snapshots.
@[coder_level 3] def main (s : Joint) (used turn : Nat) (finish : Bool) : Segment :=
  let h := AccountedGoal.advance s ⟨none,.dispatch true⟩
  let u := Posting.beginTurn h ⟨9,.active,some 10,used,turn⟩ false
  ⟨none,true,[(.ask true,.send (Physical.stamp u))],{u with phase := .owed},
    ⟨receipt true,if finish then [.update .complete] else []⟩⟩

@[coder_level 3] def first := main live 0 1 false

-- A stale callback on either side of the real response has no debit.
@[coder_level 1] def front (reads : Bool) : List Input :=
  [.span [.delivered first],.submit SummaryIntent.Demo.first,.callback 72 .uncertain,
    .callback 71 (.response (receipt reads) true),.callback 71 .uncertain]

@[coder_level 3] def middle := (execute start (front true)).joint
@[coder_level 3] def last := main middle 4 2 true
@[coder_level 1] def word (reads : Bool) := front reads ++ [Input.span [.delivered last]]

@[coder_level 3] theorem legal (reads : Bool) : Valid 17 start ∧ Legal start (word reads) := by
  have a : SettledTurns.Delivered live first ⟨9,.active,some 10,0,1⟩ := by
    refine ⟨rfl,rfl,⟨false,?_⟩,rfl,rfl⟩
    exact .cons (e := (Physical.Event.ask true,Physical.Effect.send (Physical.stamp first.waiting))) rfl .nil
  have b : SettledTurns.Delivered middle last ⟨9,.active,some 10,4,2⟩ := by
    refine ⟨rfl,rfl,⟨false,?_⟩,rfl,rfl⟩
    exact .cons (e := (Physical.Event.ask true,Physical.Effect.send (Physical.stamp last.waiting))) rfl .nil
  refine ⟨SummaryIntent.initial (SummaryCut.Demo.valid _) rfl rfl,?_⟩
  cases reads <;> exact ⟨fun _ => ⟨⟨_,a⟩,trivial⟩,trivial,trivial,trivial,trivial,
    fun _ => ⟨⟨_,b⟩,trivial⟩,trivial⟩

@[coder_level 3] theorem completed (reads : Bool) :
    let pre := trail start (front reads)
    let all := trail start (word reads)
    (execute start (front reads)).joint = middle ∧
    all.flatMap evidence = [receipt true,receipt reads,receipt true] ∧
    scan live false pre = (!reads) ∧ Linked middle last (!reads) (!reads) ∧
    scan live false all = (!reads) ∧
    (execute start (word reads)).joint.localState.goal = some ⟨9,.complete,some 10,6,2⟩ := by
  intro pre all
  obtain ⟨ok,run⟩ := legal reads
  have path : Thread live false (pre ++ [.owner (.delivered last)]) := by
    have h := (history ok run false).2.1
    cases reads <;> exact h
  have known : ∀ r ∈ (Cut.delivered last).billed, r.cacheMeasured = true ∧ r.amount.isSome = true := by
    change ∀ r ∈ [receipt true], _
    intro r mem; obtain rfl := List.mem_singleton.mp mem; exact ⟨rfl,rfl⟩
  obtain ⟨link,kept⟩ := measured path known
  have bit : scan live false pre = (!reads) := by cases reads <;> rfl
  have joint : pre.foldl move live = middle := by cases reads <;> rfl
  rw [bit,joint] at link
  cases reads <;> exact ⟨rfl,rfl,bit,link,kept.trans bit,rfl⟩

@[coder_level 3] theorem contrast :
    (receipt true).call = (receipt false).call ∧ gap (receipt true) = false ∧
    gap (receipt false) = true ∧ (execute start (front false)).joint = middle ∧
    (execute start (word true)).joint = (execute start (word false)).joint ∧
    ¬ ∃ f : Joint → Bool, ∀ reads, f (execute start (front reads)).joint =
      scan live false (trail start (word reads)) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  rintro ⟨f,h⟩
  have value (reads : Bool) : f middle = (!reads) := by
    obtain ⟨eq,_,_,_,bit,_⟩ := completed reads
    rw [← eq,h,bit]
  exact Bool.false_ne_true ((value true).symm.trans (value false))

-- Copying the witness snapshot would turn a real earlier gap into false.
@[coder_level 3] theorem rejected : last.waiting.estimated = false ∧
    Linked middle last true true ∧ ¬ Linked middle last true last.waiting.estimated := by
  obtain ⟨ok,run⟩ := legal true
  have good : Ready 17 middle :=
    (SummaryIntent.history ok ((SummaryIntent.split ..).mp run).1).2.1.1
  refine ⟨rfl,(completed false).2.2.2.1,fun bad => ?_⟩
  exact Bool.false_ne_true ((forced good bad).trans (Bool.true_or _))

end Witness
end Coder.System.EstimatedTrail
