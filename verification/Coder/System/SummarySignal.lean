import Coder.System.EstimatedTrail
import Coder.System.IntentReplay

/-! Select rich terminal evidence by occurrence in the actual summary flight.
The Billing projection steers retry only. In particular its conservative
stop for unencodable reports is NOT a replacement receipt or disk debit. -/
namespace Coder.System.SummarySignal
open SummaryAttempts (Stamp Response safeRetry)
open SummaryIntent (Intent Input State Valid Legal execute step select)
open SummaryCut (Result)
open Session (Receipt)

@[coder_level 1] inductive Signal where
  | unsent
  | bare (status : Nat)
  | report (status : Nat) (r : Receipt) (usable : Bool)

@[coder_level 1] structure Packet where
  signal : Signal
  offered : Bool

-- An observed report takes precedence even on a retryable error status.
-- No invented cost or measured reads. The rich payload stays in the script.
@[coder_level 1] def control : Signal → Billing.Outcome
  | .unsent => .unsent
  | .bare code => Billing.classify true code none
  | .report code r _ => match r.charge with
    | some cost => if r.cacheMeasured then Billing.classify true code (some (cost,r.call.cached))
                   else .uncertain
    | none => .uncertain

@[coder_level 1] def response (x : Packet) : Response := ⟨control x.signal,x.offered⟩

@[coder_level 1] def answer : Signal → Result
  | .unsent => .unsent
  | .bare code => if Billing.mayRetry (control (.bare code)) then .rejected else .uncertain
  | .report _ r usable => .response r usable

@[coder_level 1] theorem report_stops (code : Nat) (r : Receipt) (usable : Bool) :
    Billing.mayRetry (control (.report code r usable)) = false := by
  cases h : r.charge <;> cases k : r.cacheMeasured <;> simp [control,h,k,Billing.classify,Billing.mayRetry]

@[coder_level 1] theorem retry_iff (x : Signal) :
    Billing.mayRetry (control x) = (SummaryCut.debit (answer x)).isNone := by
  cases x with
  | unsent => rfl
  | report code r u => exact report_stops code r u
  | bare code => rw [answer]; cases Billing.mayRetry (control (.bare code)) <;> rfl

@[coder_level 1] theorem encodable (code : Nat) (r : Receipt) (usable : Bool) :
    SummaryCut.Represents (.response r usable) (control (.report code r usable)) ↔
      r.charge.isSome ∧ r.cacheMeasured := by
  refine ⟨fun h => (SummaryCut.represents_iff r usable).mp ⟨_,h⟩,?_⟩
  rintro ⟨priced,measured⟩
  obtain ⟨cost,eq⟩ := Option.isSome_iff_exists.mp priced
  simp [control,eq,measured,Billing.classify,SummaryCut.Represents]

@[coder_level 2] def flight (stamp : Stamp) (fuel : Nat) (xs : List Packet) :=
  SummaryAttempts.run stamp 0 fuel (xs.map response)

-- A nonterminal final visit (retry offered but script ends) has no callback.
@[coder_level 2] def winner (stamp : Stamp) (fuel : Nat) (xs : List Packet) : Option Packet :=
  let f := flight stamp fuel xs
  f.final.bind fun _ => xs[f.visits.length - 1]?

@[coder_level 1] def Pass (x : Packet) := safeRetry (response x)

@[coder_level 1] def First (fuel : Nat) (pre : List Packet) (x : Packet) :=
  (∀ y ∈ pre, Pass y) ∧ pre.length ≤ fuel ∧ (pre.length = fuel ∨ ¬ Pass x)

variable {pre xs : List Packet} {x : Packet} {fuel : Nat}

@[coder_level 1] theorem bare (code : Nat) : Pass ⟨.bare code,true⟩ ↔
    Billing.classify true code none = .rejected := by
  simp only [Pass,safeRetry,response,control,Billing.classify,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  split <;> simp [Billing.mayRetry]

@[coder_level 1] theorem first_report (all : ∀ y ∈ pre, Pass y) (room : pre.length ≤ fuel)
    (code : Nat) (r : Receipt) (usable offered : Bool) :
    First fuel pre ⟨.report code r usable,offered⟩ := by
  exact ⟨all,room,.inr fun h => Bool.false_ne_true ((report_stops code r usable).symm.trans h.2)⟩

-- Every script either ends while still retrying or has a first stopping
-- occurrence. A bare rejection stops too if advice or fuel runs out.
@[coder_level 2] theorem split (fuel : Nat) (xs : List Packet) :
    ((∀ y ∈ xs, Pass y) ∧ xs.length ≤ fuel) ∨
    ∃ pre x tail, xs = pre ++ x :: tail ∧ First fuel pre x := by
  induction xs generalizing fuel with
  | nil => simp
  | cons x xs ih =>
    by_cases go : Pass x ∧ 0 < fuel
    · rcases ih (fuel-1) with ⟨all,room⟩ | ⟨pre,y,tail,rfl,all,room,halt⟩
      · left; exact ⟨by simpa [go.1] using all,by simp; omega⟩
      · right; refine ⟨x :: pre,y,tail,rfl,by simpa [go.1] using all,?_,?_⟩
        · simp; omega
        · rcases halt with eq | no
          · left; simp; omega
          · exact .inr no
    · right; refine ⟨[],x,xs,rfl,by simp,by simp,?_⟩
      by_cases h : 0 < fuel
      · exact .inr fun yes => go ⟨yes,h⟩
      · left; simp; omega

@[coder_level 2] theorem visits (stamp : Stamp) (n : Nat) (pre xs : List Packet)
    (all : ∀ y ∈ pre, Pass y) (room : pre.length ≤ fuel) :
    (SummaryAttempts.run stamp n fuel ((pre ++ xs).map response)).visits.length = pre.length +
      (SummaryAttempts.run stamp (n + pre.length) (fuel - pre.length) (xs.map response)).visits.length := by
  induction pre generalizing n fuel with
  | nil => simp
  | cons y pre ih =>
    obtain ⟨off,safe⟩ := all y (by simp)
    have left : 0 < fuel := by simp at room; omega
    have rest := ih (n+1) (fuel := fuel-1) (fun z mem => all z (by simp [mem])) (by simp at room; omega)
    simp only [List.cons_append,List.map_cons,SummaryAttempts.run,off,safe,left,decide_true,
      Bool.and_self,↓reduceIte,List.length_cons,rest]
    rw [show n + 1 + pre.length = n + (pre.length + 1) by omega,
      show fuel - 1 - pre.length = fuel - (pre.length + 1) by omega]
    omega

@[coder_level 2] theorem skip (stamp : Stamp) (all : ∀ y ∈ pre, Pass y)
    (room : pre.length ≤ fuel) (xs : List Packet) :
    (flight stamp fuel (pre ++ xs)).final =
      (SummaryAttempts.run stamp pre.length (fuel-pre.length) (xs.map response)).final := by
  have ok : ∀ r ∈ pre.map response, safeRetry r := by
    intro r mem; obtain ⟨y,m,rfl⟩ := List.mem_map.mp mem; exact all y m
  simpa [flight] using SummaryAttempts.after_retries stamp 0 fuel (pre.map response)
    (xs.map response) ok (by simpa using room)

@[coder_level 2] theorem pending (stamp : Stamp) (all : ∀ y ∈ xs, Pass y) (room : xs.length ≤ fuel) :
    (flight stamp fuel xs).final = none ∧ winner stamp fuel xs = none := by
  have eq : (flight stamp fuel xs).final = none := by
    simpa [SummaryAttempts.run] using skip stamp all room []
  exact ⟨eq,by simp [winner,eq]⟩

@[coder_level 2] theorem selected (stamp : Stamp) (first : First fuel pre x) (tail : List Packet) :
    let xs := pre ++ x :: tail
    let f := flight stamp fuel xs
    f.visits = (List.range' 0 (pre.length+1)).map (fun n => (stamp,n)) ∧
    f.final = some (control x.signal) ∧ winner stamp fuel xs = some x := by
  intro xs f
  obtain ⟨all,room,halt⟩ := first
  have off : (x.offered && Billing.mayRetry (control x.signal) && decide (fuel-pre.length > 0)) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
    rcases halt with eq | no
    · omega
    · exact no yes.1
  have stop : SummaryAttempts.run stamp pre.length (fuel-pre.length) ((x :: tail).map response) =
      ⟨[(stamp,pre.length)],some (control x.signal)⟩ := by
    rw [List.map_cons,SummaryAttempts.run]; simp [response,off]
  have length : f.visits.length = pre.length + 1 := by
    have len := visits stamp 0 pre (x :: tail) all room
    rw [Nat.zero_add,stop] at len; exact len
  have final : f.final = some (control x.signal) := by
    exact (skip stamp all room (x :: tail)).trans (congrArg SummaryAttempts.Flight.final stop)
  have ordered : SummaryAttempts.Ordered stamp 0 fuel f := SummaryAttempts.ordered ..
  refine ⟨ordered.2.trans (by rw [length]),final,?_⟩
  change f.final.bind (fun _ => xs[f.visits.length - 1]?) = some x
  rw [final,length]; simp [xs]

@[coder_level 2] theorem source (stamp : Stamp) : winner stamp fuel xs = some x ↔
    ∃ pre tail, xs = pre ++ x :: tail ∧ First fuel pre x := by
  constructor
  · intro h
    rcases split fuel xs with ⟨all,room⟩ | ⟨pre,y,tail,rfl,first⟩
    · rw [(pending stamp all room).2] at h; contradiction
    · obtain rfl := Option.some.inj (((selected stamp first tail).2.2).symm.trans h)
      exact ⟨_,_,rfl,first⟩
  · rintro ⟨pre,tail,rfl,first⟩; exact (selected stamp first tail).2.2

@[coder_level 2] theorem unique (stamp : Stamp) {pre' tail tail' : List Packet} {y : Packet}
    (a : First fuel pre x) (b : First fuel pre' y) (eq : pre ++ x :: tail = pre' ++ y :: tail') :
    pre = pre' ∧ x = y ∧ tail = tail' := by
  have length : pre.length = pre'.length := by
    have v := (selected stamp a tail).1
    rw [eq,(selected stamp b tail').1] at v
    simpa using congrArg List.length v.symm
  have e := List.append_inj eq length
  exact ⟨e.1,List.cons.inj e.2⟩

-- One saved submission and at most one callback, never one per attempt.
-- No run is authorized by a failed or busy submission.
@[coder_level 3] def inputs (s : State) (p : Intent) (fuel : Nat) (xs : List Packet) : List Input :=
  .submit p :: match select s (.submit p) with
    | .reserve q => ((winner q.stamp fuel xs).map fun x =>
        Input.callback q.stamp.id (answer x.signal)).toList
    | _ => []

variable {i : Nat} {s : State} {p : Intent}

@[coder_level 3] theorem denied (no : select s (.submit p) ≠ .reserve p)
    (fuel : Nat) (xs : List Packet) : inputs s p fuel xs = [.submit p] := by
  simp only [inputs,SummaryIntent.select] at *
  split <;> grind

-- Even a submission reusing the current ID cannot redirect the flight
-- into another pending reservation, or append an estimate event for it.
@[coder_level 3] theorem busy {q : Intent} (slot : s.pending = some q) (p : Intent)
    (fuel : Nat) (xs : List Packet) :
    let as := inputs s p fuel xs
    as = [.submit p] ∧ execute s as = s ∧ EstimatedTrail.trail s as = [] := by
  have no : select s (.submit p) ≠ .reserve p := by simp [SummaryIntent.select,slot]
  dsimp only
  rw [denied no]
  exact ⟨rfl,(SummaryIntent.frozen slot p []).1,by
    simp [EstimatedTrail.trail,SummaryIntent.trace,SummaryIntent.select,slot,SummaryIntent.Decision.blocks]⟩

@[coder_level 3] theorem reserved (hit : select s (.submit p) = .reserve p) :
    step s (.submit p) = {s with pending := some p} := by
  simp [step,hit,SummaryIntent.applyDecision,SummaryIntent.Decision.blocks,SummaryIntent.Decision.rows,
    SummaryIntent.Decision.slot]

@[coder_level 3] theorem outstanding (hit : select s (.submit p) = .reserve p)
    (all : ∀ y ∈ xs, Pass y) (room : xs.length ≤ fuel) :
    inputs s p fuel xs = [.submit p] ∧
    execute s (inputs s p fuel xs) = {s with pending := some p} ∧
    EstimatedTrail.trail s (inputs s p fuel xs) = [] := by
  have eq : inputs s p fuel xs = [.submit p] := by simp [inputs,hit,(pending p.stamp all room).2]
  rw [eq]; exact ⟨rfl,reserved hit,by simp [EstimatedTrail.trail,SummaryIntent.trace,hit,
    SummaryIntent.Decision.blocks]⟩

@[coder_level 3] theorem emitted (hit : select s (.submit p) = .reserve p)
    (first : First fuel pre x) (tail : List Packet) :
    inputs s p fuel (pre ++ x :: tail) = [.submit p,.callback p.stamp.id (answer x.signal)] := by
  simp [inputs,hit,(selected p.stamp first tail).2.2]

@[coder_level 3] theorem later (hit : select s (.submit p) = .reserve p)
    (first : First fuel pre x) (tail other : List Packet) :
    flight p.stamp fuel (pre ++ x :: tail) = flight p.stamp fuel (pre ++ x :: other) ∧
    inputs s p fuel (pre ++ x :: tail) = inputs s p fuel (pre ++ x :: other) := by
  obtain ⟨a,b,_⟩ := selected p.stamp first tail
  obtain ⟨c,d,_⟩ := selected p.stamp first other
  refine ⟨?_,(emitted hit first tail).trans (emitted hit first other).symm⟩
  exact (show ∀ f g : SummaryAttempts.Flight, f.visits = g.visits → f.final = g.final → f = g by
    rintro ⟨v,w⟩ ⟨v',w'⟩ rfl rfl; rfl) _ _ (a.trans c.symm) (b.trans d.symm)

-- The chosen result is closed against the original intent (not just an
-- equal prompt). A second callback cannot alter any later legal state.
@[coder_invariant, coder_level 3] def Closed (i : Nat) (s : State) (p : Intent)
    (as : List Input) (a : Result) : Prop :=
  let t := execute s as
  Legal s as ∧ Valid i t ∧ t.pending = none ∧
  t.closed = s.closed ++ [⟨p,a⟩] ∧ t.joint = SummaryCut.settle s.joint a ∧
  EstimatedTrail.trail s as = [.part p.request a] ∧
  ∀ bs, Legal t bs → ∀ b, step (execute t bs) (.callback p.stamp.id b) = execute t bs

@[coder_level 3] theorem close (ok : Valid i s) (hit : select s (.submit p) = .reserve p)
    (first : First fuel pre x) (tail : List Packet) :
    Closed i s p (inputs s p fuel (pre ++ x :: tail)) (answer x.signal) := by
  rw [emitted hit first tail]
  let a := answer x.signal
  let u := step s (.submit p)
  have valid : Valid i u := (SummaryIntent.one ok (.submit p) trivial).2.1
  have slot : u.pending = some p := by simp [u,reserved hit]
  have eq : step u (.callback p.stamp.id a) =
      ⟨SummaryCut.settle s.joint a,s.closed ++ [⟨p,a⟩],none⟩ := by
    rw [SummaryIntent.matched slot]; simp [u,reserved hit]
  have finish : select u (.callback p.stamp.id a) = .finish ⟨p,a⟩ false := by
    simp [SummaryIntent.select,slot]
  have path : Legal s [.submit p,.callback p.stamp.id a] := ⟨trivial,trivial,trivial⟩
  refine ⟨path,(SummaryIntent.history ok path).2.1,congrArg State.pending eq,
    congrArg State.closed eq,congrArg State.joint eq,?_,?_⟩
  · change EstimatedTrail.trail s [.submit p,.callback p.stamp.id a] = _
    unfold EstimatedTrail.trail
    rw [SummaryIntent.trace,SummaryIntent.trace,hit,finish]; rfl
  · intro bs legal b
    exact (SummaryIntent.duplicate valid slot a b (xs := bs) legal).2

-- Conversely a rich callback in this projection identifies an actual
-- report occurrence. Neither a bare failure nor a later success suffices.
@[coder_level 3] theorem origin {id : Nat} {r : Receipt} {usable : Bool} :
    inputs s p fuel xs = [.submit p,.callback id (.response r usable)] ↔
    select s (.submit p) = .reserve p ∧ id = p.stamp.id ∧
    ∃ pre code offered tail, xs = pre ++ ⟨.report code r usable,offered⟩ :: tail ∧
      (∀ y ∈ pre, Pass y) ∧ pre.length ≤ fuel := by
  constructor
  · intro obs
    by_cases hit : select s (.submit p) = .reserve p
    · rcases split fuel xs with ⟨all,room⟩ | ⟨pre,⟨sig,offered⟩,tail,rfl,first⟩
      · rw [(outstanding hit all room).1] at obs; cases obs
      · rw [emitted hit first tail] at obs
        have h := Input.callback.inj (List.cons.inj (List.cons.inj obs).2).1
        refine ⟨hit,h.1.symm,?_⟩
        have res : answer sig = .response r usable := h.2
        cases sig with
        | unsent => cases res
        | bare code => rw [answer] at res; split at res <;> contradiction
        | report code r' u =>
          obtain ⟨rfl,rfl⟩ := Result.response.inj res
          exact ⟨pre,code,offered,tail,rfl,first.1,first.2.1⟩
    · rw [denied hit] at obs; cases obs
  · rintro ⟨hit,rfl,pre,code,offered,tail,rfl,all,room⟩
    exact emitted hit (first_report all room code r usable offered) tail

open EstimatedTrail (trail scan gap Thread)
open SummaryIntent (charges)

@[coder_level 3] theorem unbilled (ok : Valid i s) (hit : select s (.submit p) = .reserve p)
    (first : First fuel pre x) (safe : Billing.mayRetry (control x.signal) = true)
    (tail : List Packet) (prior : Bool) :
    let as := inputs s p fuel (pre ++ x :: tail)
    let t := execute s as
    Closed i s p as (answer x.signal) ∧ t.joint = s.joint ∧ charges t.closed = charges s.closed ∧
    scan s.joint prior (trail s as) = prior := by
  intro as t
  have endRun := close ok hit first tail
  have book := endRun.2.2.2.1
  have eq := endRun.2.2.2.2.1
  have path := endRun.2.2.2.2.2.1
  have no : SummaryCut.debit (answer x.signal) = none := by
    rw [retry_iff] at safe; exact Option.isNone_iff_eq_none.mp safe
  refine ⟨endRun,?_,?_,?_⟩
  · simpa [SummaryCut.settle,no] using eq
  · unfold t as; rw [book]; simp [charges,List.filterMap_append,no]
  · unfold as; rw [path]; simp [scan,EstimatedTrail.carry,no]

-- A single rich report belongs to the original active goal. Carry the
-- full result (including text usability) and the exact charged receipt.
@[coder_invariant, coder_level 3] def Posted (i : Nat) (s : State) (p : Intent)
    (as : List Input) (r : Receipt) (usable : Bool) : Prop :=
  let t := execute s as
  Closed i s p as (.response r usable) ∧
  charges t.closed = charges s.closed ++ [(p.stamp.id,r)] ∧
  ((charges t.closed).map Prod.fst).Nodup ∧
  t.joint = SummaryCut.post s.joint r ∧
  Lifecycle.key t.joint.localState = Lifecycle.key s.joint.localState ∧
  t.joint.meter.bill = Accounting.record s.joint.meter.bill r.call ∧
  t.joint.meter.bill.calls = s.joint.meter.bill.calls + 1 ∧
  ∃ g, s.joint.localState.goal = some g ∧ g.status = .active ∧
    t.joint.localState.goal = some (Goal.settle g r.amount .progress)

@[coder_level 3] theorem posted (ok : Valid i s) (hit : select s (.submit p) = .reserve p)
    (all : ∀ y ∈ pre, Pass y) (room : pre.length ≤ fuel)
    (code : Nat) (r : Receipt) (usable offered : Bool) (tail : List Packet) :
    Posted i s p (inputs s p fuel (pre ++ ⟨.report code r usable,offered⟩ :: tail)) r usable := by
  have finish := close ok hit (first_report all room code r usable offered) tail
  have path := finish.1
  have book := finish.2.2.2.1
  have eq := finish.2.2.2.2.1
  have active := (SummarySequence.authorized (s := s.joint) (q := p.request)
    (a := .response r usable) ((SummaryIntent.reserve_iff ..).mp hit).2.1).2.1
  obtain ⟨g,goal,on⟩ : ∃ g, s.joint.localState.goal = some g ∧ g.status = .active := by
    cases h : s.joint.localState.goal <;> simp [Lifecycle.active,h] at active ⊢; exact active
  obtain ⟨bill,_,_,count,_⟩ := SummaryCut.ledger s.joint r
  refine ⟨finish,?_,(SummaryIntent.paid_order ok path).2.1,eq,?_⟩
  · rw [book]; simp [charges,List.filterMap_append,answer,SummaryCut.debit,SummaryIntent.Closure.id]
  · rw [eq]
    exact ⟨(SummaryCut.identity s.joint r).1,bill,count,g,goal,on,(SummaryCut.live_goal goal on r).1⟩

-- No externally selected callback, prior estimate at the submission,
-- or representation premise. The prefix may itself contain other flights.
@[coder_level 3] theorem joined {before : List Input} (ok : Valid i s) (legal : Legal s before)
    (hit : select (execute s before) (.submit p) = .reserve p)
    (all : ∀ y ∈ pre, Pass y) (room : pre.length ≤ fuel)
    (code : Nat) (r : Receipt) (usable offered : Bool) (tail : List Packet) (prior : Bool) :
    let u := execute s before
    let xs := pre ++ ⟨.report code r usable,offered⟩ :: tail
    let as := inputs u p fuel xs
    let seen := scan s.joint prior (trail s before)
    (flight p.stamp fuel xs).visits = (List.range' 0 (pre.length+1)).map (fun n => (p.stamp,n)) ∧
    Posted i u p as r usable ∧ Legal s (before ++ as) ∧
    execute s (before ++ as) = execute u as ∧
    Thread s.joint prior (trail s (before ++ as)) ∧
    trail s (before ++ as) = trail s before ++ [.part p.request (.response r usable)] ∧
    scan s.joint prior (trail s (before ++ as)) = (seen || gap r) := by
  intro u xs as seen
  have ready : Valid i u := (SummaryIntent.history ok legal).2.1
  have post : Posted i u p as r usable := posted ready hit all room code r usable offered tail
  have run := (SummaryIntent.split s before as).mpr ⟨legal,post.1.1⟩
  have seq : trail u as = [.part p.request (.response r usable)] := post.1.2.2.2.2.2.1
  have path := (EstimatedTrail.history ok run prior).2.1
  obtain ⟨eq,sub⟩ := EstimatedTrail.resume ok run prior
  refine ⟨(selected p.stamp (first_report all room code r usable offered) tail).1,
    post,run,by simp [execute,List.foldl_append,u],path,?_,?_⟩
  · have cat : trail s (before ++ as) = trail s before ++ trail u as := by
      simp only [trail,SummaryIntent.split_trace,List.flatMap_append,u]
    rw [cat,seq]
  · rw [eq,EstimatedTrail.exact_or sub (by rw [seq]; exact ⟨rfl,trivial⟩),seq]
    simp [EstimatedTrail.evidence,SummaryCut.debit,seen]

-- On the representable subdomain the same flight also agrees with the
-- old disk model. Derive its correspondence premise, never assume it.
-- This is a comparison, not an additional execution on the settled meter.
@[coder_level 3] theorem compatible {m : Compaction.Meter} (ok : Valid i s)
    (hit : select s (.submit p) = .reserve p) (link : SummaryCut.Linked m s.joint)
    (all : ∀ y ∈ pre, Pass y) (room : pre.length ≤ fuel)
    (code : Nat) (r : Receipt) (usable offered : Bool) (tail : List Packet)
    (price : r.charge.isSome) (reads : r.cacheMeasured)
    (cut : SummaryAttempts.Cut) (committed : cut ≠ .outstanding) :
    let x : Packet := ⟨.report code r usable,offered⟩
    let xs := pre ++ x :: tail
    let f := flight p.stamp fuel xs
    let t := execute s (inputs s p fuel xs)
    let d := SummaryAttempts.reopen (SummaryAttempts.interrupt (SummaryAttempts.reserve m p.stamp) f.final cut)
    SummaryAttempts.Accounted m p.stamp (control x.signal) d ∧ SummaryCut.Linked d.meter t.joint := by
  intro x xs f t d
  have last : f.final = some (control x.signal) :=
    (selected p.stamp (first_report all room code r usable offered) tail).2.1
  have eq : SummaryAttempts.durable cut f.final = control x.signal := by
    rw [last]; cases cut <;> first | rfl | contradiction
  have corresponds : SummaryCut.Represents (.response r usable) (SummaryAttempts.durable cut f.final) := by
    rw [eq]; exact (encodable code r usable).mpr ⟨price,reads⟩
  have checked := SummaryCut.attempts link p.stamp fuel (xs.map response) cut (.response r usable) corresponds
  have book : t.joint = SummaryCut.post s.joint r :=
    (posted ok hit all room code r usable offered tail).2.2.2.1
  rw [← eq,book]; exact checked.2

namespace Witness
open IntentReplay (request progress)
open SettledTurns (Segment Cut)

@[coder_level 1] def seed : State := {joint := AccountedGoal.start 17}
@[coder_level 1] def launch : Cut :=
  .command (.command (.replace ⟨9,17⟩ (some 300) .plain) {}) none

-- A real physical send and final post for each main segment. Estimates
-- here are untrusted snapshot fields, as in EstimatedTrail.segment.
@[coder_level 3] def turn (s : AccountedGoal.Joint) (used n : Nat) (last : Exchanges.Packet) : Segment :=
  let h := AccountedGoal.advance s ⟨none,.dispatch true⟩
  let u := Posting.beginTurn h ⟨9,.active,some 300,used,n⟩ false
  ⟨none,true,[(.ask true,.send (Physical.stamp u))],{u with phase := .owed},last⟩

@[coder_level 3] def main := turn (MultiWindow.execute seed.joint launch.actions) 0 1 ⟨progress,[]⟩
@[coder_level 1] def before : List Input := [.span [launch,.delivered main]]
@[coder_level 3] def owner := execute seed before

@[coder_level 3] theorem reached : Valid 17 seed ∧ Legal seed before ∧
    owner = IntentReplay.start true ∧ step owner (.submit request) = IntentReplay.held true ∧
    owner.joint.localState.goal = some ⟨9,.active,some 300,27,1⟩ ∧
    select owner (.submit request) = .reserve request ∧
    scan seed.joint false (trail seed before) = false := by
  have path : SettledTurns.Delivered (MultiWindow.execute seed.joint launch.actions) main
      ⟨9,.active,some 300,0,1⟩ := by
    refine ⟨rfl,rfl,⟨false,?_⟩,rfl,rfl⟩
    exact .cons (e := (Physical.Event.ask true,Physical.Effect.send (Physical.stamp main.waiting))) rfl .nil
  exact ⟨SummaryIntent.initial (MultiWindow.initial 17) rfl rfl,
    ⟨fun _ => ⟨trivial,⟨_,path⟩,trivial⟩,trivial⟩,rfl,rfl,rfl,rfl,rfl⟩

-- Supplied charges and quote in synthetic ledger units. Missing positive
-- reads and overlap cannot be encoded by Billing.reported, for different reasons.
@[coder_level 1] def sample (reads : Bool) : Receipt :=
  ⟨some ⟨200,0,10,0⟩,some 16,some 2,.complete,some 3,reads⟩
@[coder_level 1] def invalid : Receipt :=
  ⟨some ⟨200,191,10,0⟩,some 16,none,.complete,some 3,true⟩
@[coder_level 1] def retry : Packet := ⟨.bare 429,true⟩
@[coder_level 1] def script (r other : Receipt) : List Packet :=
  [retry,⟨.report 200 r true,true⟩,⟨.report 200 other true,true⟩]
@[coder_level 3] def block (r other : Receipt) := inputs owner request 3 (script r other)
@[coder_level 3] def word (r other : Receipt) := before ++ block r other
@[coder_level 3] def after (r other : Receipt) := execute seed (word r other)

@[coder_level 3] theorem mixed (r other : Receipt) :
    (flight request.stamp 3 (script r other)).visits = [(request.stamp,0),(request.stamp,1)] ∧
    Posted 17 owner request (block r other) r true ∧ Legal seed (word r other) ∧
    after r other = execute owner (block r other) ∧
    (after r other).joint = SummaryCut.post owner.joint r ∧
    charges (after r other).closed = [(request.stamp.id,r)] ∧
    (after r other).joint.meter.bill.calls = 2 ∧
    scan seed.joint false (trail seed (word r other)) = gap r := by
  obtain ⟨ok,path,_,_,_,hit,bit⟩ := reached
  have pass : ∀ y ∈ [retry], Pass y := by
    intro y mem; obtain rfl := List.mem_singleton.mp mem; exact (bare 429).mpr rfl
  obtain ⟨vis,post,legal,eq,_,_,est⟩ := joined ok path hit pass (fuel := 3) (by decide)
    200 r true true [⟨.report 200 other true,true⟩] false
  have endEq : after r other = execute owner (block r other) := eq
  have selected : Posted 17 owner request (block r other) r true := post
  rw [bit,Bool.false_or] at est
  exact ⟨vis,selected,legal,endEq,endEq ▸ selected.2.2.2.1,
    by rw [endEq]; exact selected.2.1,by rw [endEq]; exact selected.2.2.2.2.2.2.1,est⟩

@[coder_level 1] theorem overlap : invalid.sample = none ∧ invalid.amount = none ∧
    invalid.cacheMeasured = false ∧ gap invalid = true := by
  have miss : invalid.sample = none := by rfl
  have no : invalid.amount = none := by simp [Receipt.amount,miss]
  exact ⟨miss,no,by simp [Receipt.cacheMeasured,miss],by simp [gap,Physical.estimate,no]⟩

-- Swapping the two reports leaves even the complete retry-control word
-- unchanged. It cannot leave the actual receipt or the goal unchanged.
@[coder_level 3] theorem contrast :
    let a := sample false
    let b := invalid
    let good := after a b
    let bad := after b a
    (script a b).map response = (script b a).map response ∧
    (¬ ∃ o, SummaryCut.Represents (.response a true) o) ∧
    (¬ ∃ o, SummaryCut.Represents (.response b true) o) ∧
    a.sample.isSome ∧ a.cacheMeasured = false ∧ a.amount = some 216 ∧
    b.sample = none ∧ b.amount = none ∧
    charges good.closed = [(request.stamp.id,a)] ∧ charges bad.closed = [(request.stamp.id,b)] ∧
    good.joint.localState.goal = some ⟨9,.active,some 300,243,1⟩ ∧
    bad.joint.localState.goal = some ⟨9,.usageLimited,some 300,27,1⟩ ∧
    scan seed.joint false (trail seed (word a b)) = true ∧
    scan seed.joint false (trail seed (word b a)) = true ∧
    ∀ j, MultiWindow.admit bad.joint j = none := by
  intro a b good bad
  obtain ⟨_,_,_,_,g,gRows,_,gEst⟩ := mixed a b
  obtain ⟨_,_,_,_,h,bRows,_,bEst⟩ := mixed b a
  have goal := reached.2.2.2.2.1
  have live : good.joint.localState.goal = some ⟨9,.active,some 300,243,1⟩ :=
    (congrArg (fun j : AccountedGoal.Joint => j.localState.goal) g).trans
      (SummaryCut.live_goal goal rfl a).1
  have stop := (SummaryCut.live_goal goal rfl b).1
  rw [show b.amount = none from overlap.2.1] at stop
  have stopped : bad.joint.localState.goal = some ⟨9,.usageLimited,some 300,27,1⟩ :=
    (congrArg (fun j : AccountedGoal.Joint => j.localState.goal) h).trans stop
  have off : Lifecycle.active bad.joint.localState = false := by rw [Lifecycle.active,stopped]; rfl
  have no (r : Receipt) (gap : r.cacheMeasured = false) : ¬ ∃ o, SummaryCut.Represents (.response r true) o := by
    rw [SummaryCut.represents_iff]; exact fun h => Bool.false_ne_true (gap.symm.trans h.2)
  exact ⟨rfl,no a rfl,no b overlap.2.2.1,
    rfl,rfl,rfl,overlap.1,overlap.2.1,gRows,bRows,live,stopped,gEst,bEst.trans overlap.2.2.2,
    fun j => (MultiWindow.stopped off j).2⟩

-- Equal post-summary books for measured zero and omitted reads. The next
-- physical opener must still come from the selected rich evidence.
@[coder_level 3] def checkpoint := SummaryCut.post (IntentReplay.start true).joint (sample true)
@[coder_level 3] def finish := turn checkpoint 243 2
  ⟨⟨some ⟨30,0,0,0⟩,some 4,some 1,.progress,none,true⟩,[.update .complete]⟩

@[coder_level 3] theorem delivered :
    SettledTurns.Delivered checkpoint finish ⟨9,.active,some 300,243,2⟩ ∧
    (MultiWindow.step checkpoint (.turn finish.job)).localState.goal =
      some ⟨9,.complete,some 300,277,2⟩ := by
  refine ⟨⟨rfl,rfl,⟨false,?_⟩,rfl,rfl⟩,rfl⟩
  exact .cons (e := (Physical.Event.ask true,Physical.Effect.send (Physical.stamp finish.waiting))) rfl .nil

@[coder_level 3] theorem completed (reads : Bool) :
    let pre := word (sample reads) invalid
    let full := pre ++ [.span [.delivered finish]]
    (execute seed pre).joint = checkpoint ∧ Legal seed full ∧
    EstimatedTrail.Linked checkpoint finish (!reads) (!reads) ∧
    (execute seed full).joint.localState.goal = some ⟨9,.complete,some 300,277,2⟩ ∧
    scan seed.joint false (trail seed full) = (!reads) := by
  intro pre full
  obtain ⟨_,posted,legal,endEq,book,_,_,est⟩ := mixed (sample reads) invalid
  let s := execute seed pre
  let tail : List Input := [.span [.delivered finish]]
  have mid : s.joint = checkpoint := by
    change (after (sample reads) invalid).joint = _
    rw [book,reached.2.2.1]; cases reads <;> rfl
  have free : s.pending = none := (congrArg State.pending endEq).trans posted.1.2.2.1
  have more : Legal s tail := by
    refine ⟨fun _ => ?_,trivial⟩
    rw [mid]; exact ⟨⟨_,delivered.1⟩,trivial⟩
  have run : Legal seed (pre ++ tail) := (SummaryIntent.split ..).mpr ⟨legal,more⟩
  have chosen : select s (.span [.delivered finish]) = .span [.delivered finish] := by
    simp [SummaryIntent.select,free]
  have tr : trail s tail = [.owner (.delivered finish)] := by
    unfold trail tail; rw [SummaryIntent.trace,chosen]; rfl
  have last : (execute seed full).joint = MultiWindow.step checkpoint (.turn finish.job) := by
    change (execute seed (pre ++ tail)).joint = _
    rw [show execute seed (pre ++ tail) = execute s tail by simp [s,execute,List.foldl_append]]
    change (step s (.span [.delivered finish])).joint = _
    rw [step,chosen,← mid]; rfl
  have bit : scan seed.joint false (trail seed pre) = (!reads) :=
    est.trans (by cases reads <;> rfl)
  obtain ⟨eq,path⟩ := EstimatedTrail.resume reached.1 run false
  change Thread s.joint _ (trail s tail) at path
  rw [tr,mid,bit] at path
  have link := EstimatedTrail.opening (xs := []) (ys := []) (b := finish) path
  have measured : (Cut.delivered finish).billed.any gap = false := rfl
  simp only [scan,List.foldl_nil,measured,Bool.or_false] at link
  refine ⟨mid,run,link,(congrArg (fun j : AccountedGoal.Joint => j.localState.goal) last).trans delivered.2,?_⟩
  apply eq.trans
  change scan s.joint _ (trail s tail) = _
  rw [tr,bit]; simp [scan,EstimatedTrail.carry,measured]

end Witness
end Coder.System.SummarySignal
