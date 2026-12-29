import Coder.System.SummarySignal
import Coder.System.QuotedPart
import Coder.System.Basis

/-! A logical durable cut, not a wire format. Persist the accounted owner,
intent archive, outstanding reservation and estimate, not the old process,
tariff, physical logs or retry scripts. Reload through the real recovery input.
Future charges use a separately selected tariff; old rows are already settled. -/
namespace Coder.System.EstimateRestart
open SummaryIntent (State Input Intent Closure Valid Legal execute step select charges)
open EstimatedTrail (Event move scan trail gap evidence Same Thread)
open AccountedGoal (Joint)
open Basis (Tariff Usage)
open Session (Receipt)

@[coder_level 1] structure Disk where
  owner : Lifecycle.State
  meter : Lifetime.Meter
  closed : List Closure
  debt : Option Intent
  seen : Bool

@[coder_level 1] def Disk.read (d : Disk) : State := ⟨⟨d.owner,d.meter⟩,d.closed,d.debt⟩

@[coder_level 3] def save (s : State) (prior : Bool) (xs : List Input) : Disk :=
  let t := execute s xs
  ⟨t.joint.localState,t.joint.meter,t.closed,t.pending,scan s.joint prior (trail s xs)⟩

@[coder_level 1] structure Live where
  image : Disk
  current : Tariff

@[coder_level 3] def restore (d : Disk) (current : Tariff) : Live :=
  ⟨save d.read d.seen [.recover],current⟩

variable {i : Nat} {s : State} {xs ys : List Input} {d : Disk} {p : Intent}

@[coder_level 3] theorem checkpoint (ok : Valid i s) (run : Legal s xs) (prior : Bool) :
    let d := save s prior xs
    d.read = execute s xs ∧ Valid i d.read ∧ Thread s.joint prior (trail s xs) ∧
    (Same s.joint (trail s xs) → d.seen = (prior || ((trail s xs).flatMap evidence).any gap)) := by
  obtain ⟨_,path,law,_⟩ := EstimatedTrail.history ok run prior
  exact ⟨rfl,(SummaryIntent.history ok run).2.1,path,law⟩

@[coder_level 2] theorem read_save (s : State) (prior : Bool) (xs ys : List Input) :
    (save s prior (xs ++ ys)).read = execute (execute s xs) ys := by
  simp only [save,Disk.read,execute,List.foldl_append]

-- Equality of every saved field, not just equality of the final bit.
@[coder_level 3] theorem splice (ok : Valid i s) (run : Legal s xs)
    (more : Legal (execute s xs) ys) (prior : Bool) :
    let d := save s prior xs
    save d.read d.seen ys = save s prior (xs ++ ys) := by
  have legal := (SummaryIntent.split ..).mpr ⟨run,more⟩
  have eq := (EstimatedTrail.resume ok legal prior).1
  have last : execute s (xs ++ ys) = execute (execute s xs) ys := by
    simp only [execute,List.foldl_append]
  dsimp only [save,Disk.read]
  rw [eq,last]

@[coder_level 3] theorem restart (ok : Valid i s) (run : Legal s xs) (prior : Bool)
    (next : Tariff) (more : Legal (restore (save s prior xs) next).image.read ys) :
    let r := restore (save s prior xs) next
    r.current = next ∧ Legal s (xs ++ .recover :: ys) ∧
    save r.image.read r.image.seen ys = save s prior (xs ++ .recover :: ys) := by
  have res : Legal (execute s xs) [.recover] := ⟨trivial,trivial⟩
  have b := splice (checkpoint ok run prior).2.1 res more (save s prior xs).seen
  have tail : Legal (execute s xs) (.recover :: ys) := ⟨trivial,more⟩
  exact ⟨rfl,(SummaryIntent.split ..).mpr ⟨run,tail⟩,b.trans (splice ok run tail prior)⟩

-- All old closure rows (not merely their amounts) survive arbitrary legal
-- continuation, including further recoveries. Fold only the new receipts.
@[coder_level 3] theorem frozen (ok : Valid i d.read) (next : Tariff)
    (more : Legal (restore d next).image.read ys) :
    let t := save (restore d next).image.read (restore d next).image.seen ys
    let ds := SummaryIntent.trace d.read (.recover :: ys)
    let fresh := (ds.flatMap SummaryIntent.Decision.blocks).flatMap SummarySequence.Block.billed
    t.closed = d.closed ++ ds.flatMap SummaryIntent.Decision.rows ∧
    charges t.closed = charges d.closed ++ charges (ds.flatMap SummaryIntent.Decision.rows) ∧
    ((charges t.closed).map Prod.fst).Nodup ∧
    t.meter.bill = (fresh.map Receipt.call).foldl Accounting.record d.meter.bill ∧
    ∀ id ∈ d.closed.map Closure.id, ∀ a, step t.read (.callback id a) = t.read := by
  have run : Legal d.read (.recover :: ys) := ⟨trivial,more⟩
  obtain ⟨rows,uniq,_⟩ := SummaryIntent.paid_order ok run
  exact ⟨(SummaryIntent.history ok run).2.2.2.1,rows,uniq,
    (SummaryIntent.accounting ok run).1.2.2.1,fun id old a => (SummaryIntent.stale ok run id old a).2.1⟩

@[coder_level 3] theorem clean (ok : Valid i d.read) (free : d.debt = none) (next : Tariff) :
    let t := (restore d next).image
    Valid i t.read ∧ t.closed = d.closed ∧ t.debt = none ∧ t.meter = d.meter ∧
    t.seen = d.seen ∧ t.owner = {d.owner with goal := d.owner.goal.map Goal.reopen} := by
  have idle : d.read.pending = none := free
  obtain ⟨rows,empty,bill,park⟩ := SummaryIntent.no_debt idle
  refine ⟨(SummaryIntent.one ok .recover trivial).2.1,rows,empty,bill,?_,park.trans ?_⟩
  · change scan d.read.joint d.seen (trail d.read [.recover]) = d.seen
    have choice : select d.read .recover = .span [.command .reopen none] := by
      simp [SummaryIntent.select,idle]
    unfold trail; rw [SummaryIntent.trace,choice]; rfl
  · have idleOwner : d.owner.pending = false := ok.1.2
    simp [Lifecycle.park,Disk.read,idleOwner]

-- Pending debt is not a closed summary. Recovery settles uncertainty at
-- its old reservation before parking, without applying the new tariff.
@[coder_level 3] theorem owed (ok : Valid i d.read) (debt : d.debt = some p) (next : Tariff) :
    let t := (restore d next).image
    Valid i t.read ∧ t.closed = d.closed ++ [⟨p,.uncertain⟩] ∧ t.debt = none ∧
    t.meter.bill = Accounting.record d.meter.bill SummaryCut.absent.call ∧ t.seen = true := by
  have slot : d.read.pending = some p := debt
  obtain ⟨decision,_,eq⟩ := SummaryIntent.interrupted slot
  have live := (SummaryIntent.authorized ok slot).2.2.1
  refine ⟨(SummaryIntent.one ok .recover trivial).2.1,congrArg State.closed eq,
    congrArg State.pending eq,?_,?_⟩
  · change (step d.read .recover).joint.meter.bill = _
    rw [eq]; exact (SummaryCut.ledger d.read.joint SummaryCut.absent).1
  · change scan d.read.joint d.seen (trail d.read [.recover]) = true
    unfold trail; rw [SummaryIntent.trace,decision]
    change SummaryCut.estimated d.seen d.read.joint SummaryCut.absent = true
    simp [SummaryCut.estimated,live,show SummaryCut.absent.amount = none from rfl]

@[coder_level 3] theorem repeated (ok : Valid i d.read) (a b : Tariff) :
    let t := (restore d a).image
    (restore t b).image = t := by
  intro t
  have valid : Valid i t.read := (SummaryIntent.one ok .recover trivial).2.1
  have quiet : t.debt = none ∧ Lifecycle.active t.owner = false := by
    have stopped (l : Lifecycle.State) (free : l.pending = false) :
        Lifecycle.active (Lifecycle.park l false).2 = false := by
      cases goal : l.goal <;> simp [Lifecycle.active,Lifecycle.park,free,goal,Goal.no_unattended_restart]
    cases h : d.debt with
    | none =>
      have res := SummaryIntent.no_debt (s := d.read) h
      exact ⟨res.2.1,(congrArg Lifecycle.active res.2.2.2).trans (stopped _ ok.1.2)⟩
    | some q =>
      have eq := (SummaryIntent.interrupted (s := d.read) (p := q) h).2.2
      refine ⟨congrArg State.pending eq,?_⟩
      change Lifecycle.active (step d.read .recover).joint.localState = false
      rw [eq]; exact stopped (SummaryCut.post d.read.joint SummaryCut.absent).localState
        ((SummaryCut.identity ..).2.1.trans ok.1.2)
  obtain ⟨_,rows,free,bill,bit,state⟩ := clean valid quiet.1 b
  have same : t.owner.goal.map Goal.reopen = t.owner.goal := by
    have off := quiet.2
    cases h : t.owner.goal <;> simp [Lifecycle.active,h] at off ⊢
    simp [Goal.reopen,off]
  rw [same] at state
  let z := (restore t b).image
  change Disk.mk z.owner z.meter z.closed z.debt z.seen = t
  unfold z; rw [state,bill,rows,free,bit,← quiet.1]

-- Exact OR law after a change of process, including every later measured
-- physical segment or summary, without a new opening estimate premise.
@[coder_level 3] theorem measured (ok : Valid i d.read) (free : d.debt = none) (next : Tariff)
    (more : Legal (restore d next).image.read ys)
    (same : Same (restore d next).image.read.joint (trail (restore d next).image.read ys))
    (known : ∀ r ∈ (trail (restore d next).image.read ys).flatMap evidence,
      r.cacheMeasured = true ∧ r.amount.isSome = true) :
    let t := (restore d next).image
    (save t.read t.seen ys).seen = d.seen := by
  intro t
  obtain ⟨valid,_,_,_,bit,_⟩ := clean ok free next
  have law := (EstimatedTrail.history valid more t.seen).2.2.1 same
  have no : ((trail t.read ys).flatMap evidence).any gap = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨r,mem,miss⟩ := List.any_eq_true.mp yes
    obtain ⟨reads,amount⟩ := known r mem
    obtain ⟨n,eq⟩ := Option.isSome_iff_exists.mp amount
    simp [gap,Physical.estimate,reads,eq] at miss
  exact law.trans (by rw [no,Bool.or_false]; exact bit)

-- Clearing is deletion, not a reset on a surviving objective. Even if the
-- user later restores identical text, a new goal requires a committed launch.
@[coder_level 3] def Replaced (j : Joint) : Event → Prop
  | .owner (.command (.command (.replace text budget choice) x) cap) =>
    AccountedGoal.result j ⟨cap,.command (.replace text budget choice) x⟩ = .started
  | _ => False

@[coder_level 3] theorem empty (j : Joint) (e : Event) (gone : j.localState.goal = none)
    (no : ¬ Replaced j e) : (move j e).localState.goal = none := by
  cases e with
  | refused => exact gone
  | part q a =>
    have off : Lifecycle.active j.localState = false := by simp [Lifecycle.active,gone]
    simp only [move,SummaryCut.settle]; cases SummaryCut.debit a with
    | none => exact gone
    | some r => rw [(SummaryCut.inactive off r false).1]; exact gone
  | owner c =>
    cases c with
    | denied => exact gone
    | delivered b =>
      have off : Lifecycle.active j.localState = false := by simp [Lifecycle.active,gone]
      change (MultiWindow.step j (.turn b.job)).localState.goal = none
      rw [(MultiWindow.ignored (MultiWindow.stopped off b.job).2).1]; exact gone
    | ordinary cap r =>
      change (MultiWindow.step j (.ordinary cap r)).localState.goal = none
      rw [MultiWindow.step]; split <;> exact gone
    | command ctl cap =>
      change (AccountedGoal.advance j ⟨cap,MultiWindow.localEvent ctl⟩).localState.goal = none
      cases ctl with
      | command cmd x =>
        cases cmd <;> simp only [Replaced,AccountedGoal.result,AccountedGoal.advance,
          MultiWindow.localEvent,AccountedGoal.authorize,Lifecycle.next,Lifecycle.apply,
          Lifecycle.command,Lifecycle.inFlight,Lifecycle.store,Lifecycle.launch,gone] at no ⊢ <;> grind
      | _ => simp [MultiWindow.localEvent,AccountedGoal.advance,AccountedGoal.authorize,Lifecycle.next,
          Lifecycle.apply,Lifecycle.park,gone]; split <;> simp [gone]

@[coder_level 3] theorem deleted (j : Joint) (e : Event) (cut : EstimatedTrail.reset j e = true)
    (no : ¬ Replaced j e) : (move j e).localState.goal = none := by
  cases e with
  | owner c =>
    cases c with
    | command ctl cap =>
      have h := (EstimatedTrail.retirement j ctl cap).mp cut
      cases ctl with
      | command cmd x =>
        cases cmd with
        | clear =>
          change (AccountedGoal.advance j ⟨cap,.command .clear x⟩).localState.goal = none
          simp only [MultiWindow.localEvent,AccountedGoal.advance,AccountedGoal.result,
            AccountedGoal.authorize,Lifecycle.next,Lifecycle.apply,Lifecycle.command,
            Lifecycle.inFlight,Lifecycle.store] at h ⊢
          grind
        | replace => exact False.elim (no h)
        | _ => exact False.elim h
      | _ => exact False.elim h
    | _ => cases cut
  | _ => cases cut

@[coder_level 3] theorem loss (j : Joint) (prior : Bool) (es : List Event)
    (was : prior = true ∨ j.localState.goal = none)
    (present : (es.foldl move j).localState.goal.isSome) (lost : scan j prior es = false) :
    ∃ pre e tail, es = pre ++ e :: tail ∧ Replaced (pre.foldl move j) e := by
  induction es generalizing j prior with
  | nil => rcases was with h | h <;> simp [scan,h] at lost present
  | cons e es ih =>
    by_cases hit : Replaced j e
    · exact ⟨[],e,es,rfl,hit⟩
    have keep : EstimatedTrail.carry j prior e = true ∨ (move j e).localState.goal = none := by
      rcases was with rfl | gone
      · cases cut : EstimatedTrail.reset j e with
        | true => exact .inr (deleted j e cut hit)
        | false =>
          left
          cases e with
          | part q a => cases h : SummaryCut.debit a <;> simp [EstimatedTrail.carry,h,SummaryCut.estimated]
          | owner c => cases c <;> simp [EstimatedTrail.carry,cut]
          | refused => rfl
      · exact .inr (empty j e gone hit)
    obtain ⟨pre,f,tail,word,paid⟩ := ih _ _ keep present lost
    exact ⟨e :: pre,f,tail,by rw [word]; rfl,paid⟩

@[coder_level 3] theorem only_replace (ok : Valid i d.read) (next : Tariff)
    (more : Legal (restore d next).image.read ys) (old : d.seen = true)
    (present : (execute (restore d next).image.read ys).joint.localState.goal.isSome)
    (lost : (save (restore d next).image.read (restore d next).image.seen ys).seen = false) :
    ∃ pre e tail, trail d.read (.recover :: ys) = pre ++ e :: tail ∧
      Replaced (pre.foldl move d.read.joint) e := by
  have run : Legal d.read (.recover :: ys) := ⟨trivial,more⟩
  have law := (EstimatedTrail.history ok run d.seen).1
  have split := (EstimatedTrail.resume ok (as := [.recover]) (bs := ys) run d.seen).1
  apply loss d.read.joint d.seen _ (.inl old)
  · rw [← law]; exact present
  · exact split.trans lost

@[coder_level 3] theorem replacement (j : Joint) (e : Event) (hit : Replaced j e)
    (prior : Bool) : EstimatedTrail.carry j prior e = false := by
  cases e with
  | owner c =>
    cases c with
    | command ctl cap =>
      have cut : EstimatedTrail.reset j (.owner (.command ctl cap)) = true := by
        apply (EstimatedTrail.retirement j ctl cap).mpr
        cases ctl with
        | command cmd x => cases cmd <;> first | exact hit | cases hit
        | _ => exact hit
      simp [EstimatedTrail.carry,cut]
    | _ => cases hit
  | _ => cases hit

-- The tariff at the original submission selects the summary receipt once.
-- Its full normalized result is retained, not a recipe for billing on open.
@[coder_invariant, coder_level 3] def Sealed (i : Nat) (d : Disk) (s : State)
    (p : Intent) (r : Receipt) (usable seen : Bool) : Prop :=
  Valid i d.read ∧ d.debt = none ∧ d.seen = (seen || gap r) ∧
  d.read.joint = SummaryCut.post s.joint r ∧
  d.closed = s.closed ++ [⟨p,.response r usable⟩] ∧
  charges d.closed = charges s.closed ++ [(p.stamp.id,r)] ∧
  d.meter.bill = Accounting.record s.joint.meter.bill r.call

@[coder_level 3] theorem archive {pre : List SummarySignal.Packet} {fuel : Nat}
    (ok : Valid i s) (run : Legal s xs) (hit : select (execute s xs) (.submit p) = .reserve p)
    (pass : ∀ y ∈ pre, SummarySignal.Pass y) (room : pre.length ≤ fuel)
    (code : Nat) (r : Receipt) (usable offered : Bool) (tail : List SummarySignal.Packet) (prior : Bool) :
    let u := execute s xs
    let as := SummarySignal.inputs u p fuel (pre ++ ⟨.report code r usable,offered⟩ :: tail)
    Legal s (xs ++ as) ∧ Sealed i (save s prior (xs ++ as)) u p r usable
      (scan s.joint prior (trail s xs)) := by
  intro u as
  obtain ⟨_,post,legal,eq,_,_,est⟩ := SummarySignal.joined ok run hit pass room code r usable offered tail prior
  have final : execute s (xs ++ as) = execute u as := eq
  have cert : SummarySignal.Posted i u p as r usable := post
  refine ⟨legal,(SummaryIntent.history ok legal).2.1,?_,est,?_,?_,?_,?_⟩
  · exact (congrArg State.pending final).trans cert.1.2.2.1
  · exact (congrArg State.joint final).trans cert.2.2.2.1
  · exact (congrArg State.closed final).trans cert.1.2.2.2.1
  · exact (congrArg (fun z => charges z.closed) final).trans cert.2.1
  · exact (congrArg (fun z => z.joint.meter.bill) final).trans cert.2.2.2.2.2.1

@[coder_level 3] theorem locked {r : Receipt} {usable seen : Bool}
    (closed : Sealed i d s p r usable seen) (next : Tariff)
    (more : Legal (restore d next).image.read ys) :
    let a := (restore d next).image
    let t := save a.read a.seen ys
    let ds := SummaryIntent.trace a.read ys
    let fresh := (ds.flatMap SummaryIntent.Decision.blocks).flatMap SummarySequence.Block.billed
    a.seen = (seen || gap r) ∧ a.meter.bill = Accounting.record s.joint.meter.bill r.call ∧
    charges t.closed = charges s.closed ++ [(p.stamp.id,r)] ++ charges (ds.flatMap SummaryIntent.Decision.rows) ∧
    ((charges t.closed).map Prod.fst).Nodup ∧
    t.meter.bill = (fresh.map Receipt.call).foldl Accounting.record (Accounting.record s.joint.meter.bill r.call) ∧
    ∀ b, step t.read (.callback p.stamp.id b) = t.read := by
  intro a t ds fresh
  obtain ⟨ok,free,est,_,archive,rows,bill⟩ := closed
  obtain ⟨valid,same,_,meter,bit,_⟩ := clean ok free next
  have old : p.stamp.id ∈ d.closed.map Closure.id := by rw [archive]; simp [Closure.id]
  have before : a.meter.bill = Accounting.record s.joint.meter.bill r.call :=
    (congrArg Lifetime.Meter.bill meter).trans bill
  obtain ⟨eq,ids,_⟩ := SummaryIntent.paid_order valid more
  refine ⟨bit.trans est,before,?_,ids,?_,(frozen ok next more).2.2.2.2 _ old⟩
  · exact eq.trans (by rw [show a.read.closed = d.closed from same,rows])
  · exact (SummaryIntent.accounting valid more).1.2.2.1.trans (by rw [← before]; rfl)

@[coder_level 1] def wake : Input := .span [.command (.command .resume {}) none]
@[coder_level 3] def resumed (l : Live) : Disk := save l.image.read l.image.seen [wake]

variable {g : Goal.State}

-- Active and valid at checkpoint implies room. Reopen parks; a separate
-- explicit no-cap resume advances the run but not the objective revision.
@[coder_level 3] theorem relaunch (ok : Valid i d.read) (free : d.debt = none)
    (goal : d.owner.goal = some g) (on : g.status = .active) (next : Tariff) :
    let l := restore d next
    let t := resumed l
    Valid i t.read ∧ t.debt = none ∧ t.closed = d.closed ∧ t.meter = d.meter ∧
    t.seen = d.seen ∧ t.owner = {d.owner with
      run := d.owner.run + 1, issued := 0, goal := some {g with turn := 1}} := by
  intro l t
  obtain ⟨valid,rows,emptySlot,meter,bit,park⟩ := clean ok free next
  have old : l.image.read.joint.localState = {d.owner with goal := some {g with status := .paused}} := by
    rw [show l.image.read.joint.localState = _ from park,goal]; simp [Goal.reopen,on]
  have slot : l.image.read.pending = none := emptySlot
  have choose : select l.image.read wake = .span [.command (.command .resume {}) none] := by
    simp [wake,SummaryIntent.select,slot]
  have legal : Legal l.image.read [wake] := ⟨fun _ => ⟨trivial,trivial⟩,trivial⟩
  have room : Lifecycle.room g := ((ok.1.1.1.2.2 g goal).2 on).2.2
  have prev : l.image.read.joint.localState.goal = some {g with status := .paused} := by rw [old]
  have start := Lifecycle.restart valid.1.2 prev {}
  have yes := start.1.mpr ⟨rfl,by simp,by simp,room,rfl⟩
  have eq := start.2 yes
  have res : step l.image.read wake =
      ⟨⟨(Lifecycle.command l.image.read.joint.localState .resume {}).2,l.image.meter⟩,
        l.image.closed,none⟩ := by
    rw [step,choose]
    simp only [SummaryIntent.applyDecision,SummaryIntent.Decision.blocks,SummaryIntent.Decision.rows,
      SummaryIntent.Decision.slot,slot,List.append_nil]
    rfl
  have seen : t.seen = l.image.seen := by
    change scan l.image.read.joint l.image.seen (trail l.image.read [wake]) = _
    unfold trail; rw [SummaryIntent.trace,choose]; rfl
  refine ⟨(SummaryIntent.history valid legal).2.1,congrArg State.pending res,
    (congrArg State.closed res).trans rows,(congrArg (fun z => z.joint.meter) res).trans meter,
    seen.trans bit,?_⟩
  change (step l.image.read wake).joint.localState = _
  rw [res]; dsimp only; rw [eq,old]; simp [on]

open SettledTurns (Segment Cut)

-- The new model is used for this send only. The opening bit comes from
-- disk, not a supplied segment witness. Completion still loses to limits.
@[coder_level 3] def turn (a : Disk) (g : Goal.State) (r : Receipt) : Segment :=
  let h := AccountedGoal.advance a.read.joint ⟨none,.dispatch true⟩
  let u := Posting.beginTurn h {g with turn := 1} a.seen
  ⟨none,true,[(.ask true,.send (Physical.stamp u))],{u with phase := .owed},⟨r,[.update .complete]⟩⟩

@[coder_level 3] theorem delivery (ok : Valid i d.read)
    (goal : d.owner.goal = some {g with turn := 1}) (on : g.status = .active)
    (start : d.owner.issued = 0) (r : Receipt) :
    SettledTurns.Delivered d.read.joint (turn d g r) {g with turn := 1} := by
  have free : d.owner.pending = false := ok.1.2
  let h := AccountedGoal.advance d.read.joint ⟨none,.dispatch true⟩
  let u := Posting.beginTurn h {g with turn := 1} d.seen
  have allow : AccountedGoal.allowed d.meter none = true := rfl
  have done := (GoalBatch.stop_closes {g with turn := 1} r.amount false {} .complete rfl rfl).2
  refine ⟨?_,?_,⟨d.seen,?_⟩,rfl,?_⟩
  · change AccountedGoal.result d.read.joint ⟨none,.dispatch true⟩ = .sent
    simp [AccountedGoal.result,AccountedGoal.authorize,Lifecycle.apply,Lifecycle.send,Disk.read,
      free,goal,on,allow]
  · change h.localState.goal = _
    simp [h,AccountedGoal.advance,AccountedGoal.authorize,Lifecycle.next,Lifecycle.apply,Lifecycle.send,
      Disk.read,free,goal,on,allow,start]
  · have send : Physical.perform none u (.ask true) = (.send (Physical.stamp u),{u with phase := .owed}) := by
      have gate : AccountedGoal.allowed h.meter none = true := rfl
      simp [Physical.perform,Physical.admit,u,Posting.beginTurn,on,gate]
    exact .cons (e := (Physical.Event.ask true,Physical.Effect.send (Physical.stamp u))) send .nil
  · have closed : (Exchanges.pay (turn d g r).waiting.data (turn d g r).last).goal.status ≠ .active := done
    simp [Physical.record,closed]

-- The restored process needs no original goal, bit, or caller-supplied
-- tariff argument to finish. Never propose the send after a failed resume.
@[coder_level 3] def finish (l : Live) (u : Usage) : Disk :=
  let a := resumed l
  match a.owner.goal with
  | none => a
  | some g => if g.status = .active then
      let b := turn a g (Basis.receipt l.current u)
      save a.read a.seen [.span [.delivered b]]
    else a

@[coder_level 1] theorem measured_call (t : Tariff) (u : Usage) (known : u.reads.isSome)
    (good : Basis.Usable u) : (Basis.receipt t u).cacheMeasured ∧ (Basis.receipt t u).amount.isSome := by
  obtain ⟨_,reads,counted,_⟩ := Basis.partition t u good
  exact ⟨by simp [reads,known],counted⟩

@[coder_level 3] theorem follow (ok : Valid i d.read) (free : d.debt = none)
    (goal : d.owner.goal = some g) (on : g.status = .active)
    (next : Tariff) (u : Usage) (known : u.reads.isSome) (good : Basis.Usable u) :
    let l := restore d next
    let a := resumed l
    let r := Basis.receipt next u
    let b := turn a g r
    let t := finish l u
    Valid i t.read ∧ t.debt = none ∧ t.closed = d.closed ∧
    EstimatedTrail.Linked a.read.joint b d.seen d.seen ∧ t.seen = d.seen ∧
    t.owner.goal = some (Goal.settle {g with turn := 1} r.amount .complete) ∧
    t.meter.bill = Accounting.record d.meter.bill r.call ∧
    Legal d.read [.recover,wake,.span [.delivered b]] ∧
    save d.read d.seen [.recover,wake,.span [.delivered b]] = t := by
  intro l a r b t
  obtain ⟨valid,slot,rows,bill,bit,state⟩ := relaunch ok free goal on next
  have first : a.owner.issued = 0 := by rw [show a.owner = _ from state]
  have current : a.owner.goal = some {g with turn := 1} := by rw [show a.owner = _ from state]
  have path := delivery valid current on first r
  let tail : List Input := [.span [.delivered b]]
  have made : t = save a.read a.seen tail := by
    unfold t finish; dsimp only
    rw [show (resumed l).owner.goal = _ from current]
    dsimp only; rw [ite_eq_left on]; rfl
  rw [made]
  have legal : Legal a.read tail := ⟨fun _ => ⟨⟨_,path⟩,trivial⟩,trivial⟩
  have choice : select a.read (.span [.delivered b]) = .span [.delivered b] := by
    simp [SummaryIntent.select,show a.read.pending = none from slot]
  have tr : trail a.read tail = [.owner (.delivered b)] := by
    unfold trail tail; rw [SummaryIntent.trace,choice]; rfl
  have endEq : execute a.read tail = ⟨MultiWindow.step a.read.joint (.turn b.job),a.closed,none⟩ := by
    change step a.read (.span [.delivered b]) = _
    rw [step,choice]
    simp only [SummaryIntent.applyDecision,SummaryIntent.Decision.blocks,SummaryIntent.Decision.rows,
      SummaryIntent.Decision.slot,List.append_nil,show a.read.pending = none from slot]
    rfl
  obtain ⟨_,thread,_,_,_⟩ := EstimatedTrail.history valid legal a.seen
  rw [tr] at thread
  have paid : (Cut.delivered b).billed = [r] := rfl
  have meas : ∀ c ∈ (Cut.delivered b).billed, c.cacheMeasured = true ∧ c.amount.isSome = true := by
    rw [paid]; intro c mem; obtain rfl := List.mem_singleton.mp mem
    exact measured_call next u known good
  obtain ⟨link,est⟩ := EstimatedTrail.measured (xs := []) thread meas
  obtain ⟨hit,final,_,_⟩ := SettledTurns.project_turn valid.1 path
  have ledger := (MultiWindow.paid valid.1 hit).2.2.2.2.2.1
  have result : (save a.read a.seen tail).owner.goal = some (Goal.settle {g with turn := 1} r.amount .complete) :=
    (congrArg (fun z => z.joint.localState.goal) endEq).trans final
  refine ⟨(SummaryIntent.history valid legal).2.1,congrArg State.pending endEq,
    (congrArg State.closed endEq).trans rows,?_,?_,result,?_,?_⟩
  · rw [← show a.seen = d.seen from bit]; exact link
  · change scan a.read.joint a.seen (trail a.read tail) = _
    rw [tr]; exact est.trans bit
  · have eq : (save a.read a.seen tail).meter.bill = Accounting.record a.meter.bill r.call :=
      (congrArg (fun z => z.joint.meter.bill) endEq).trans ledger
    rw [eq,show a.meter = _ from bill]
  · have after : Valid i l.image.read := (clean ok free next).1
    have waking : Legal l.image.read [wake] := ⟨fun _ => ⟨trivial,trivial⟩,trivial⟩
    have raw : Legal l.image.read (wake :: tail) := (SummaryIntent.split _ [wake] tail).mpr ⟨waking,legal⟩
    have cut := splice (s := l.image.read) after waking (ys := tail) legal l.image.seen
    exact ⟨⟨trivial,raw⟩,((splice (xs := [.recover]) ok ⟨trivial,trivial⟩
      (ys := wake :: tail) raw d.seen).symm.trans cut.symm)⟩

-- A price-producing adapter is not part of the checkpoint. q contains
-- the originally selected nonfallback summary tier. The second producer
-- takes only the new usage and the rate selected on restore.
@[coder_level 3] theorem joined {pre : List SummarySignal.Packet} {fuel : Nat}
    (ok : Valid i s) (run : Legal s xs) (hit : select (execute s xs) (.submit p) = .reserve p)
    (pass : ∀ y ∈ pre, SummarySignal.Pass y) (room : pre.length ≤ fuel)
    (q : ProviderCache.Request) (quote code : Nat) (usable offered : Bool)
    (tail : List SummarySignal.Packet) (prior : Bool)
    (next : Tariff) (u : Usage) (known : u.reads.isSome) (good : Basis.Usable u) :
    let r := QuotedPart.receipt q quote
    let v := execute s xs
    let as := SummarySignal.inputs v p fuel (pre ++ ⟨.report code r usable,offered⟩ :: tail)
    let d := save s prior (xs ++ as)
    let seen := scan s.joint prior (trail s xs)
    let l := restore d next
    Legal s (xs ++ as) ∧ Sealed i d v p r usable seen ∧
    l.image.seen = (seen || gap r) ∧ l.image.meter.bill = Accounting.record v.joint.meter.bill r.call ∧
    ∃ g, v.joint.localState.goal = some g ∧ g.status = .active ∧
      let h := Goal.settle g r.amount .progress
      d.owner.goal = some h ∧ (h.status = .active →
        let fresh := Basis.receipt next u
        let b := turn (resumed l) h fresh
        let suffix := [Input.recover,wake,.span [.delivered b]]
        let t := finish l u
        Legal s (xs ++ as ++ suffix) ∧ t = save s prior (xs ++ as ++ suffix) ∧
        charges t.closed = charges v.closed ++ [(p.stamp.id,r)] ∧
        t.meter.bill = Accounting.record (Accounting.record v.joint.meter.bill r.call) fresh.call ∧
        t.seen = (seen || gap r) ∧
        t.owner.goal = some (Goal.settle {h with turn := 1} fresh.amount .complete)) := by
  intro r v as d seen l
  obtain ⟨legal,cert⟩ := archive ok run hit pass room code r usable offered tail prior
  have closed : Sealed i d v p r usable seen := cert
  have val := closed.1
  have free := closed.2.1
  have bit := closed.2.2.1
  have bill := closed.2.2.2.2.2.2
  obtain ⟨_,_,_,meter,est,_⟩ := clean val free next
  have live := (SummarySequence.authorized (s := v.joint) (q := p.request)
    (a := .response r usable) ((SummaryIntent.reserve_iff ..).mp hit).2.1).2.1
  obtain ⟨g,goal,on⟩ : ∃ g, v.joint.localState.goal = some g ∧ g.status = .active := by
    cases h : v.joint.localState.goal <;> simp [Lifecycle.active,h] at live ⊢; exact live
  have installed : d.owner.goal = some (Goal.settle g r.amount .progress) :=
    (congrArg (fun j => j.localState.goal) closed.2.2.2.1).trans (SummaryCut.live_goal goal on r).1
  refine ⟨legal,closed,est.trans bit,(congrArg Lifetime.Meter.bill meter).trans bill,g,goal,on,
    installed,?_⟩
  intro active fresh b suffix t
  obtain ⟨_,_,rows,_,kept,last,ledger,path,eq⟩ := follow val free installed active next u known good
  have legal' : Legal (execute s (xs ++ as)) suffix := path
  exact ⟨(SummaryIntent.split ..).mpr ⟨legal,legal'⟩,eq.symm.trans (splice ok legal legal' prior),
    (congrArg charges rows).trans closed.2.2.2.2.2.1,
    ledger.trans (congrArg (fun z => Accounting.record z fresh.call) bill),kept.trans bit,last⟩

namespace Witness
open Basis.Demo (temporary localRate)
open SummarySignal.Witness (seed before owner reached word invalid retry)
open IntentReplay (request)

-- Reuse both existing tariffs. The supplied quote coincides with the
-- old measured-zero charge, not the new one. Same ledger, different bit.
@[coder_level 1] def detail (reads : Bool) : Usage :=
  ⟨200,if reads then some 0 else none,10,0,16,none⟩
@[coder_level 1] def part (reads : Bool) :=
  QuotedPart.receipt (Basis.request temporary (detail reads)) 2500
@[coder_level 1] def fresh : Usage := ⟨30,some 0,0,0,4,none⟩
@[coder_level 1] def current : Goal.State := ⟨9,.active,some 300,243,1⟩
@[coder_level 3] def saved (reads : Bool) := save seed false (word (part reads) invalid)
@[coder_level 3] def done (reads : Bool) := finish (restore (saved reads) localRate) fresh

@[coder_level 3] theorem tariffs :
    let a := Basis.request temporary (detail true)
    let b := Basis.request localRate (detail true)
    let c := Basis.request localRate fresh
    temporary.model ≠ localRate.model ∧ temporary.rates ≠ localRate.rates ∧
    ProviderCache.charge a ≠ ProviderCache.charge b ∧
    (part true).charge ≠ (QuotedPart.receipt b 2500).charge ∧
    (part true).call = (part false).call ∧ gap (part true) = false ∧ gap (part false) = true ∧
    (Basis.receipt localRate fresh).call.charge = (ProviderCache.charge c).map (· * 1000) ∧
    (Basis.receipt localRate fresh).call.charge ≠ (Basis.receipt temporary fresh).call.charge := by
  intro a b c
  have first := (QuotedPart.measured (q := a) 2500 rfl rfl).2.2
  have second := (QuotedPart.measured (q := b) 2500 rfl rfl).2.2
  have third := Basis.measured localRate fresh (n := 0) rfl rfl
  have fourth := Basis.measured temporary fresh (n := 0) rfl rfl
  obtain ⟨_,_,different,rates,_⟩ := Basis.Demo.producer
  have old : ProviderCache.charge a = some 2500 := by unfold a; decide
  have new : ProviderCache.charge b = some 948 := by unfold b; decide
  have miss := QuotedPart.missing (q := Basis.request temporary (detail false)) 2500 rfl (by decide)
  refine ⟨different,rates,by rw [old,new]; decide,?_,rfl,rfl,miss.2.2.2,?_,?_⟩
  · change (QuotedPart.receipt a 2500).charge ≠ _
    rw [first,second,old,new]; decide
  · rw [third]; rfl
  · rw [third,fourth]; decide

-- Reach from initialization through the actual physical progress turn,
-- the bare 429, the chosen summary and an ignored later invalid report.
@[coder_level 3] theorem captured (reads : Bool) :
    Legal seed (word (part reads) invalid) ∧
    Sealed 17 (saved reads) owner request (part reads) true false ∧
    (saved reads).owner.goal = some current ∧ (saved reads).seen = (!reads) ∧
    (saved reads).meter.bill.calls = 2 := by
  obtain ⟨ok,path,_,_,goal,hit,initial⟩ := reached
  have pass : ∀ x ∈ [retry], SummarySignal.Pass x := by
    intro x mem; obtain rfl := List.mem_singleton.mp mem; exact (SummarySignal.bare 429).mpr rfl
  obtain ⟨legal,cert⟩ := archive ok path hit pass (fuel := 3) (by decide) 200 (part reads) true true
    [⟨.report 200 invalid true,true⟩] false
  rw [initial] at cert
  have kept : Sealed 17 (saved reads) owner request (part reads) true false := cert
  have amount : (part reads).amount = some 216 := by cases reads <;> rfl
  have active := (SummaryCut.live_goal goal rfl (part reads)).1
  rw [amount] at active
  have different : gap (part reads) = (!reads) := by cases reads <;> rfl
  refine ⟨legal,kept,(congrArg (fun j => j.localState.goal) kept.2.2.2.1).trans active,
    kept.2.2.1.trans (by rw [different,Bool.false_or]),?_⟩
  exact (congrArg Accounting.Ledger.calls kept.2.2.2.2.2.2).trans rfl

@[coder_level 3] theorem completed (reads : Bool) :
    let d := saved reads
    let l := restore d localRate
    let t := done reads
    l.image.owner.goal = some {current with status := .paused} ∧ l.image.seen = (!reads) ∧
    t.owner.goal = some ⟨9,.complete,some 300,277,1⟩ ∧ t.seen = (!reads) ∧
    charges t.closed = [(request.stamp.id,part reads)] ∧
    t.meter.bill = Accounting.record d.meter.bill (Basis.receipt localRate fresh).call ∧
    t.meter.bill.calls = 3 ∧ (restore t temporary).image.seen = (!reads) := by
  intro d l t
  obtain ⟨_,closed,goal,bit,n⟩ := captured reads
  obtain ⟨_,_,_,_,stored,park⟩ := clean closed.1 closed.2.1 localRate
  obtain ⟨valid,free,rows,_,kept,last,bill,_⟩ :=
    follow closed.1 closed.2.1 goal rfl localRate fresh rfl (by unfold Basis.Usable Pricing.Valid; decide)
  have parked : l.image.owner.goal = some {current with status := .paused} := by
    rw [show l.image.owner = _ from park]; dsimp only; rw [goal]; rfl
  have price : t.meter.bill = Accounting.record d.meter.bill (Basis.receipt localRate fresh).call := bill
  have exactRows : t.closed = d.closed := rows
  refine ⟨parked,stored.trans bit,last,kept.trans bit,?_,price,?_,
    (clean valid free temporary).2.2.2.2.1.trans (kept.trans bit)⟩
  · rw [exactRows]; exact closed.2.2.2.2.2.1
  · rw [price]; exact congrArg (· + 1) n

@[coder_level 3] theorem contrast :
    (saved true).read.joint = (saved false).read.joint ∧
    (done true).meter.bill = (done false).meter.bill ∧
    (done true).owner.goal = (done false).owner.goal ∧
    (done true).seen = false ∧ (done false).seen = true ∧
    ¬ ∃ f : Joint → Bool, ∀ reads, f (saved reads).read.joint = (done reads).seen := by
  have call := tariffs.2.2.2.2.1
  have units : (part true).amount = (part false).amount := rfl
  have same : SummaryCut.post owner.joint (part true) = SummaryCut.post owner.joint (part false) := by
    simp only [SummaryCut.post,Lifetime.step,call,units]
  have book := (captured true).2.1.2.2.2.1.trans (same.trans (captured false).2.1.2.2.2.1.symm)
  have eq : (saved true).meter.bill = (saved false).meter.bill := congrArg (fun j => j.meter.bill) book
  obtain ⟨_,_,live,a,_,x,_⟩ := completed true
  obtain ⟨_,_,alsoLive,b,_,y,_⟩ := completed false
  have bills : (done true).meter.bill = (done false).meter.bill :=
    x.trans ((congrArg (fun z => Accounting.record z (Basis.receipt localRate fresh).call) eq).trans y.symm)
  refine ⟨book,bills,live.trans alsoLive.symm,a,b,?_⟩
  rintro ⟨f,h⟩
  exact Bool.false_ne_true (((h true).trans a).symm.trans ((congrArg f book).trans ((h false).trans b)))

-- Stronger erasure control. Move the evidence gap into the first physical
-- turn, then close exactly the SAME priced summary. Even the full closure
-- archive plus the accounted owner cannot reconstruct the saved bit.
@[coder_level 1] def progress (reads : Bool) : Receipt :=
  ⟨some ⟨20,0,1,0⟩,some 7,some 2,.progress,some 3,reads⟩

@[coder_level 3] def opening (reads : Bool) : Segment :=
  SummarySignal.Witness.turn (MultiWindow.execute seed.joint SummarySignal.Witness.launch.actions)
    0 1 ⟨progress reads,[]⟩

@[coder_level 1] def lead (reads : Bool) : List Input :=
  [.span [SummarySignal.Witness.launch,.delivered (opening reads)]]

@[coder_level 3] def shared (reads : Bool) : State := execute seed (lead reads)

@[coder_level 3] theorem prefix_ok (reads : Bool) :
    Legal seed (lead reads) ∧ shared reads = shared true ∧
    scan seed.joint false (trail seed (lead reads)) = (!reads) ∧
    select (shared reads) (.submit request) = .reserve request := by
  have path : SettledTurns.Delivered (MultiWindow.execute seed.joint SummarySignal.Witness.launch.actions)
      (opening reads) ⟨9,.active,some 300,0,1⟩ := by
    refine ⟨rfl,rfl,⟨false,?_⟩,rfl,rfl⟩
    exact .cons (e := (Physical.Event.ask true,Physical.Effect.send (Physical.stamp (opening reads).waiting))) rfl .nil
  refine ⟨⟨fun _ => ⟨trivial,⟨_,path⟩,trivial⟩,trivial⟩,?_,?_,?_⟩ <;> cases reads <;> rfl

@[coder_level 3] def sameFlight (reads : Bool) := SummarySignal.inputs (shared reads) request 3
  (SummarySignal.Witness.script (part true) invalid)

@[coder_level 3] def copy (reads : Bool) := save seed false (lead reads ++ sameFlight reads)

@[coder_level 3] theorem produced (reads : Bool) :
    Legal seed (lead reads ++ sameFlight reads) ∧ Valid 17 (copy reads).read ∧
    (copy reads).debt = none ∧ (copy reads).seen = (!reads) ∧
    (copy reads).read = (copy true).read := by
  obtain ⟨run,same,est,hit⟩ := prefix_ok reads
  have pass : ∀ x ∈ [retry], SummarySignal.Pass x := by
    intro x mem; obtain rfl := List.mem_singleton.mp mem; exact (SummarySignal.bare 429).mpr rfl
  obtain ⟨legal,cert⟩ := archive reached.1 run hit pass (fuel := 3) (by decide) 200 (part true) true true
    [⟨.report 200 invalid true,true⟩] false
  have eq (k : Bool) : (copy k).read = execute (shared k) (sameFlight k) :=
    read_save seed false (lead k) (sameFlight k)
  refine ⟨legal,cert.1,cert.2.1,cert.2.2.1.trans ?_,?_⟩
  · rw [est,tariffs.2.2.2.2.2.1,Bool.or_false]
  · exact (eq reads).trans ((congrArg (fun z => execute z (SummarySignal.inputs z request 3
      (SummarySignal.Witness.script (part true) invalid))) same).trans (eq true).symm)

@[coder_level 3] theorem insufficient :
    (copy true).read = (copy false).read ∧
    ¬ ∃ f : State → Bool, ∀ reads, f (copy reads).read = (restore (copy reads) localRate).image.seen := by
  have same := (produced false).2.2.2.2.symm
  refine ⟨same,?_⟩
  rintro ⟨f,h⟩
  have need (reads : Bool) : f (copy reads).read = (!reads) := by
    obtain ⟨_,valid,free,est,_⟩ := produced reads
    exact (h reads).trans ((clean valid free localRate).2.2.2.2.1.trans est)
  exact Bool.false_ne_true ((need true).symm.trans ((congrArg f same).trans (need false)))

end Witness
end Coder.System.EstimateRestart
