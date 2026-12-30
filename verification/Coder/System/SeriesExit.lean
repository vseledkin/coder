import Coder.System.ResponseSeries
import Coder.System.Continuation
import Coder.System.ForegroundInput

/-! Serial ordinary requests. A cancellation is not evidence of a missing
reply. Split at the actual last block; retain unconsumed producer evidence
separately from the ledger before considering a no-answer exit. -/
namespace Coder.System.SeriesExit
open ResponseSeries (Block Run samples erase payments)
open PendingInputs (Input Outcome Waiting latched routeDraft ordinary exitRun)
open ResponseInputs (live)
open Session (Config Receipt State)

@[coder_level 0] def success : ResponsesPort.Key × ResponsesPort.Reply → Option (Sigil.Visit × Receipt)
  | (k,.ok r) => some (k.visit,r)
  | _ => none

@[coder_level 1] def produced (b : Block) :=
  ((erase b).wire.filterMap PortHistory.output).filterMap success

variable {c : Config} {s t : State} {pre : List Block} {b : Block}

-- A measured result in the slot (possibly not yet enqueued) is not an
-- interruption without a result, even when the local call count is unchanged.
@[coder_level 3] theorem residual {q : ResponsesPort.Request} {z : ResponseInputs.State}
    (path : ResponseInputs.Trace q (ResponseInputs.start q) b.events z) :
    produced b = payments [b] ++ (PortHistory.answered z.base.io).filterMap success := by
  have residual := (PortHistory.balance PortHistory.empty (ResponseInputs.project q path).2.1).results
  change (erase b).wire.filterMap PortHistory.output =
    (erase b).wire.filterMap PortHistory.receipt ++ PortHistory.answered z.base.io at residual
  rw [produced,residual,List.filterMap_append]
  have same : ((erase b).wire.filterMap PortHistory.receipt).filterMap success = payments [b] := by
    simp only [payments,List.map_singleton,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.filterMap_filterMap]
    congr 1
    funext e
    cases e with
    | consume _ r => cases r <;> rfl
    | _ => rfl
  rw [same]

@[coder_level 1] theorem posted_word (b : Block) :
    payments [b] = ((erase b).wire.filterMap ResponsesPort.localEvent).filterMap VisitBook.payment := by
  have h := (ResponsesBook.readings [erase b]).2
  simpa only [payments,List.map_singleton,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    ResponsesBook.localWord,List.filterMap_cons,VisitBook.payment] using h.symm

-- The prior endpoint is the actual send source. Neither an outcome nor a
-- particular retry depth is assumed, and the unfinished case is retained.
@[coder_level 3] theorem last (reach : Reachable (Session.machine c) s)
    (run : Run c s (pre ++ [b]) t) :
    ∃ a w, Run c s pre a ∧ pre.flatMap samples = [] ∧
      Reachable (Session.machine c) a ∧ Session.step c a (.send b.visit) = some w ∧
      a.bill.calls = s.bill.calls + pre.length ∧
      ((payments [b] = [] ∧ t = latched w (samples b) ∧
          Waiting c a b.visit (samples b) t) ∨
        ∃ r, payments [b] = [(b.visit,r)] ∧ ResponsesPort.Fits (.ok r) ∧
          t.pending = false ∧ Outcome c a b.visit (samples b) r t) := by
  obtain ⟨a,prefixRun,tail,before,clean,_,_,calls,_⟩ := ResponseSeries.cut reach run (by simp)
  cases tail with
  | @cons _ v w n cap es z _ _ send path rest =>
    cases rest
    let q : ResponsesPort.Request := ⟨c,a,v,w,n,cap⟩
    have init : (ResponsesPort.system q).init (ResponsesPort.start q) := ⟨⟨before,send⟩,rfl⟩
    obtain ⟨child,_,inputs,_⟩ := ResponseInputs.project q path
    have eq : z.inputs = samples ⟨v,es⟩ := inputs
    have pay := posted_word ⟨v,es⟩
    change payments [⟨v,es⟩] = ((es.filterMap ResponseInputs.transport).filterMap
      ResponsesPort.localEvent).filterMap VisitBook.payment at pay
    refine ⟨a,w,prefixRun,clean,before,send,calls,?_⟩
    rcases ResponsesPort.posting q ((ResponsesPort.safe q).initial _ init) child with
      ⟨no,wait⟩|⟨r,fit,one,_,done,_,off⟩
    · have same : live z = latched w (samples ⟨v,es⟩) := by unfold live; rw [wait,eq]; rfl
      rw [no] at pay
      exact .inl ⟨pay,same,by rw [same]; exact (PendingInputs.waiting c before send _).2⟩
    · rw [one] at pay
      refine .inr ⟨r,pay,fit,off,?_⟩
      unfold live; rw [eq,done]
      exact (PendingInputs.settlement c before send _ r).2

@[coder_level 3] theorem accounting (reach : Reachable (Session.machine c) s)
    (run : Run c s (pre ++ [b]) t) :
    let ps := payments pre ++ payments [b]
    t.bill = (ps.map fun p => p.2.call).foldl Accounting.record s.bill ∧
    t.goal.used = s.goal.used + (ps.map fun p => p.2.amount.getD 0).sum ∧
    t.bill.calls = s.bill.calls + pre.length + (payments [b]).length ∧
    (t.pending = true ↔ payments [b] = []) ∧
    (payments [b] = [] ∨ ∃ r, payments [b] = [(b.visit,r)] ∧ ResponsesPort.Fits (.ok r)) := by
  intro ps
  obtain ⟨_,_,_,_,bill,units,_⟩ := ResponseSeries.history reach run
  have full : payments (pre ++ [b]) = ps := by simp [ps,payments]
  rw [full] at bill units
  obtain ⟨a,_,_,_,_,_,count,cases⟩ := last reach run
  refine ⟨bill,units,?_⟩
  rcases cases with ⟨no,_,waiting⟩|⟨r,paid,fit,off,out⟩
  · simp [no,waiting.bill,count,waiting.pending]
  · simp [paid,out.calls,count,off,fit]

-- The screen projection tests once for a goal continuation, then parks
-- the resulting goal. This projection is not a second physical request.
@[coder_level 1] def screen (c : Config) (graph : Bool) (u : State) (next : Receipt) : State :=
  let a := (Session.advance c graph {state := u} next).state
  {a with goal := Goal.reopen a.goal}

@[coder_level 2] theorem stopped (graph : Bool) (next : Receipt)
    (no : Session.ticket c t = none) (native : Session.nativeTicket c t = none) :
    screen c graph t next = {t with goal := Goal.reopen t.goal} := by
  simp [screen,Session.advance,no,native]

@[coder_level 3] theorem paid (reach : Reachable (Session.machine c) s)
    (run : Run c s (pre ++ [b]) t) (charge : payments [b] ≠ []) (seen : samples b ≠ []) :
    ∃ a r, Run c s pre a ∧ payments [b] = [(b.visit,r)] ∧
      Outcome c a b.visit (samples b) r t ∧ t.bill.calls = s.bill.calls + pre.length + 1 ∧
      PendingInputs.Blocked c t ∧
      (∀ graph next, screen c graph t next = {t with goal := Goal.reopen t.goal}) ∧
      ∀ proposals, Continuation.Frozen c t (proposals.foldl (Progress.attempt c) t) ∧
        Progress.count c t proposals = 0 := by
  obtain ⟨a,_,left,_,_,_,count,kind⟩ := last reach run
  rcases kind with ⟨no,_⟩|⟨r,one,_,_,out⟩
  · exact (charge no).elim
  have deny := out.denied seen
  exact ⟨a,r,left,one,out,by rw [out.calls,count],deny,fun g x => stopped g x deny.1 deny.2.1,
    Continuation.freeze c (out.settled 0) (Continuation.inhibitor c out seen)⟩

-- Option labels supply the ordered opaque text identities. They must
-- project to the actual sample word. A nonempty uncancelled word queues
-- one batch, not a new turn per chunk. The ordinary receipt is supplied
-- only to describe a separate accepted follow-up, never goal usage.
@[coder_level 3] theorem draft (reach : Reachable (Session.machine c) s)
    (run : Run c s (pre ++ [b]) t) (charge : payments [b] ≠ [])
    (xs : List (Option Nat)) (observed : samples b = xs.map Continuation.latch) (seen : xs ≠ [])
    (graph : Bool) (next : Receipt) :
    let p := screen c graph t next
    let h := routeDraft p (Continuation.text xs)
    let u := ordinary p h next
    PendingInputs.Blocked c t ∧ u.goal = Goal.reopen t.goal ∧ u.goal.status ≠ .active ∧
    u.goal.used = t.goal.used ∧ h.editor ++ h.ordinary = Continuation.text xs ∧
    if none ∈ xs then h.editor = Continuation.text xs ∧ h.ordinary = [] ∧ u = p ∧
      u.bill = t.bill ∧ u.bill.calls = s.bill.calls + pre.length + 1
    else h.editor = [] ∧ h.ordinary = Continuation.text xs ∧ h.ordinary ≠ [] ∧
      u.bill = Accounting.record t.bill next.call ∧ u.bill.calls = s.bill.calls + pre.length + 2 := by
  intro p h u
  obtain ⟨a,r,_,_,out,count,deny,park,_⟩ := paid reach run charge (by simp [observed,seen])
  rw [observed] at out
  have eq : p = {t with goal := Goal.reopen t.goal} := park graph next
  have route : h = routeDraft t (Continuation.text xs) := by unfold h; rw [eq]; rfl
  obtain ⟨_,keep,split⟩ := Continuation.keep_text c xs out
  rw [← route] at keep split
  have goal : u.goal = Goal.reopen t.goal := by
    rw [show u.goal = p.goal from (PendingInputs.parked p _ next).1,eq]
  refine ⟨deny,goal,by rw [goal]; exact Goal.no_unattended_restart _,
    by rw [goal]; simp [Goal.reopen]; split <;> rfl,keep,?_⟩
  split at split
  next stop =>
    rw [ite_eq_left stop]
    have no : u = p := by simp [u,ordinary,split.2]
    have bill : u.bill = t.bill := by rw [no,eq]
    exact ⟨split.1,split.2,no,bill,by rw [bill,count]⟩
  next ok =>
    rw [ite_eq_right ok]
    have nonempty : h.ordinary ≠ [] := by
      rw [split.2,← (Continuation.has_text xs).1]
      cases xs with
      | nil => contradiction
      | cons x xs => cases x <;> simp [Continuation.latch] at ok ⊢
    have bill : u.bill = Accounting.record t.bill next.call := by
      unfold u ordinary
      rw [ite_eq_right (by simpa using nonempty),eq]
    exact ⟨split.1,split.2,nonempty,bill,by rw [bill]; change t.bill.calls + 1 = _; rw [count]⟩

-- The no-result condition is stronger than a zero local call delta. It
-- covers a backoff cut and an unanswered launch, not a held success.
@[coder_level 3] theorem no_post (run : Run c s (pre ++ [b]) t) (silent : produced b = []) :
    payments [b] = [] := by
  obtain ⟨_,_,tail⟩ := ResponseSeries.split run
  cases tail with
  | cons _ path _ =>
    rw [residual path] at silent
    exact (List.append_eq_nil_iff.mp silent).1

@[coder_level 3] theorem interrupt (reach : Reachable (Session.machine c) s)
    (run : Run c s (pre ++ [b]) t) (cancel : .cancel ∈ samples b) (silent : produced b = [])
    (models : List Nat) (count : models.length = s.bill.calls + pre.length) :
    let p := exitRun t models
    payments [b] = [] ∧ t.pending = true ∧ GoalResume.Consistent c p ∧
    p.state.bill = ((payments pre).map fun x => x.2.call).foldl Accounting.record s.bill ∧
    p.state.bill.calls = s.bill.calls + pre.length ∧
    p.state.goal.used = s.goal.used + ((payments pre).map fun x => x.2.amount.getD 0).sum ∧
    p.state.goal.status = .paused ∧ p.state.cancelled = true ∧
    p.state.queued = decide (.enqueue ∈ samples b) ∧ p.state.view = none ∧
    (∀ j r, Session.step c p.state (.post j r) = none) ∧
    (∀ j, Session.step c p.state (.send j) = none) ∧
    (∀ graph next, screen c graph p.state next = p.state) ∧
    ∀ parts next, let h := routeDraft p.state parts
                  h.editor = parts ∧ h.ordinary = [] ∧ ordinary p.state h next = p.state := by
  have no := no_post run silent
  obtain ⟨a,w,prior,_,before,send,calls,kind⟩ := last reach run
  obtain ⟨_,_,_,_,bill,units,_⟩ := ResponseSeries.history reach prior
  rcases kind with ⟨_,rfl,wait⟩ | ⟨r,paid,_⟩
  · intro p
    have history := count.trans calls.symm
    obtain ⟨_,valid,paused,used,same,_,on,queued,view,late,off⟩ :=
      PendingInputs.interrupted c before send _ cancel models history
    refine ⟨no,wait.pending,valid,same.trans bill,by rw [same,calls],used.trans units,
      paused,on,queued,view,late,off,?_,?_⟩
    · intro graph next
      have grant := Session.blocked c p.state (.inr (.inr (.inl on)))
      have native : Session.nativeTicket c p.state = none := by
        change p.state.cancelled = true at on
        simp [Session.nativeTicket,SigilGoal.allowed,Session.gate,on]
      rw [stopped graph next grant native]
      change p.state.goal.status = .paused at paused
      simp [Goal.reopen,paused]
    · intro parts next
      obtain ⟨editor,none,keep,_⟩ := ForegroundInput.abandoned c before send _ cancel models history parts next
      exact ⟨editor,none,keep⟩
  · rw [no] at paid; contradiction

-- The third case: a measured result has arrived but has not been charged.
-- Complete exactly the remaining mailbox steps, even after cancellation.
@[coder_level 3] theorem drain {q : ResponsesPort.Request} {z : ResponseInputs.State}
    {k : ResponsesPort.Key} {r : Receipt} (v : ResponseInputs.Valid q z)
    (slot : z.base.io.slot = some (k,.answered (.ok r))) :
    let pay := ResponseInputs.Event.op (.consume k (.ok r))
    let offer := ResponseInputs.Event.op (.enqueue k (.ok r))
    ∃ fs u, (fs = [pay] ∨ fs = [offer,pay]) ∧ ResponseInputs.Trace q z fs u ∧
      Outcome q.cfg q.before q.visit z.inputs r (live u) := by
  intro pay offer
  cases h : z.base.io.queue with
  | some p =>
    obtain ⟨j,x⟩ := p
    have same := (v.child.channel.2 _ _ h).symm.trans slot
    cases same
    obtain ⟨u,take,out⟩ := ResponseInputs.payable q v h
    exact ⟨_,u,.inl rfl,.cons take .nil,out⟩
  | none =>
    let m : ResponsesPort.State := {z.base with io := {z.base.io with queue := some (k,.ok r)}}
    have put : ResponseInputs.Step q z offer ⟨m,z.inputs,none⟩ :=
      .op trivial ⟨trivial,.enqueue slot h,rfl,by simp [m,ResponsesPort.delay]⟩
    obtain ⟨u,take,out⟩ := ResponseInputs.payable q (k := k) (r := r)
      ((ResponseInputs.safe q).transition _ _ _ v put).2 rfl
    exact ⟨_,u,.inr rfl,.cons put (.cons take .nil),out⟩

@[coder_level 3] theorem held (reach : Reachable (Session.machine c) s)
    (run : Run c s (pre ++ [b]) t) (unpaid : payments [b] = []) (seen : produced b ≠ []) :
    t.pending = true ∧ ∃ a k r fs u,
      Run c s pre a ∧ k.visit = b.visit ∧ produced b = [(b.visit,r)] ∧ ResponsesPort.Fits (.ok r) ∧
      (fs = [.op (.consume k (.ok r))] ∨ fs = [.op (.enqueue k (.ok r)),.op (.consume k (.ok r))]) ∧
      Run c s (pre ++ [⟨b.visit,b.events ++ fs⟩]) u ∧
      Outcome c a b.visit (samples b) r u ∧ u.bill.calls = t.bill.calls + 1 := by
  have join {a d f : State} {xs ys} (x : Run c a xs d) (y : Run c d ys f) : Run c a (xs ++ ys) f := by
    induction x with
    | nil => exact y
    | cons send path _ ih => exact .cons send path (ih y)
  obtain ⟨_,_,calls,waiting,_⟩ := accounting reach run
  rw [unpaid] at calls
  refine ⟨waiting.mpr unpaid,?_⟩
  obtain ⟨a,left,tail,before,_,_,_,count,_⟩ := ResponseSeries.cut reach run (by simp)
  cases tail with
  | @cons _ j w n cap es z _ _ send path rest =>
    cases rest
    let q : ResponsesPort.Request := ⟨c,a,j,w,n,cap⟩
    have v := (ResponseInputs.safe q).reachable (path.reachable (.start ⟨⟨before,send⟩,rfl⟩))
    have rem := residual (b := ⟨j,es⟩) path
    rw [unpaid,List.nil_append] at rem
    have shape : ∃ k r, z.base.io.slot = some (k,.answered (.ok r)) := by
      rw [rem] at seen
      cases slot : z.base.io.slot with
      | none => simp [PortHistory.answered,slot] at seen
      | some p =>
        obtain ⟨k,f⟩ := p
        cases f with
        | issued | working => simp [PortHistory.answered,slot] at seen
        | answered reply =>
          cases reply with
          | busy => simp [PortHistory.answered,slot,success] at seen
          | ok r => exact ⟨k,r,rfl⟩
    obtain ⟨k,r,slot⟩ := shape
    obtain ⟨right,fit⟩ := v.child.slot _ _ slot
    obtain ⟨fs,u,word,finish,out⟩ := drain v slot
    have inputs : z.inputs = samples ⟨j,es⟩ := (ResponseInputs.project q path).2.2.1
    have id : k.visit = j := right.2.1
    refine ⟨a,k,r,fs,live u,left,id,?_,fit,word,join left
      (.cons send (ResponseInputs.append q path finish) .nil),?_,?_⟩
    · rw [rem]; simp [PortHistory.answered,slot,success,id]
    · rw [← inputs]; exact out
    · rw [out.calls,count,calls]; rfl

-- The clean/edit schedules may continue only if all other checks also
-- pass. One projected advance then contributes exactly one more call.
@[coder_level 3] theorem window (reach : Reachable (Session.machine c) s)
    (run : Run c s (pre ++ [b]) t) (charge : payments [b] ≠ [])
    (graph : Bool) (next : Receipt) :
    let go := (if graph then Session.ticket c t else Session.nativeTicket c t).isSome
    let p := screen c graph t next
    (go = true ↔ samples b = [] ∧ t.goal.status = .active ∧ t.bill.calls < c.limit ∧
      Spending.policy c.cap (Session.spent t) = .allow) ∧
    (go = true → ∀ v, Progress.Successor c t v next) ∧
    p.bill = (if go then Accounting.record t.bill next.call else t.bill) ∧
    p.bill.calls = s.bill.calls + pre.length + 1 + go.toNat ∧
    p.goal.used = t.goal.used + (if go then next.amount.getD 0 else 0) ∧
    p.goal.status ≠ .active := by
  intro go p
  obtain ⟨a,_,_,_,_,_,prior,kind⟩ := last reach run
  rcases kind with ⟨nil,_⟩|⟨r,_,_,idle,out⟩
  · exact (charge nil).elim
  have same : go = (Session.ticket c t).isSome := by
    simp [go,← Session.native_agrees c (out.settled 0).1]
  have test : go = true ↔ ¬ Progress.Denial c t := by
    rw [same]
    constructor
    · intro yes deny
      rw [(Progress.stopped c (out.settled 0) deny).graph] at yes; contradiction
    · exact Progress.available c (out.settled 0).1 idle
  have num := out.calls.trans (congrArg Nat.succ prior)
  refine ⟨?_,fun yes v => Progress.successor c (out.settled v) (test.mp yes) next,?_,?_,?_,
    Goal.no_unattended_restart _⟩
  · constructor
    · intro yes
      have ok := test.mp yes
      have on := Progress.gate_open c t ok
      simp [SigilGoal.allowed,Session.gate] at on
      have clear : samples b = [] := by
        by_cases h : samples b = []
        · exact h
        · exact (ok (Continuation.inhibitor c out h)).elim
      grind
    · rintro ⟨clear,active,room,spend⟩
      apply test.mpr
      have queue := out.queued
      have cancel := out.cancelled
      rw [clear] at queue cancel
      simp at queue cancel
      intro denial; cases denial <;> grind
  all_goals
    have kept (g : Goal.State) : (Goal.reopen g).used = g.used := by unfold Goal.reopen; split <;> rfl
    unfold p screen
    rw [same]
    cases ticket : Session.ticket c t with
    | none =>
      simp only [Session.advance,← Session.native_agrees c (out.settled 0).1,ticket,ite_self]
      first | rfl | (rw [kept]; rfl) | exact num
    | some l =>
      have active := (Session.ticket_spec c t l ticket).1.2.2.2.2.1
      have post : Session.step c (Session.dispatched t l) (.post (Session.fresh c t) next) =
          some (Session.posted c (Session.dispatched t l) next) := by
        simp [Session.step,Session.dispatched,Session.fresh]
      simp only [Session.advance,← Session.native_agrees c (out.settled 0).1,ticket,ite_self,post]
      first | rfl | exact congrArg Nat.succ num |
        (rw [kept]; simp [Session.posted,Session.dispatched,Goal.settle,active])

-- Same prefix, retry attempts, ordered samples, live session and local
-- charges. One path stops before production; the other already owns a
-- measured answer. Dropping the latter via the former's exit is unjustified.
@[coder_level 3] theorem contrast {q : ResponsesPort.Request} {xs : List ResponsesBook.Block}
    (reach : Reachable (Session.machine q.cfg) s) (prior : ResponsesBook.Run q.cfg s xs q.before)
    (send : Session.step q.cfg q.before (.send q.visit) = some q.waiting)
    (ds : List Nat) (room : ResponsesPort.room q ds = true)
    (r : Receipt) (fit : ResponsesPort.Fits (.ok r)) (inputs : List Input) :
    let u := latched q.waiting inputs
    let pre := xs.map ResponseSeries.checked
    ∃ a b, Run q.cfg s (pre ++ [a]) u ∧ Run q.cfg s (pre ++ [b]) u ∧
      samples a = inputs ∧ samples b = inputs ∧
      (erase a).wire.filterMap ResponsesPort.wire = (erase b).wire.filterMap ResponsesPort.wire ∧
      payments [a] = [] ∧ payments [b] = [] ∧
      produced a = [] ∧ produced b = [(q.visit,r)] := by
  intro u pre
  have opened : ResponsesPort.Opened q := ⟨(ResponsesBook.project prior).reachable reach,send⟩
  have init := (ResponsesPort.safe q).initial _ ⟨opened,rfl⟩
  let k := ResponsesPort.key q ds
  let result := ResponsesPort.Reply.ok r
  obtain ⟨es,tries,_⟩ := ResponsesPort.retries q opened ds room
  have whole := ResponsesPort.append q tries (ResponsesPort.queue q opened room fit)
  let left := es ++ [Port.Event.issue k,Port.Event.launch k]
  let right := left ++ [.produce k result,.enqueue k result]
  let z := ResponsesPort.queued q ds result
  have path : ResponsesPort.Trace q (ResponsesPort.start q) right z := by
    unfold right left; rw [List.append_assoc]; exact whole
  obtain ⟨m,before,after⟩ := ResponsesPort.split q (es := left)
    (fs := [.produce k result,.enqueue k result]) path
  have working : m.io.slot = some (k,.working) := by
    cases after with
    | cons step _ => exact ((ResponsesPort.safe q).transition _ _ _
        ((ResponsesPort.safe q).reachable (before.reachable (.start ⟨opened,rfl⟩))) step).1.1.1
  have pending := ((ResponsesPort.safe q).reachable (before.reachable (.start ⟨opened,rfl⟩)))
  have same := (pending.slot _ _ working).1.1
  have make {as : List ResponsesPort.Event} {v : ResponsesPort.State}
      (trace : ResponsesPort.Trace q (ResponsesPort.start q) as v) (wait : v.live = q.waiting) :
      ∃ b, Run q.cfg s (pre ++ [b]) u ∧ samples b = inputs ∧ (erase b).wire = as ∧
        payments [b] = [] ∧ produced b = (PortHistory.answered v.io).filterMap success := by
    have lifted := ResponseInputs.lift q init trace
    have on : (live ⟨v,[],none⟩).pending = true := by
      change v.live.pending = true; rw [wait]; exact (ResponsesPort.admission q opened).2.1
    obtain ⟨d,rest,base,signals,_⟩ := ResponseInputs.samples q on inputs
    have joined := ResponseInputs.append q lifted rest
    let b : Block := ⟨q.visit,as.flatMap ResponseInputs.checked ++ inputs.map ResponseInputs.Event.sample⟩
    have eq : live d = u := by simp [live,base,wait,signals,u]
    have run : Run q.cfg s (pre ++ [b]) u := eq ▸ ResponseSeries.extend reach prior send joined
    have unpaid := (accounting reach run).2.2.2.1.mp (ResponsesPort.admission q opened).2.1
    have seen : samples b = inputs := ((ResponseInputs.project q joined).2.2.1).symm.trans signals
    have erased (xs : List Input) :
        (xs.map ResponseInputs.Event.sample).filterMap ResponseInputs.transport = [] := by
      induction xs with
      | nil => rfl
      | cons _ _ ih => exact ih
    refine ⟨b,run,seen,?_,unpaid,?_⟩
    · simp only [erase,b,List.filterMap_append,(ResponseInputs.erase as).1,erased,List.append_nil]
    · rw [residual (b := b) joined,unpaid,List.nil_append,base]
  obtain ⟨a,ra,sa,wa,pa,da⟩ := make before same
  obtain ⟨b,rb,sb,wb,pb,db⟩ := make path rfl
  refine ⟨a,b,ra,rb,sa,sb,?_,pa,pb,?_,db⟩
  · rw [wa,wb]; simp only [right,List.filterMap_append,List.filterMap_cons,ResponsesPort.wire,
      List.filterMap_nil,List.append_nil]
  · simpa [PortHistory.answered,working] using da

end Coder.System.SeriesExit
