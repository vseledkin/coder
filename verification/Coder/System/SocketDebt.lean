import Coder.Sigil.Disconnect
import Coder.Sigil.Steered
import Coder.System.ResponseCustody
import Coder.System.ReportFence
import Coder.Transport

/-! One already launched socket attempt. The terminal frame, not text
or an acknowledgement, creates the accounting obligation. A disconnect
rolls back steering, not a received report. A handoff requires the FIFO
acknowledgements to finish. End the slice at the first replacement send. -/
namespace Coder.System.SocketDebt
open ResponsesPort (Request Key Opened key)
open Session (Receipt)

@[coder_level 1] inductive Input where
  | steer | ack (accepted : Bool) | text (fragment : String)
  | terminal (tag : Key) (receipt : Receipt)
  | disconnect | handoff | replace

@[coder_level 0] inductive Exit | disconnect | handoff deriving DecidableEq

-- Preserve the original report in custody. A failed exchange has no
-- authority to apply the assistant's requested update.
@[coder_level 1] def payload : Exit → Receipt → Receipt
  | .disconnect, r => (FailureReport.report r).receipt
  | .handoff, r => r

@[coder_level 3] def settled (q : Request) (how : Exit) (r : Receipt) :=
  let t := Session.posted q.cfg q.waiting (payload how r)
  match how with
  | .disconnect => FailureReport.exit t
  | .handoff => t

@[coder_level 3] def fresh (q : Request) (how : Exit) (r : Receipt) :=
  let s := settled q how r
  Session.step q.cfg s (.send (Session.fresh q.cfg s))

@[coder_level 1] inductive Phase where
  | reading | held (r : Receipt)
  | lost | fallback
  | paid (how : Exit) (r : Receipt)
  | sent (how : Exit) (r : Receipt)

@[coder_level 1] structure State where
  notes : List Steering.Event
  phase : Phase := .reading

@[coder_level 1] def ready (s : State) :=
  let c := Steering.run s.notes
  c.acknowledged == c.sent

@[coder_level 1] inductive Effect where
  | quiet | refuse
  | take (r : Receipt)
  | retire (how : Exit) (r : Receipt)
  | retry | dispatch

-- A queued report cannot be replaced by a later frame, even for the
-- same visit. A steering send is not a new model request.
@[coder_level 3] def react (q : Request) (s : State) (x : Input) : Effect × State :=
  match s.phase, x with
  | .reading, .steer => (.quiet,{s with notes := s.notes ++ [.send]})
  | .reading, .text _ => (.quiet,s)
  | .reading, .terminal k r =>
    if k = key q [] then (.take r,{s with phase := .held r}) else (.refuse,s)
  | .reading, .ack ok | .held _, .ack ok =>
    if ready s then (.refuse,s) else (.quiet,{s with notes := s.notes ++ [.ack ok]})
  | .reading, .disconnect => (.quiet,{s with phase := .lost})
  | .held r, .disconnect => (.retire .disconnect r,{s with phase := .paid .disconnect r})
  | .held r, .handoff => if ready s then (.retire .handoff r,{s with phase := .paid .handoff r})
                          else (.refuse,s)
  | .lost, .replace => (.retry,{s with phase := .fallback})
  | .paid how r, .replace => if (fresh q how r).isSome then (.dispatch,{s with phase := .sent how r})
                              else (.refuse,s)
  | _, _ => (.refuse,s)

@[coder_level 3] def run (q : Request) (s : State) (xs : List Input) :=
  xs.foldl (fun u x => (react q u x).2) s

@[coder_level 3] def trace (q : Request) (s : State) : List Input → List Effect
  | [] => []
  | x :: xs => (react q s x).1 :: trace q (react q s x).2 xs

@[coder_level 0] def mark : Effect → Option Effect
  | .quiet | .refuse => none
  | e => some e

@[coder_level 1] def spine : Phase → List Effect
  | .reading | .lost => []
  | .held r => [.take r]
  | .paid h r => [.take r,.retire h r]
  | .sent h r => [.take r,.retire h r,.dispatch]
  | .fallback => [.retry]

variable (q : Request) {s : State} {r : Receipt} {h : Exit} {x : Input}

@[coder_level 2] theorem append (s : State) (xs ys : List Input) :
    run q s (xs ++ ys) = run q (run q s xs) ys ∧
    trace q s (xs ++ ys) = trace q s xs ++ trace q (run q s xs) ys := by
  refine ⟨List.foldl_append,?_⟩
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,trace,ih]; rfl

@[coder_level 1] theorem single (s : State) (x : Input) :
    spine s.phase ++ (mark (react q s x).1).toList = spine (react q s x).2.phase := by
  obtain ⟨ns,ph⟩ := s
  cases ph <;> cases x <;> simp only [react] <;> first | rfl | split <;> rfl

-- Counts alone would not detect a send preceding the local debit or a
-- substituted receipt. The full word retains both ordering and payload.
@[coder_level 2] theorem history (s : State) (xs : List Input) :
    spine s.phase ++ (trace q s xs).filterMap mark = spine (run q s xs).phase := by
  induction xs generalizing s with
  | nil => simp [run,trace]
  | cons x xs ih =>
    have eq := single q s x
    have rest := ih (react q s x).2
    rw [← eq,List.append_assoc] at rest
    rw [trace,List.filterMap_cons]
    cases he : mark (react q s x).1 <;> rw [he] at rest <;> exact rest

@[coder_level 1] theorem taken (tag : Key) (s : State) :
    (react q s (.terminal tag r)).1 = .take r ↔ s.phase = .reading ∧ tag = key q [] := by
  cases s with | mk notes ph => cases ph <;> simp [react] <;> split <;> simp_all

@[coder_level 1] theorem fenced (notes : List Steering.Event) (r : Receipt) :
    let u : State := ⟨notes,.held r⟩
    react q u .replace = (.refuse,u) ∧ react q u .steer = (.refuse,u) ∧
    (∀ k b, react q u (.terminal k b) = (.refuse,u)) ∧
    (∀ text, react q u (.text text) = (.refuse,u)) ∧
    (ready u = false → react q u .handoff = (.refuse,u)) := by
  intro u
  exact ⟨rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun no => by simp [u,react] at no ⊢; simp [no]⟩

@[coder_level 2] theorem unresolved (s : State) : ready s = false ↔
    (Steering.run s.notes).acknowledged < (Steering.run s.notes).sent := by
  have bound := (Steering.history_valid s.notes).1
  simp only [ready,beq_eq_false_iff_ne]; omega

-- FIFO debt shrinks by one, regardless of acceptance. Excess acks cannot
-- create credit for a future send.
@[coder_level 2] theorem advance (notes : List Steering.Event) (r : Receipt) (ok : Bool) :
    let s : State := ⟨notes,.held r⟩
    let c := Steering.run notes
    let t := (react q s (.ack ok)).2
    let d := Steering.run t.notes
    t.phase = .held r ∧ d.sent = c.sent ∧
    d.acknowledged = min (c.acknowledged + 1) c.sent ∧
    (ready s = true → react q s (.ack ok) = (.refuse,s)) := by
  intro s c t d
  cases eq : ready s with
  | true =>
    have same : c.acknowledged = c.sent := beq_iff_eq.mp eq
    have hit : react q s (.ack ok) = (.refuse,s) := by simp [react,s] at eq ⊢; simp [eq]
    have id : d = c := by simp [d,t,hit,c,s]
    rw [id]; exact ⟨by simp [t,hit,s],rfl,by omega,fun _ => hit⟩
  | false =>
    have lt : c.acknowledged < c.sent := (unresolved s).mp eq
    have hit : t = ⟨notes ++ [.ack ok],.held r⟩ := by simp [t,react,s] at eq ⊢; simp [eq]
    have id : d = Steering.step c (.ack ok) := by simp [d,hit,c,Steering.run]
    rw [id,hit]; simp [Steering.step,lt,Nat.min_eq_left lt]

-- The Boolean values affect acceptance but not the number of responses
-- needed. Extra acknowledgements neither advance the FIFO nor pay usage.
@[coder_level 2] theorem acknowledgements (notes : List Steering.Event) (r : Receipt)
    (acks : List Bool) :
    let s : State := ⟨notes,.held r⟩
    let xs := acks.map Input.ack
    let t := run q s xs
    let c := Steering.run notes
    let d := Steering.run t.notes
    t.phase = .held r ∧ d.sent = c.sent ∧
    d.acknowledged = min (c.acknowledged + acks.length) c.sent ∧
    (ready t = true ↔ c.sent - c.acknowledged ≤ acks.length) ∧
    (trace q s xs).filterMap mark = [] := by
  intro s xs t c d
  have counts : t.phase = .held r ∧ d.sent = c.sent ∧
      d.acknowledged = min (c.acknowledged + acks.length) c.sent := by
    induction acks generalizing notes with
    | nil => exact ⟨rfl,rfl,(Nat.min_eq_left (Steering.history_valid notes).1).symm⟩
    | cons ok rest ih =>
      let u := (react q s (.ack ok)).2
      obtain ⟨ph,sent,ack,_⟩ := advance q notes r ok
      have eq : u = ⟨u.notes,.held r⟩ := by rw [← show u.phase = .held r from ph]
      have fold : t = run q ⟨u.notes,.held r⟩ (rest.map Input.ack) := by
        change run q u _ = _; exact congrArg (fun v => run q v _) eq
      obtain ⟨a,b,e⟩ := ih u.notes
      change (Steering.run u.notes).sent = c.sent at sent
      change (Steering.run u.notes).acknowledged = min (c.acknowledged + 1) c.sent at ack
      unfold d; rw [fold]; refine ⟨a,b.trans sent,?_⟩
      rw [e,ack,sent,List.length_cons]; omega
  obtain ⟨a,b,e⟩ := counts
  refine ⟨a,b,e,?_,?_⟩
  · change (d.acknowledged == d.sent) = true ↔ _; rw [beq_iff_eq]; omega
  · have w : [.take r] ++ (trace q s xs).filterMap mark = spine t.phase := history q s xs
    rw [a] at w; exact (List.cons.inj w).2

@[coder_level 1] def close (s : State) : Input → Option Exit
  | .disconnect => some .disconnect
  | .handoff => if ready s then some .handoff else none
  | _ => none

@[coder_level 2] theorem wait (held : s.phase = .held r) (skip : close s x = none) :
    (react q s x).2.phase = .held r ∧ mark (react q s x).1 = none ∧
    (Steering.run (react q s x).2.notes).sent = (Steering.run s.notes).sent := by
  obtain ⟨notes,ph⟩ := s
  change ph = _ at held; subst ph
  cases x with
  | ack ok =>
    obtain ⟨a,b,_⟩ := advance q notes r ok
    exact ⟨a,by simp only [react]; split <;> rfl,b⟩
  | disconnect => contradiction
  | handoff => simp [close] at skip; simp [react,skip,mark]
  | _ => exact ⟨rfl,rfl,rfl⟩

@[coder_level 2] theorem retire (held : s.phase = .held r) (endAt : close s x = some h) :
    react q s x = (.retire h r,⟨s.notes,.paid h r⟩) ∧
    (h = .handoff → x = .handoff ∧ ready s = true) ∧
    (h = .disconnect → x = .disconnect) := by
  cases x <;> simp [close] at endAt
  · subst h; simp [react,held]
  · obtain ⟨ok,rfl⟩ := endAt; simp [react,held,ok]

-- No arrival assumptions: an unfinished finite prefix may end still owing
-- exactly this report. Otherwise locate the first effective raw exit.
@[coder_level 2] theorem cut (held : s.phase = .held r) (xs : List Input) :
    ((run q s xs).phase = .held r ∧ (trace q s xs).filterMap mark = [] ∧
      (Steering.run (run q s xs).notes).sent = (Steering.run s.notes).sent) ∨
    ∃ pre x rest how, xs = pre ++ x :: rest ∧ (run q s pre).phase = .held r ∧
      (trace q s pre).filterMap mark = [] ∧
      (Steering.run (run q s pre).notes).sent = (Steering.run s.notes).sent ∧
      close (run q s pre) x = some how := by
  induction xs generalizing s with
  | nil => exact .inl ⟨held,rfl,rfl⟩
  | cons x xs ih =>
    cases eq : close s x with
    | some h => exact .inr ⟨[],x,xs,h,rfl,held,rfl,rfl,eq⟩
    | none =>
      obtain ⟨a,b,c⟩ := wait q held eq
      rcases ih a with ⟨d,e,f⟩ | ⟨p,y,z,h,word,d,e,f,g⟩
      · exact .inl ⟨d,by simp [trace,b,e],f.trans c⟩
      · exact .inr ⟨x :: p,y,z,h,by rw [word]; rfl,d,by simp [trace,b,e],f.trans c,g⟩

@[coder_level 2] theorem stopped (notes : List Steering.Event) (how : Exit) (r : Receipt)
    (xs : List Input) :
    let s : State := ⟨notes,.sent how r⟩
    run q s xs = s ∧ (trace q s xs).filterMap mark = [] := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x _ ih => cases x <;> exact ih

@[coder_level 2] theorem later (notes : List Steering.Event) (how : Exit) (r : Receipt)
    (xs : List Input) :
    let s : State := ⟨notes,.paid how r⟩
    (run q s xs = s ∧ (trace q s xs).filterMap mark = []) ∨
    (run q s xs = ⟨notes,.sent how r⟩ ∧ (trace q s xs).filterMap mark = [.dispatch] ∧
      (fresh q how r).isSome = true ∧ Input.replace ∈ xs) := by
  intro s
  induction xs with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons x xs ih =>
    have pass (silent : react q s x = (.refuse,s)) :
        run q s (x :: xs) = run q s xs ∧
        (trace q s (x :: xs)).filterMap mark = (trace q s xs).filterMap mark := by
      simp [run,trace,silent]; rfl
    by_cases no : react q s x = (.refuse,s)
    · rw [(pass no).1,(pass no).2]
      exact ih.imp id fun a => ⟨a.1,a.2.1,a.2.2.1,List.mem_cons_of_mem _ a.2.2.2⟩
    · cases x <;> try exact (no rfl).elim
      have ok : (fresh q how r).isSome = true := by
        cases eq : (fresh q how r).isSome
        · exact (no (by simp [s,react,eq])).elim
        · rfl
      have hit : react q s .replace = (.dispatch,⟨notes,.sent how r⟩) := by simp [s,react,ok]
      obtain ⟨done,quiet⟩ := stopped q notes how r xs
      exact .inr ⟨by change run q (react q s .replace).2 xs = _; rw [hit]; exact done,
        by simp [trace,hit,mark,quiet],ok,by simp⟩

-- Session semantics are attached to the effect, including unmeasured
-- reports. The failed path parks only AFTER the original pending post.
@[coder_invariant, coder_level 3] def Paid (how : Exit) (r : Receipt) : Prop :=
  let a := payload how r
  let u := settled q how r
  a.call = r.call ∧
  Session.step q.cfg q.waiting (.post q.visit a) = some (Session.posted q.cfg q.waiting a) ∧
  Session.Balanced u ∧ u.bill = Accounting.record q.before.bill r.call ∧
  u.bill.calls = q.before.bill.calls + 1 ∧ u.goal.used = q.before.goal.used + r.amount.getD 0 ∧
  u.estimated = (q.before.estimated || !r.cacheMeasured || r.amount.isNone) ∧
  (∀ j b, Session.step q.cfg u (.post j b) = none) ∧
  (how = .disconnect → a.update = .progress ∧ fresh q how r = none ∧
    Session.ticket q.cfg u = none ∧ Session.nativeTicket q.cfg u = none)

@[coder_level 3] theorem pay (opened : Opened q) (how : Exit) (r : Receipt) : Paid q how r := by
  obtain ⟨post,_,bill,count,units,est,graph,native,no⟩ := FailureReport.settle q opened r
  cases how with
  | disconnect =>
    have ok := FailureReport.suffix q opened r (es := []) .nil
    exact ⟨rfl,post,ok.2.2.1,bill,count,units,est,no,fun _ =>
      ⟨rfl,by simp [fresh,Session.step,show Session.ticket q.cfg (settled q .disconnect r) = none from graph],
        graph,native⟩⟩
  | handoff =>
    obtain ⟨_,on,id,_,same⟩ := ResponsesPort.admission q opened
    have hit : Session.step q.cfg q.waiting (.post q.visit r) = some (settled q .handoff r) := by
      simp [Session.step,id,on,settled,payload]
    have reach : Reachable (Session.machine q.cfg) q.waiting := .next opened.1 opened.2
    have active := (Session.balanced q.cfg reach).1 on
    obtain ⟨_,_,_,eq⟩ := Session.sent q.cfg opened.2
    refine ⟨rfl,hit,Session.balanced q.cfg (.next reach hit),bill,count,?_,est,
      Session.no_duplicate_post q.cfg hit,fun h => nomatch h⟩
    change (Goal.settle q.waiting.goal r.amount r.update).used = _
    simp [Goal.settle,active]; rw [eq]; rfl

@[coder_level 3] theorem next (opened : Opened q) {u : Session.State}
    (sent : fresh q h r = some u) :
    h = .handoff ∧
    Session.Permit q.cfg (settled q h r) (.send (Session.fresh q.cfg (settled q h r))) ∧
    Session.fresh q.cfg (settled q h r) ≠ q.visit ∧
    u.bill = Accounting.record q.before.bill r.call ∧ u.pending = true ∧
    (∀ z, Session.step q.cfg u (.post q.visit z) = none) := by
  obtain ⟨_,_,_,bill,count,_,_,_,deny⟩ := pay q opened h r
  have how : h = .handoff := by
    cases h
    · rw [(deny rfl).2.1] at sent; contradiction
    · rfl
  obtain ⟨_,l,yes,rfl⟩ := Session.sent q.cfg sent
  have neq : Session.fresh q.cfg (settled q h r) ≠ q.visit := by
    have id := (ResponsesPort.admission q opened).1.1
    rw [id]; simp [Session.fresh,Session.key,count]
  refine ⟨how,(Session.ticket_spec q.cfg _ l yes).1,neq,bill,rfl,?_⟩
  intro z
  have diff : q.visit ≠ Session.fresh q.cfg (Session.dispatched (settled q h r) l) := Ne.symm neq
  simp [Session.step,diff]

@[coder_level 3] theorem locked (opened : Opened q) (r : Receipt) :
    (∀ id, Session.step q.cfg q.waiting (.send id) = none) ∧
    (∀ k t, ¬ ResponsesPort.Step q (ResponsesPort.queued q [] (.ok r)) (.issue k) t) ∧
    (∀ k t, ¬ ResponsesPort.Step q (ResponsesPort.queued q [] (.ok r)) (.launch k) t) := by
  have off := Session.blocked q.cfg q.waiting (.inl (ResponsesPort.admission q opened).2.1)
  refine ⟨fun id => by simp [Session.step,off],?_,?_⟩
  · rintro k ⟨_,_,_⟩ ⟨_,ch,_⟩; cases ch with | issue free => contradiction
  · rintro k ⟨_,_,_⟩ ⟨_,ch,_⟩; cases ch with | launch issued => simp [ResponsesPort.queued] at issued

-- On the measured subdomain, project the held terminal onto the existing
-- accounting port. This projection is indexed by the actual exit: the
-- caller cannot choose a different receipt at consumption.
open ResponsesPort in
@[coder_level 3] theorem custody (opened : Opened q) (how : Exit)
    (fit : Fits (.ok r)) :
    let k := key q []
    let a := payload how r
    let s := queued q [] (.ok a)
    let es := stage k (.ok a)
    ResponseCustody.Held q s k a es ∧ es.filterMap wire = [k] ∧
    es.filterMap localEvent = [] ∧
    Step q s (.consume k (.ok a)) (done q [] a) ∧
    (∀ j b t, Step q s (.consume j b) t → j = k ∧ b = .ok a ∧ t = done q [] a) ∧
    (done q [] a).live.bill = (settled q how r).bill ∧
    (∀ fs t, Trace q (done q [] a) fs t → t = done q [] a ∧ fs.filter PortHistory.effect = []) := by
  intro k a s es
  have ok : room q [] = true := (budget q []).mpr ⟨Nat.zero_le _,fun _ _ => Nat.zero_le _⟩
  have measured : Fits (.ok a) := by cases how <;> exact fit
  have held : ResponseCustody.Held q s k a es := ⟨opened,queue q opened ok measured,rfl⟩
  obtain ⟨_,_,hit,unique⟩ := ResponseCustody.consume q s k a held
  obtain ⟨_,_,_,silent,_,_,stop,_⟩ := ResponseCustody.origin q s k a held
  exact ⟨held,rfl,silent,hit,unique,by cases how <;> rfl,stop⟩

-- Normal handoff means success of the exchange already represented by
-- the steering word, not the invention of another continuation.
@[coder_level 2] def recovered (how : Exit) (notes : List Steering.Event) :=
  Steering.returned (Steering.run notes) (how == .handoff)

@[coder_level 2] theorem partition (how : Exit) (notes : List Steering.Event) :
    let c := Steering.run notes
    let used := Steering.consumed c (how == .handoff)
    let back := recovered how notes
    used.Nodup ∧ back.Nodup ∧ back.Pairwise (· < ·) ∧
    (∀ i, i ∈ used ∨ i ∈ back ↔ i < c.sent) ∧
    (∀ i ∈ back, i ∉ used) ∧
    (how = .disconnect → used = [] ∧ back = List.range c.sent ∧ back.length = c.sent) := by
  intro c used back
  have ordered : back.Pairwise (· < ·) := Steering.returned_in_order _ _
  exact ⟨Steering.once notes _,ordered.imp Nat.ne_of_lt,ordered,Steering.no_loss notes _,
    fun i hi => ((Steering.partition notes _ i).mp hi).2,fun e => by
      subst how; exact ⟨rfl,Steering.rollback c,(SigilDisconnect.ordered_once notes).2⟩⟩

@[coder_level 3] def current : Phase → Option Session.State
  | .paid how b => some (settled q how b)
  | .sent how b => fresh q how b
  | _ => some q.waiting

@[coder_level 1] def debit : Effect → Option Accounting.Call
  | .retire _ b => some b.call
  | _ => none

-- Fold original receipts independently of the actual post path. This
-- also checks the bill in the new waiting state after a replacement.
@[coder_level 3] theorem ledger (opened : Opened q) (notes : List Steering.Event) (xs : List Input) :
    let start : State := ⟨notes,.reading⟩
    let final := run q start xs
    let effects := (trace q start xs).filterMap mark
    ∃ u, current q final.phase = some u ∧
      u.bill = (effects.filterMap debit).foldl Accounting.record q.before.bill ∧
      (effects.filterMap debit).length ≤ 1 := by
  intro start final effects
  have ok : ∀ s : State, (∃ u, current q s.phase = some u) →
      ∃ u, current q (run q s xs).phase = some u := by
    induction xs with
    | nil => exact fun _ a => a
    | cons x xs ih =>
      intro s live
      apply ih (react q s x).2
      obtain ⟨ns,p⟩ := s
      cases p <;> cases x <;> simp only [react] <;>
        first | exact live | exact ⟨_,rfl⟩ | split <;> first | exact live | exact ⟨_,rfl⟩ |
          exact Option.isSome_iff_exists.mp (by assumption)
  obtain ⟨u,eq⟩ := ok start ⟨_,rfl⟩
  refine ⟨u,eq,?_⟩
  have word : effects = spine final.phase := history q start xs
  rw [word]
  change current q final.phase = some u at eq
  cases ph : final.phase <;> rw [ph] at eq
  case paid how b =>
    have same := Option.some.inj eq; subst u
    exact ⟨(pay q opened how b).2.2.2.1,Nat.le_refl 1⟩
  case sent how b => exact ⟨(next q opened eq).2.2.2.1,Nat.le_refl 1⟩
  all_goals
    have same := Option.some.inj eq; subst u
    exact ⟨(ResponsesPort.admission q opened).2.2.2.2,Nat.zero_le 1⟩

@[coder_level 2] theorem accepted (notes : List Steering.Event) (pre : List Input)
    (atRead : (run q ⟨notes,.reading⟩ pre).phase = .reading) (r : Receipt) :
    let start : State := ⟨notes,.reading⟩
    let past := pre ++ [.terminal (key q []) r]
    run q start past = ⟨(run q start pre).notes,.held r⟩ ∧
    (trace q start past).filterMap mark = [.take r] := by
  intro start past
  have yes : (run q start pre).phase = .reading := atRead
  have a : run q start past = ⟨(run q start pre).notes,.held r⟩ := by
    unfold past; rw [(append q start pre _).1]
    change (react q _ _).2 = _
    simp [react,yes]
  exact ⟨a,by have w := history q start past; rw [a] at w; exact w⟩

-- A raw prefix producing a held report has exactly one accepted frame
-- and no send. Locate that actual occurrence, not a later equal packet.
@[coder_level 2] theorem origin (notes : List Steering.Event) (xs : List Input)
    (held : (run q ⟨notes,.reading⟩ xs).phase = .held r) :
    ∃ pre rest, xs = pre ++ .terminal (key q []) r :: rest ∧
      (run q ⟨notes,.reading⟩ pre).phase = .reading ∧
      (trace q (run q ⟨notes,.reading⟩ (pre ++ [.terminal (key q []) r])) rest).filterMap mark = [] := by
  let start : State := ⟨notes,.reading⟩
  have word : (trace q start xs).filterMap mark = [.take r] := by
    have w := history q ⟨notes,.reading⟩ xs; rw [held] at w; exact w
  clear held
  suffices ∀ s : State, (trace q s xs).filterMap mark = [.take r] →
      ∃ pre rest, xs = pre ++ .terminal (key q []) r :: rest ∧
        (run q s pre).phase = .reading ∧
        (trace q (run q s (pre ++ [.terminal (key q []) r])) rest).filterMap mark = [] from
    this start word
  clear word
  induction xs with
  | nil => simp [trace]
  | cons x xs ih =>
    intro s w
    rw [trace,List.filterMap_cons] at w
    cases eq : mark (react q s x).1 <;> rw [eq] at w
    · obtain ⟨pre,rest,e,a,b⟩ := ih _ w
      exact ⟨x :: pre,rest,by rw [e]; rfl,a,b⟩
    · simp only [List.cons.injEq] at w
      obtain ⟨rfl,silent⟩ := w
      have shape : x = .terminal (key q []) r ∧ s.phase = .reading := by
        obtain ⟨ns,p⟩ := s
        cases p <;> cases x <;> simp only [react] at eq <;>
          (try split at eq) <;> simp [mark] at eq <;> simp_all
      rw [shape.1] at silent ⊢
      exact ⟨[],xs,rfl,shape.2,silent⟩

-- Every effect from an effective exit onwards. The successful dispatch
-- branch is backed by a fresh accepted Session edge, not just a marker.
@[coder_invariant, coder_level 3] def Closed (notes : List Steering.Event) (how : Exit)
    (r : Receipt) (last : State) (word : List Effect) : Prop :=
  last.notes = notes ∧ Paid q how r ∧
  (how = .disconnect → recovered how last.notes = List.range (Steering.run notes).sent ∧
    (recovered how last.notes).Nodup) ∧
  (∃ u, current q last.phase = some u ∧ u.bill = Accounting.record q.before.bill r.call) ∧
  ((last.phase = .paid how r ∧ word = [.take r,.retire how r]) ∨
   (how = .handoff ∧ last.phase = .sent how r ∧ word = [.take r,.retire how r,.dispatch] ∧
     ∃ u, fresh q how r = some u ∧ Session.fresh q.cfg (settled q how r) ≠ q.visit ∧
       (∀ z, Session.step q.cfg u (.post q.visit z) = none)))

@[coder_level 3] theorem once (opened : Opened q) (notes : List Steering.Event) (pre : List Input)
    (held : (run q ⟨notes,.reading⟩ pre).phase = .held r)
    (exit : close (run q ⟨notes,.reading⟩ pre) x = some h) (rest : List Input) :
    let start : State := ⟨notes,.reading⟩
    let ns := (run q start pre).notes
    Closed q ns h r (run q start (pre ++ x :: rest))
      ((trace q start (pre ++ x :: rest)).filterMap mark) := by
  intro start ns
  have word : (trace q start pre).filterMap mark = [.take r] := by
    have w := history q ⟨notes,.reading⟩ pre; rw [held] at w; exact w
  have edge : react q (run q start pre) x = (.retire h r,⟨ns,.paid h r⟩) := (retire q held exit).1
  have endEq : run q start (pre ++ x :: rest) = run q ⟨ns,.paid h r⟩ rest := by
    rw [(append q start pre _).1]; change run q (react q _ _).2 _ = _; rw [edge]
  have rollback : h = .disconnect → recovered h ns = List.range (Steering.run ns).sent ∧
      (recovered h ns).Nodup := by
    intro e; subst h; exact ⟨Steering.rollback _,(SigilDisconnect.ordered_once ns).1⟩
  rw [endEq,(append q start pre _).2,List.filterMap_append,word,trace,edge]
  change Closed q ns h r _ (.take r :: .retire h r ::
    (trace q ⟨ns,.paid h r⟩ rest).filterMap mark)
  have paid := pay q opened h r
  rcases later q ns h r rest with ⟨stay,quiet⟩ | ⟨sent,dispatch,ok,_⟩
  · rw [stay,quiet]
    exact ⟨rfl,paid,rollback,⟨_,rfl,paid.2.2.2.1⟩,.inl ⟨rfl,rfl⟩⟩
  · rw [sent,dispatch]
    obtain ⟨u,eq⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨how,_,id,bill,_,old⟩ := next q opened eq
    exact ⟨rfl,paid,rollback,⟨u,eq,bill⟩,.inr ⟨how,rfl,rfl,u,eq,id,old⟩⟩

-- Arbitrary history from a reading cut through receipt arrival, any
-- acknowledgement schedule, disconnect/handoff, and all later proposals.
@[coder_level 3] theorem joined (opened : Opened q) (notes : List Steering.Event)
    (pre : List Input) (atRead : (run q ⟨notes,.reading⟩ pre).phase = .reading)
    (r : Receipt) (xs : List Input) :
    let start : State := ⟨notes,.reading⟩
    let past := pre ++ [.terminal (key q []) r]
    let final := run q start (past ++ xs)
    let word := (trace q start (past ++ xs)).filterMap mark
    (final.phase = .held r ∧ word = [.take r] ∧ current q final.phase = some q.waiting ∧
      q.waiting.bill = q.before.bill ∧ ∀ id, Session.step q.cfg q.waiting (.send id) = none) ∨
    ∃ front x rest how, xs = front ++ x :: rest ∧
      let atExit := run q start (past ++ front)
      atExit.phase = .held r ∧ (trace q start (past ++ front)).filterMap mark = [.take r] ∧
      (Steering.run atExit.notes).sent = (Steering.run (run q start pre).notes).sent ∧
      (how = .handoff → x = .handoff ∧ ready atExit = true) ∧
      (how = .disconnect → x = .disconnect) ∧ Closed q atExit.notes how r final word := by
  intro start past final word
  obtain ⟨takenAt,_⟩ := accepted q notes pre atRead r
  have held : (run q start past).phase = .held r := congrArg State.phase takenAt
  rcases cut q held xs with ⟨still,_,_⟩ | ⟨front,y,rest,how,shape,a,_,c,d⟩
  · have owe : final.phase = .held r := by unfold final; rw [(append q start past xs).1]; exact still
    have w : word = spine final.phase := history q start _
    exact .inl ⟨owe,by rw [w,owe]; rfl,by rw [owe]; rfl,
      (ResponsesPort.admission q opened).2.2.2.2,(locked q opened r).1⟩
  · have pending : (run q start (past ++ front)).phase = .held r := by
      rw [(append q start past front).1]; exact a
    have endAt : close (run q start (past ++ front)) y = some how := by
      rw [(append q start past front).1]; exact d
    obtain ⟨_,hand,drop⟩ := retire q pending endAt
    refine .inr ⟨front,y,rest,how,shape,pending,?_,?_,hand,drop,?_⟩
    · have w := history q start (past ++ front); rw [pending] at w; exact w
    · rw [(append q start past front).1,c]; exact congrArg (fun s => (Steering.run s.notes).sent) takenAt
    · unfold final word; rw [shape,← List.append_assoc]; exact once q opened notes _ pending endAt rest

-- Text is provisional. With no terminal frame, a dropped exchange can
-- take the old socket-to-HTTP edge. This is another physical attempt,
-- not authority for another logical visit or evidence of free usage.
@[coder_level 2] theorem fragments (notes : List Steering.Event) (chunks : List String) :
    let s : State := ⟨notes,.reading⟩
    run q s (chunks.map Input.text) = s ∧ (trace q s (chunks.map Input.text)).filterMap mark = [] := by
  induction chunks with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ ih => exact ih

@[coder_level 3] theorem provisional (opened : Opened q) (notes : List Steering.Event)
    (chunks : List String) (prior : Option Transport.Backend) :
    let s : State := ⟨notes,.reading⟩
    let xs := chunks.map Input.text ++ [.disconnect,.replace]
    let endAt := run q s xs
    let fallback := [Transport.Event.submit,.reject].foldl Transport.step (Transport.start prior true)
    endAt = ⟨notes,.fallback⟩ ∧ (trace q s xs).filterMap mark = [.retry] ∧
    current q endAt.phase = some q.waiting ∧ q.waiting.bill = q.before.bill ∧
    q.waiting.pending = true ∧ fallback.phase = .http ∧ fallback.attempts = 2 ∧
    recovered .disconnect endAt.notes = List.range (Steering.run notes).sent := by
  intro s xs endAt fallback
  have eq : endAt = ⟨notes,.fallback⟩ := by
    unfold endAt xs; rw [(append q s _ _).1,(fragments q notes chunks).1]; rfl
  have w := history q s xs
  change _ = spine endAt.phase at w; rw [eq] at w
  obtain ⟨_,on,_,_,bill⟩ := ResponsesPort.admission q opened
  rw [eq]; exact ⟨rfl,w,rfl,bill,on,by cases prior <;> rfl,by cases prior <;> rfl,Steering.rollback _⟩

-- Look backwards from any accepted replacement, regardless of whether
-- the prefix was known in advance to contain a terminal frame.
@[coder_level 3] theorem before_send (opened : Opened q) (notes : List Steering.Event)
    (xs : List Input) :
    let start : State := ⟨notes,.reading⟩
    let s := run q start xs
    let word := (trace q start xs).filterMap mark
    let e := (react q s .replace).1
    (e = .retry → word = [] ∧ s.phase = .lost) ∧
    (e = .dispatch → ∃ b u, word = [.take b,.retire .handoff b] ∧ s.phase = .paid .handoff b ∧
      fresh q .handoff b = some u ∧ u.bill = Accounting.record q.before.bill b.call ∧
      Session.fresh q.cfg (settled q .handoff b) ≠ q.visit) := by
  intro start s word e
  have w : word = spine s.phase := history q start xs
  rw [w]; unfold e
  cases eq : s.phase <;> simp [react,eq,spine]
  case paid how b =>
    cases ok : fresh q how b with
    | none => simp
    | some u =>
      obtain ⟨rfl,_,ne,bill,_⟩ := next q opened ok
      simp [bill,ne,ok]

-- Unlike a bare count of observed usage events, even a terminal report
-- with incomplete telemetry retires a call. It does not become text.
@[coder_level 3] theorem missing (opened : Opened q) (how : Exit) (gap : r.amount = none) :
    let u := settled q how r
    u.bill.calls = q.before.bill.calls + 1 ∧ u.bill.complete = false ∧
    u.goal.used = q.before.goal.used ∧ u.estimated = true := by
  obtain ⟨_,_,_,bill,calls,used,est,_⟩ := pay q opened how r
  exact ⟨calls,by simp [bill,Accounting.record,Session.Receipt.call,gap],by simp [used,gap],
    by simp [est,gap]⟩

-- Before deciding whether the exchange succeeded, the report itself
-- lives unchanged in a generic Port. Separate from the measured accounting
-- projection above: no Fits premise and no preselection of update policy.
@[coder_level 1] def mail : Effect → List (Port.Event Key Receipt)
  | .take b => [.produce (key q []) b,.enqueue (key q []) b]
  | .retire _ b => [.consume (key q []) b]
  | _ => []

@[coder_level 1] def inbox (r : Receipt) : Port.State Key Receipt :=
  {slot := some (key q [],.answered r), queue := some (key q [],r), issued := 1}

@[coder_level 3] theorem awaiting (notes : List Steering.Event) (xs : List Input)
    (held : (run q ⟨notes,.reading⟩ xs).phase = .held r) :
    let k := key q []
    let es := [Port.Event.issue k,.launch k] ++
      ((trace q ⟨notes,.reading⟩ xs).filterMap mark).flatMap (mail q)
    PortHistory.Trace {} es (inbox q r) ∧ es.filterMap PortHistory.receipt = [] ∧
    (∀ j u, ¬ Port.Step (inbox q r) (.issue j) u) ∧
    (∀ j u, ¬ Port.Step (inbox q r) (.launch j) u) ∧
    (∀ j b u, Port.Step (inbox q r) (.consume j b) u →
      j = k ∧ b = r ∧ u = {issued := 1, retired := 1}) := by
  intro k es
  have w : (trace q ⟨notes,.reading⟩ xs).filterMap mark = [.take r] := by
    have p := history q ⟨notes,.reading⟩ xs; rw [held] at p; exact p
  have eq : es = [.issue k,.launch k,.produce k r,.enqueue k r] := by unfold es; rw [w]; rfl
  rw [eq]
  refine ⟨.cons (Port.Step.issue rfl) (.cons (Port.Step.launch rfl)
    (.cons (Port.Step.produce rfl) (.cons (Port.Step.enqueue rfl rfl) .nil))),rfl,?_,?_,?_⟩
  · intro j u step; cases step with | issue empty => contradiction
  · intro j u step; cases step with | launch wrong => simp [inbox] at wrong
  · intro j b u step; cases step with
    | consume same =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj same)
      exact ⟨rfl,rfl,rfl⟩

-- The actual history, including refused replacements, projects to one
-- raw cycle. Its consumed original and the ledger row must agree.
@[coder_level 3] theorem retired {notes : List Steering.Event} {last : State} {word : List Effect}
    (cutAt : Closed q notes h r last word) :
    let k := key q []
    let es := [Port.Event.issue k,.launch k] ++ word.flatMap (mail q)
    let t : Port.State Key Receipt := {issued := 1,retired := 1}
    es = PortHistory.cycle (k,r) ∧ PortHistory.Trace {} es t ∧ PortHistory.Balance {} es t ∧
    es.filterMap PortHistory.receipt = [(k,r)] ∧
    ∃ u, current q last.phase = some u ∧
      u.bill = ((es.filterMap PortHistory.receipt).map (fun p => p.2.call)).foldl
        Accounting.record q.before.bill := by
  intro k es t
  obtain ⟨_,_,_,account,shape⟩ := cutAt
  have eq : es = PortHistory.cycle (k,r) := by
    rcases shape with ⟨_,w⟩ | ⟨_,_,w,_⟩ <;> unfold es <;> rw [w] <;> rfl
  have path : PortHistory.Trace {} es t := by
    rw [eq]
    exact .cons (Port.Step.issue rfl) (.cons (Port.Step.launch rfl)
      (.cons (Port.Step.produce rfl) (.cons (Port.Step.enqueue rfl rfl)
        (.cons (Port.Step.consume rfl) .nil))))
  refine ⟨eq,path,PortHistory.balance PortHistory.empty path,?_,?_⟩
  · rw [eq]; rfl
  · rw [eq]; exact account

namespace Witness
open ResponsesPort.Controls (request answer opened)

@[coder_level 1] def start : State := ⟨[],.reading⟩
@[coder_level 1] def lead : List Input :=
  [.steer,.steer,.steer,.ack true,.ack false,.text "part"]
@[coder_level 1] def pending : List Steering.Event := [.send,.send,.send,.ack true,.ack false]
@[coder_level 1] def arrival := lead ++ [Input.terminal (key request []) answer]

@[coder_level 3] theorem reached :
    Opened request ∧ ResponsesPort.Fits (.ok answer) ∧
    run request start lead = ⟨pending,.reading⟩ ∧
    run request start arrival = ⟨pending,.held answer⟩ ∧
    (Steering.run pending).acknowledged = 2 ∧ (Steering.run pending).sent = 3 ∧
    ready (run request start arrival) = false ∧
    (trace request start arrival).filterMap mark = [.take answer] :=
  ⟨opened,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- A wrong attempt cannot occupy the slot. After capture even a correct
-- tag carrying a different payload, or a duplicate, cannot replace it.
@[coder_level 3] theorem refused (other : Receipt) :
    let wrong := Input.terminal (key request [0]) other
    let second := Input.terminal (key request []) other
    let held := run request start arrival
    let xs : List Input := [.replace,.handoff,.steer,second,.text "tail",.replace]
    react request (run request start lead) wrong = (.refuse,run request start lead) ∧
    run request held xs = held ∧ trace request held xs = List.replicate 6 .refuse ∧
    (∀ id, Session.step request.cfg request.waiting (.send id) = none) :=
  ⟨rfl,rfl,rfl,(locked request opened answer).1⟩

@[coder_level 3] theorem dropped :
    let xs := arrival ++ [.replace,.handoff,.disconnect,.ack true,.handoff,.disconnect,.replace]
    let u := settled request .disconnect answer
    run request start xs = ⟨pending,.paid .disconnect answer⟩ ∧
    (trace request start xs).filterMap mark = [.take answer,.retire .disconnect answer] ∧
    recovered .disconnect pending = [0,1,2] ∧
    u.bill.calls = 1 ∧ u.bill.priced = false ∧ u.goal.used = 27 ∧
    u.goal.status = .paused ∧ fresh request .disconnect answer = none ∧
    Paid request .disconnect answer :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,pay request opened _ _⟩

@[coder_level 3] theorem handed :
    let xs := arrival ++ [.replace,.handoff,.ack true,.handoff,.disconnect,.replace,.replace]
    let ns := pending ++ [.ack true]
    run request start xs = ⟨ns,.sent .handoff answer⟩ ∧
    (trace request start xs).filterMap mark = [.take answer,.retire .handoff answer,.dispatch] ∧
    ready ⟨ns,.held answer⟩ = true ∧ (Steering.run ns).accepted = [0,2] ∧
    recovered .handoff ns = [0,1,2] ∧ ns ++ [.next] = SigilQueue.events ∧
    Steering.consumed (Steering.run (ns ++ [.next])) true = [0,2] ∧
    ∃ u, fresh request .handoff answer = some u ∧ u.pending = true ∧ u.bill.calls = 1 ∧
      u.goal.used = 27 ∧ u.tickets.used.length = 2 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,SigilQueue.position_identity.1,_,rfl,rfl,rfl,rfl,rfl⟩

-- The same notes and provisional fragment do not identify accounting
-- custody. A policy based on the steering state alone must be wrong on
-- one of these two reachable cuts.
@[coder_level 3] theorem contrast :
    let plain := run request start (lead ++ [.disconnect])
    let billed := run request start (arrival ++ [.disconnect])
    plain.notes = billed.notes ∧ recovered .disconnect plain.notes = [0,1,2] ∧
    (react request plain .replace).1 = .retry ∧ (react request billed .replace).1 = .refuse ∧
    ¬ ∃ policy : Steering.Chain → Effect,
      policy (Steering.run plain.notes) = (react request plain .replace).1 ∧
      policy (Steering.run billed.notes) = (react request billed .replace).1 := by
  intro plain billed
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  rintro ⟨policy,take,deny⟩
  have wrong : Effect.retry = Effect.refuse := take.symm.trans deny
  contradiction

-- An earlier accepted continuation cannot turn a later socket failure
-- into a successful steering exchange. The terminal debit still stands.
@[coder_level 3] theorem prior (split : Bool) :
    let notes := SigilSteered.events split
    let xs := [Input.steer,.terminal (key request []) answer,.disconnect,.replace]
    let s : State := ⟨notes,.reading⟩
    let t := run request s xs
    Steering.consumed (Steering.run notes) true = [0,1,2] ∧
    t.phase = .paid .disconnect answer ∧ recovered .disconnect t.notes = [0,1,2,3] ∧
    (trace request s xs).filterMap mark = [.take answer,.retire .disconnect answer] ∧
    (settled request .disconnect answer).bill.calls = request.before.bill.calls + 1 := by
  cases split <;> exact ⟨(SigilSteered.all_once _).1,rfl,rfl,rfl,rfl⟩

end Witness
end Coder.System.SocketDebt
