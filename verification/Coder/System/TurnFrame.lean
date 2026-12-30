import Coder.System.Attempts
import Coder.System.Continuation

/-! Full foreground Session. A queue/cancel latch or a spent last ticket
stops new work, not the pending settlement. Keep *all* proposals in the
existing validator and locate the first post to the actual visit. A visit
matches an address, not the provenance of the supplied receipt. -/
namespace Coder.System.TurnFrame
open Session PendingInputs Continuation
open Attempts (run session select)

@[coder_level 0] def matching (k : Sigil.Visit) : Event → Option Receipt
  | .post j r => if j = k then some r else none
  | _ => none

variable {c : Config} {w : State} {es : List Event}

-- The queue projection of the accepted subword retains even repeated inputs.
@[coder_level 2] theorem inputs (reach : Reachable (machine c) w) (es : List Event) :
    (select .accepted (run (session c) w es).log).filterMap input = es.filterMap input := by
  induction es generalizing w with
  | nil => rfl
  | cons e es ih =>
    rw [Attempts.run,Attempts.checked _ (safe c) reach]
    rw [show (session c).eval w e = step c w e from rfl]
    cases hit : step c w e with
    | none =>
      have empty : input e = none := by cases e <;> simp_all [step,input]
      simpa only [select,List.filterMap_cons,empty,reduceCtorEq,↓reduceIte] using ih reach
    | some t =>
      have tail := ih (.next reach (show (machine c).step w e t from hit))
      simp only [select,List.filterMap_cons,↓reduceIte] at tail ⊢
      rw [tail]

@[coder_level 2] theorem quiet (reach : Reachable (machine c) w)
    (zero : Progress.count c w es = 0) :
    select .accepted (run (session c) w es).log = (es.filterMap input).map Input.event := by
  have empty := (Attempts.agrees c reach es).2.trans zero
  rw [List.countP_eq_length_filter,List.length_eq_zero_iff,List.filter_eq_nil_iff] at empty
  rw [← inputs reach es]
  generalize select .accepted (run (session c) w es).log = xs at *
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    have head := empty e (by simp)
    have tail := ih (fun x h => empty x (by simp [h]))
    cases e <;> simp [Progress.productive] at head
    all_goals simp only [List.filterMap_cons,input,List.map_cons,Input.event]; rw [← tail]

-- Before the matching post, even arbitrary proposed sends and stale posts
-- leave the original debt intact. No stop hypothesis is needed here.
@[coder_level 2] theorem waiting (pending : w.pending = true)
    (miss : es.findSome? (matching (fresh c w)) = none) :
    es.foldl (Progress.attempt c) w = latched w (es.filterMap input) ∧
    Progress.count c w es = 0 := by
  induction es generalizing w with
  | nil => simp [latched,Progress.count]
  | cons e es ih =>
    rw [List.findSome?_eq_none_iff] at miss
    have head := miss e (by simp)
    have tail : es.findSome? (matching (fresh c w)) = none :=
      List.findSome?_eq_none_iff.mpr fun x h => miss x (by simp [h])
    cases e with
    | send k => simpa [Progress.count,Progress.attempt,List.filterMap_cons,input,step,ticket,pending] using ih pending tail
    | post k r =>
      have ne : k ≠ fresh c w := by simpa [matching] using head
      simpa [Progress.count,Progress.attempt,List.filterMap_cons,input,step,ne] using ih pending tail
    | enqueue =>
      simpa [Progress.count,Progress.attempt,Progress.productive,input,step,latched] using
        ih (w := {w with queued := true}) pending tail
    | cancel =>
      simpa [Progress.count,Progress.attempt,Progress.productive,input,step,latched] using
        ih (w := {w with cancelled := true}) pending tail

-- A spent ticket is visible before the last charge increments bill.calls.
@[coder_level 3] theorem halt (reach : Reachable (machine c) w) (pending : w.pending = true)
    (stop : w.queued ∨ w.cancelled ∨ w.tickets.left = 0) (r : Receipt) :
    Progress.Denial c (posted c w r) := by
  rcases stop with q | x | last
  · exact .queued q
  · exact .cancelled x
  · obtain ⟨_,⟨_,total⟩,_,used,_⟩ := (safe c).reachable reach
    apply Progress.Denial.turns
    change c.limit ≤ w.bill.calls + 1
    simp only [pending,Bool.toNat_true] at used
    omega

-- Separate first-match discovery on the proposal word from validation.
-- The winning posting is at its original proposal index, not its rank
-- among the accepted events. The suffix can contain any later proposals.
@[coder_level 3] theorem locate (reach : Reachable (machine c) w) (pending : w.pending = true)
    {r : Receipt} (hit : es.findSome? (matching (fresh c w)) = some r) :
    ∃ xs ys, es = xs ++ .post (fresh c w) r :: ys ∧
      xs.findSome? (matching (fresh c w)) = none ∧
      let p := latched w (xs.filterMap input)
      let e := Event.post (fresh c w) r
      let u := posted c p r
      let a := run (session c) w es
      Permit c p e ∧ a.log[xs.length]? = some ⟨p,e,.accepted,u⟩ ∧
      Delivery.Settled c ⟨u,0⟩ ∧ a.state = (run (session c) u ys).state ∧
      select .accepted a.log = (xs.filterMap input).map Input.event ++
        e :: select .accepted (run (session c) u ys).log := by
  obtain ⟨xs,e,ys,rfl,win,prior⟩ := List.findSome?_eq_some_iff.mp hit
  cases e <;> simp [matching] at win
  obtain ⟨rfl,rfl⟩ := win
  rename_i r
  have miss := List.findSome?_eq_none_iff.mpr prior
  obtain ⟨frame,zero⟩ := waiting pending miss
  let p := latched w (xs.filterMap input)
  let e := Event.post (fresh c w) r
  let u := posted c p r
  have eq : (run (session c) w xs).state = p := (Attempts.agrees c reach xs).1.trans frame
  have pre : Reachable (machine c) p := eq ▸ (Attempts.safety (session c) (safe c) reach xs).reach
  have pay : step c p e = some u := by simp [e,step,p,latched,pending,fresh,u]
  have checked : Attempts.check (session c) p e = ⟨p,e,.accepted,u⟩ := by
    rw [Attempts.checked _ (safe c) pre,show (session c).eval p e = step c p e from rfl,pay]
  have atIndex := (Attempts.position (session c) w xs e ys).1
  rw [eq,checked] at atIndex
  refine ⟨xs,ys,rfl,miss,(safe c).dispatch pre (show (machine c).step p e u from pay),atIndex,
    Delivery.from_post c pre pay 0,?_⟩
  change (run (session c) w (xs ++ e :: ys)).state = _ ∧
    select .accepted (run (session c) w (xs ++ e :: ys)).log = _
  rw [Attempts.append,eq,Attempts.run,checked]
  have q := quiet reach zero
  simp only [select,List.filterMap_append,List.filterMap_cons,↓reduceIte] at q ⊢
  rw [q]
  exact ⟨rfl,rfl⟩

@[coder_level 1] theorem latches (s : State) (xs ys : List Input) :
    latched (latched s xs) ys = latched s (xs ++ ys) := by
  simp [latched,Bool.or_assoc]

@[coder_level 1] theorem passive (xs : List Input) :
    (xs.map Input.event).filter Progress.productive = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [Input.event,Progress.productive,ih]

-- If the winning receipt closes admission, compute the full endpoint
-- and ordered accepted subword, including latches after the posting.
@[coder_level 3] theorem paid (reach : Reachable (machine c) w) (pending : w.pending = true)
    {q : Receipt} (hit : es.findSome? (matching (fresh c w)) = some q)
    (deny : Progress.Denial c (posted c w q)) :
    let a := run (session c) w es
    a.state = latched (posted c w q) (es.filterMap input) ∧
    (select .accepted a.log).filter Progress.productive = [.post (fresh c w) q] := by
  obtain ⟨xs,ys,rfl,_,_,_,settled,tail,accepted⟩ := locate reach pending hit
  have lock := latch_denial c (posted c w q) (xs.filterMap input) deny
  obtain ⟨state,zero⟩ := only_inputs c _ ys settled lock
  constructor
  · rw [tail,(Attempts.agrees c settled.1 ys).1,state]
    change latched (latched (posted c w q) (xs.filterMap input)) (ys.filterMap input) = _
    rw [latches,List.filterMap_append,List.filterMap_cons]; rfl
  · rw [accepted,quiet settled.1 zero,List.filter_append,passive,List.filter_cons,passive]; rfl

-- No accepted send anywhere. The only possible productive event is the
-- first matching post, even if a different receipt is proposed later.
@[coder_level 3] theorem drain (reach : Reachable (machine c) w) (pending : w.pending = true)
    (stop : w.queued ∨ w.cancelled ∨ w.tickets.left = 0) (es : List Event) :
    let a := run (session c) w es
    let win := es.findSome? (matching (fresh c w))
    a.state = latched (win.elim w (posted c w)) (es.filterMap input) ∧
    (select .accepted a.log).filter Progress.productive = win.toList.map (Event.post (fresh c w)) ∧
    (select .accepted a.log).filterMap input = es.filterMap input := by
  dsimp only
  cases hit : es.findSome? (matching (fresh c w)) with
  | none =>
    obtain ⟨state,zero⟩ := waiting pending hit
    refine ⟨(Attempts.agrees c reach es).1.trans state,?_,inputs reach es⟩
    rw [quiet reach zero,passive]; rfl
  | some q =>
    obtain ⟨state,one⟩ := paid reach pending hit (halt reach pending stop q)
    exact ⟨state,one,inputs reach es⟩

variable {s u : State} {r : Turns.Round} {xs : List (Option Nat)}

-- The send used one ticket, not a fresh allowance. At *any* subsequent
-- proposal cut, the only possible change to the previous bill is the
-- observed winning receipt. With no match its eventual post remains legal.
@[coder_level 3] theorem frame (h : Issued c s r xs w u)
    (stop : xs ≠ [] ∨ w.tickets.left = 0) (es : List Event) :
    let t := (run (session c) w es).state
    let win := es.findSome? (matching (fresh c s))
    let events := xs.map latch ++ es.filterMap input
    t.goal.objective = s.goal.objective ∧ t.goal.budget = s.goal.budget ∧
    t.goal.turn = s.goal.turn + 1 ∧ t.tickets = w.tickets ∧ t.tickets.left + 1 = s.tickets.left ∧
    t.bill = (win.toList.map Receipt.call).foldl Accounting.record s.bill ∧
    t.queued = decide (.enqueue ∈ events) ∧ t.cancelled = decide (.cancel ∈ events) ∧
    (∀ k, step c t (.send k) = none) ∧
    (∀ graph os js q, advance c graph ⟨t,os,js⟩ q = ⟨t,os,js⟩) ∧
    (match win with
     | none => t.pending = true ∧ tools t = [.read,.update] ∧
         ∀ q, Permit c t (.post (fresh c s) q) ∧
           step c t (.post (fresh c s) q) = some (posted c t q)
     | some q => Frozen c (posted c w q) t) := by
  have lock : w.queued ∨ w.cancelled ∨ w.tickets.left = 0 := by
    rw [h.waiting.queued,h.waiting.cancelled]
    rcases stop with ne | last
    · cases xs with
      | nil => contradiction
      | cons x xs => cases x <;> simp [latch]
    · exact .inr (.inr last)
  have state := (drain h.waiting.reach h.waiting.pending lock es).1
  rw [h.waiting.key] at state
  have reach := (Attempts.safety (session c) (safe c) h.waiting.reach es).reach
  rw [state] at reach ⊢
  have goal := h.goal
  have obj0 : w.goal.objective = s.goal.objective := by rw [goal]
  have budget0 : w.goal.budget = s.goal.budget := by rw [goal]
  have turn0 : w.goal.turn = s.goal.turn + 1 := by rw [goal]
  have bill := h.waiting.bill
  have bits := h.waiting.queued
  have cancel := h.waiting.cancelled
  cases found : es.findSome? (matching (fresh c s)) with
  | none =>
    let t := latched w (es.filterMap input)
    rw [found] at reach
    have wait : t.pending = true := h.waiting.pending
    have held : fresh c t = fresh c s := h.waiting.key
    have shut := blocked c t (.inl wait)
    have native : nativeTicket c t = none := (native_agrees c reach).symm.trans shut
    refine ⟨obj0,budget0,turn0,rfl,h.debit,bill,?_,?_,fun k => ?_,fun graph os js q => ?_,
      wait,h.scopeKept.2.1,fun q => ?_⟩
    · simp [latched,bits]
    · simp [latched,cancel]
    · change step c t _ = none; simp [step,shut]
    · change advance c graph ⟨t,os,js⟩ q = ⟨t,os,js⟩; simp [advance,shut,native]
    · have pay : step c t (.post (fresh c s) q) = some (posted c t q) := by simp [step,wait,held]
      exact ⟨(safe c).dispatch reach (show (machine c).step t (.post (fresh c s) q) _ from pay),pay⟩
  | some q =>
    have pay : step c w (.post (fresh c w) q) = some (posted c w q) := by simp [step,h.waiting.pending]
    have ready := Delivery.from_post c h.waiting.reach pay 0
    have deny := halt h.waiting.reach h.waiting.pending lock q
    have frozen := (freeze c ready deny es).1
    rw [(only_inputs c _ es ready deny).1] at frozen
    obtain ⟨obj,budget,_⟩ := Goal.model_cannot_rewrite w.goal q.amount q.update
    refine ⟨obj.trans obj0,budget.trans budget0,
      ?_,rfl,h.debit,?_,?_,?_,(frozen.stopped 0).send,frozen.noReplay,frozen⟩
    · change (Goal.settle w.goal q.amount q.update).turn = _
      unfold Goal.settle; split <;> exact turn0
    · exact congrArg (fun l => Accounting.record l q.call) bill
    · simp [latched,posted,bits]
    · simp [latched,posted,cancel]

-- Compare to the controller replay only when the actual first matching
-- receipt is the one used in that replay. The stop can arise at settlement
-- (e.g. cap equality), not necessarily before it. Text labels are supplied
-- only for a handoff at the final cut, not inferred from enqueue flags.
@[coder_level 4] theorem confirmed {opening : Receipt} {rs : List Turns.Round}
    (past : Prefix c opening rs s) (h : Issued c s r xs w u)
    (hit : es.findSome? (matching (fresh c s)) = some r.receipt)
    (deny : Progress.Denial c u) (graph : Bool) :
    let t := (run (session c) w es).state
    let a := play c graph opening (rs ++ [r])
    Frozen c u t ∧ t = latched a.state (xs.map latch ++ es.filterMap input) ∧
    a.journal = log rs ++ [30,20] ∧ a.journal.count 10 = 1 ∧
    a.offers = [2] ++ rs.map (fun _ => 2) ++ [2] ∧ tools w = [.read,.update] ∧
    t.bill = Accounting.record s.bill r.receipt.call ∧
    t.goal.objective = c.objective ∧ t.goal.budget = c.budget ∧
    t.tickets.left + (1 + rs.length + 1) = c.limit ∧
    ∀ more, es.filterMap input = more.map latch →
      let draft := routeDraft t (text (xs ++ more))
      draft.editor ++ draft.ordinary = text (xs ++ more) ∧
      (if none ∈ xs ++ more then draft.editor = text (xs ++ more) ∧ draft.ordinary = []
       else draft.editor = [] ∧ draft.ordinary = text (xs ++ more)) := by
  intro t a
  have eq : posted c w r.receipt = u := Option.some.inj
    (((h.exclusive _ r.receipt).2.1.mpr rfl).symm.trans h.post)
  rw [← h.waiting.key] at hit
  have lock : Progress.Denial c (posted c w r.receipt) := by rw [eq]; exact deny
  have state : t = latched u (es.filterMap input) := by
    rw [← eq]; exact (paid h.waiting.reach h.waiting.pending hit lock).1
  have frozen : Frozen c u t := by
    rw [state,← (only_inputs c _ es (h.outcome.settled 0) deny).1]
    exact (freeze c (h.outcome.settled 0) deny es).1
  obtain ⟨result,offers,journal,users,_,obj,budget,left⟩ := extend c past h graph
  refine ⟨frozen,?_,journal,users,offers,h.scopeKept.2.1,frozen.bill.trans h.outcome.ledger,
    ?_,?_,?_,?_⟩
  · rw [state,← latches,result]
  · rw [frozen.goal,obj]
  · rw [frozen.goal,budget]
  · rw [frozen.tickets,left]
  · intro more labels
    have original : latched (Turns.next c s r) (xs.map latch) = u := (h.replay true [] [10]).1
    have final : t = latched (Turns.next c s r) ((xs ++ more).map latch) := by
      rw [state,labels,List.map_append,← latches,original]
    rw [final]
    exact (keep_text c (xs ++ more) (PendingInputs.continuation c s r _ past.ready h.delivered)).2

-- A host without the settled-window premise is not a dispatch proof.
-- Immediately after a valid continuation the last ticket is gone but
-- the previous call count still passes the raw host's arithmetic test.
@[coder_level 4] theorem unsettled :
    let cfg := Delivery.config 2
    let a := (Delivery.answer 2 false).session
    let b := Turns.Round.mk 1 (Delivery.success cfg ⟨a,1⟩) (measured .progress)
    ∃ w t, Issued cfg a b [] w t ∧ w.tickets.left = 0 ∧
      ¬ Delivery.Settled cfg ⟨w,2⟩ ∧
      Turns.Delivered cfg w ⟨2,Delivery.success cfg ⟨w,2⟩,b.receipt⟩ ∧
      ticket cfg w = none ∧ (∀ k, step cfg w (.send k) = none) ∧
      step cfg w (.post (fresh cfg a) b.receipt) = some t ∧
      ∀ es : List Event, Frozen cfg t (es.foldl (Progress.attempt cfg) t) := by
  intro cfg a b
  have ready : Delivery.Settled cfg ⟨a,1⟩ := Delivery.witnesses.1
  have host : Turns.Delivered cfg a b := ⟨Delivery.witnesses.2.1,by simp [b,Delivery.success]⟩
  obtain ⟨w,h⟩ := issue cfg a b [] ready host
  have one : a.tickets.left = 1 := rfl
  have debit := h.debit
  have last : w.tickets.left = 0 := by omega
  have allowed : SigilGoal.allowed w.goal (gate cfg w) = true := by
    simp only [SigilGoal.allowed,gate,spent,h.goal,h.waiting.bill,h.waiting.queued,h.waiting.cancelled]
    rfl
  have postedEq := Option.some.inj (((h.exclusive _ b.receipt).2.1.mpr rfl).symm.trans h.post)
  have deny := halt h.waiting.reach h.waiting.pending (.inr (.inr last)) b.receipt
  rw [postedEq] at deny
  refine ⟨w,_,h,last,?_,Turns.enabled cfg w 2 _ allowed,blocked cfg w (.inl h.waiting.pending),
    fun k => (h.exclusive k b.receipt).1,h.post,fun es => (h.stopped (.inr deny) es).1⟩
  intro bad
  have idle : w.pending = false := bad.2.1
  simp [h.waiting.pending] at idle

-- Wrong owner at the right serial, attempted reissue, repeated queue,
-- competing same-key posts, then cancellation and another send attempt.
@[coder_level 0] def race (k : Sigil.Visit) (a b : Receipt) : List Event :=
  [.post {k with frame := k.frame + 1} b,.send k,.enqueue,.post k a,.post k b,
   .cancel,.enqueue,.send {k with serial := k.serial + 1}]

-- Equal billed charges, different protected quotes. Switching the payloads
-- on the *two matching* proposals changes the protected total. Address
-- integrity cannot establish which reply the provider really supplied.
open Continuation.Demo in
@[coder_level 4] theorem collision (graph : Bool) :
    let k := fresh cfg b
    let good := race k third.receipt (Demo.paid 3000)
    let swapped := race k (Demo.paid 3000) third.receipt
    let u := latched d [.enqueue]
    ∃ w, Issued cfg b third [some 41] w u ∧
      let x := run (session cfg) w good
      let y := run (session cfg) w swapped
      (select .accepted x.log).filter Progress.productive = [.post k third.receipt] ∧
      (select .accepted x.log).filterMap input = [.enqueue,.cancel,.enqueue] ∧
      (select .accepted y.log).filter Progress.productive = [.post k (Demo.paid 3000)] ∧
      x.state.bill.cost = y.state.bill.cost ∧ spent x.state = some 7000 ∧ spent y.state = some 8000 ∧
      Frozen cfg u x.state ∧
      (routeDraft x.state [.text 41,.text 52,.text 41]).editor = [.text 41,.text 52,.text 41] ∧
      (play cfg graph (Demo.paid 2000) [second,third]).journal.count 10 = 1 := by
  intro k good swapped u
  obtain ⟨w,h,_,_⟩ := positive.2 [some 41]
  have stop : Progress.Denial cfg u := .queued rfl
  have hit : good.findSome? (matching k) = some third.receipt := rfl
  obtain ⟨frozen,_,_,users,_,_,_,_,_,_,textKept⟩ := confirmed positive.1 h hit stop graph
  have restored := (textKept [some 52,none,some 41] rfl).2
  rw [ite_eq_left (by simp)] at restored
  have lock : w.queued = true := h.waiting.queued
  have source := h.waiting.key
  change fresh cfg w = k at source
  obtain ⟨_,yes,inputsKept⟩ := drain h.waiting.reach h.waiting.pending (.inl lock) good
  obtain ⟨other,alternate,_⟩ := drain h.waiting.reach h.waiting.pending (.inl lock) swapped
  have changeQuote : swapped.findSome? (matching k) = some (Demo.paid 3000) := rfl
  rw [source,hit] at yes
  rw [source,changeQuote] at other alternate
  have bill : (run (session cfg) w swapped).state.bill = Accounting.record b.bill (Demo.paid 3000).call := by
    rw [other]; exact congrArg (fun l => Accounting.record l (Demo.paid 3000).call) h.waiting.bill
  refine ⟨w,h,yes,inputsKept,alternate,?_,?_,?_,frozen,restored.1,users⟩
  · rw [frozen.bill,bill]; rfl
  · rw [spent,frozen.bill]; rfl
  · rw [spent,bill]; rfl

end Coder.System.TurnFrame
