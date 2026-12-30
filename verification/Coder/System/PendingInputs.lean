import Coder.System.GoalResume
import Coder.System.Turns

/-! Inputs observed *after* a logical send, before a matching reply is posted.
Each step is visible, even a repeated inhibitor. The flags record presence,
not a FIFO. No transport completion or physical-send atomicity is assumed. -/
namespace Coder.System.PendingInputs
open Session

@[coder_level 0] inductive Input | enqueue | cancel deriving DecidableEq

@[coder_level 0] def Input.event : Input → Event
  | .enqueue => .enqueue
  | .cancel => .cancel

-- Independent prediction for the endpoint of an ordered input prefix.
@[coder_level 1] def latched (s : State) (xs : List Input) : State :=
  {s with queued := s.queued || decide (.enqueue ∈ xs),
          cancelled := s.cancelled || decide (.cancel ∈ xs)}

variable (c : Config)

@[coder_level 1] abbrev Runs := Execution (machine c) (fun e => [e])

@[coder_level 1] theorem cons_iff (s : State) (e : Event) (es : List Event) (u : State) :
    Runs c s (e :: es) u ↔ ∃ t, step c s e = some t ∧ Runs c t es u := by
  constructor
  · intro run
    cases run with
    | cons hit tail => exact ⟨_,hit,tail⟩
  · rintro ⟨t,hit,tail⟩
    exact .cons (e := e) hit tail

-- A suffix is arbitrary: the prediction agrees with the actual steps at
-- every cut, not just at a final call count or after sorting the inputs.
@[coder_level 2] theorem inputs (s : State) (xs : List Input) (es : List Event) (u : State) :
    Runs c s (xs.map Input.event ++ es) u ↔ Runs c (latched s xs) es u := by
  induction xs generalizing s with
  | nil => simp [latched]
  | cons x xs ih =>
    rw [List.map_cons,List.cons_append,cons_iff]
    cases x <;> simp [Input.event,step,ih,latched]

@[coder_level 2] theorem endpoint (s : State) (xs : List Input) (u : State) :
    Runs c s (xs.map Input.event) u ↔ u = latched s xs := by
  have h := inputs c s xs [] u
  rw [List.append_nil] at h
  rw [h]
  constructor
  · intro run; cases run; rfl
  · rintro rfl; exact .nil

@[coder_level 2] theorem reachable {s t : State} {es : List Event} (reach : Reachable (machine c) s)
    (run : Runs c s es t) : Reachable (machine c) t := by
  induction run with
  | nil => exact reach
  | cons hit _ ih => exact ih (.next reach hit)

@[coder_invariant, coder_level 3] structure Waiting (s : State) (id : Sigil.Visit)
    (xs : List Input) (w : State) : Prop where
  reach : Reachable (machine c) w
  pending : w.pending = true
  key : fresh c w = id
  head : w.tickets.used.head? = some id
  bill : w.bill = s.bill
  used : w.goal.used = s.goal.used
  queued : w.queued = decide (.enqueue ∈ xs)
  cancelled : w.cancelled = decide (.cancel ∈ xs)

theorem waiting {s t : State} {id : Sigil.Visit} (reach : Reachable (machine c) s)
    (send : step c s (.send id) = some t) (xs : List Input) :
    Runs c t (xs.map Input.event) (latched t xs) ∧ Waiting c s id xs (latched t xs) := by
  have run := (endpoint c t xs _).mpr rfl
  have live := reachable c (.next reach (show (machine c).step s (.send id) t from send)) run
  obtain ⟨rfl,l,grant,rfl⟩ := sent c send
  obtain ⟨⟨_,_,_,_,_,_,queue,cancel,_⟩,_,_,visits⟩ := ticket_spec c s l grant
  exact ⟨run,live,rfl,rfl,by simp [latched,dispatched,visits],rfl,rfl,
    by simp [latched,dispatched,queue],by simp [latched,dispatched,cancel]⟩

-- In particular no actual input step can undo a previous true bit.
theorem prefixes {s t w u : State} {id : Sigil.Visit} (reach : Reachable (machine c) s)
    (send : step c s (.send id) = some t) (xs ys : List Input)
    (first : Runs c t (xs.map Input.event) w) (last : Runs c w (ys.map Input.event) u) :
    Waiting c s id xs w ∧ Waiting c s id (xs ++ ys) u ∧
    (w.queued = true → u.queued = true) ∧ (w.cancelled = true → u.cancelled = true) := by
  have both : Runs c t ((xs ++ ys).map Input.event) u := by
    rw [List.map_append,inputs,← (endpoint c t xs w).mp first]
    exact last
  refine ⟨by rw [(endpoint c t xs w).mp first]; exact (waiting c reach send xs).2,
    by rw [(endpoint c t _ u).mp both]; exact (waiting c reach send _).2,?_⟩
  rw [(endpoint c w ys u).mp last]
  simp [latched]
  exact ⟨Or.inl,Or.inl⟩

-- All successful delivery traces are excluded, even without requiring
-- the final host phase or assuming the trace has the canonical shape.
@[coder_invariant, coder_level 3] def Blocked (s : State) : Prop :=
  ticket c s = none ∧ nativeTicket c s = none ∧
  (∀ id, step c s (.send id) = none) ∧
  ∀ v es q, Execution (Delivery.host c ⟨s,v⟩) Delivery.records .pending es q →
    (.ask,.sent) ∉ es

@[coder_level 2] theorem no_round {s : State} (stop : Blocked c s) (r : Turns.Round) :
    ¬ Turns.Delivered c s r := fun host => stop.2.2.2 r.view _ _ host.1 host.2

theorem inhibited {s : State} {view : Nat} (settled : Delivery.Settled c ⟨s,view⟩)
    (stop : s.queued = true ∨ s.cancelled = true) : Blocked c s := by
  have graph := blocked c s (by grind)
  have native := (native_agrees c settled.1).symm.trans graph
  refine ⟨graph,native,fun id => by simp [step,graph],?_⟩
  intro v es q run sent
  obtain ⟨_,_,reach,hit⟩ := Turns.callback c _ (.start rfl) run sent
  have ready : Delivery.Settled c ⟨s,v⟩ := settled
  obtain ⟨_,_,send,_⟩ := Delivery.send_authorized c _ ready reach hit
  simp [step,graph] at send

-- The original visit remains exclusive even when a signal is repeated.
@[coder_level 2] theorem exclusive {s w : State} {id : Sigil.Visit} {xs : List Input}
    (h : Waiting c s id xs w) (other : Sigil.Visit) (r : Receipt) :
    step c w (.send other) = none ∧
    (step c w (.post other r) = some (posted c w r) ↔ other = id) ∧
    (other ≠ id → step c w (.post other r) = none) := by
  simp [step,ticket,h.pending,h.key]

-- The trace includes send and post as well as every intervening input.
@[coder_invariant, coder_level 3] structure Outcome (s : State) (id : Sigil.Visit)
    (xs : List Input) (r : Receipt) (u : State) : Prop where
  run : Runs c s (.send id :: (xs.map Input.event ++ [.post id r])) u
  settled : ∀ v, Delivery.Settled c ⟨u,v⟩
  balance : Balanced u
  ledger : u.bill = Accounting.record s.bill r.call
  calls : u.bill.calls = s.bill.calls + 1
  units : u.goal.used = s.goal.used + r.amount.getD 0
  queued : u.queued = decide (.enqueue ∈ xs)
  cancelled : u.cancelled = decide (.cancel ∈ xs)
  duplicate : ∀ key extra, step c u (.post key extra) = none
  denied : xs ≠ [] → Blocked c u

theorem settlement {s t : State} {id : Sigil.Visit} (reach : Reachable (machine c) s)
    (send : step c s (.send id) = some t) (xs : List Input) (r : Receipt) :
    let w := latched t xs
    let u := posted c w r
    step c w (.post id r) = some u ∧ Outcome c s id xs r u := by
  intro w u
  have h : Waiting c s id xs w := (waiting c reach send xs).2
  have post : step c w (.post id r) = some u := (exclusive c h id r).2.1.mpr rfl
  have settled := Delivery.from_post c h.reach post
  have live := (balanced c h.reach).1 h.pending
  have ledger : u.bill = Accounting.record s.bill r.call := by rw [← h.bill]; rfl
  refine ⟨post,?_,settled,balanced c (settled 0).1,ledger,by rw [ledger]; rfl,
    ?_,h.queued,h.cancelled,no_duplicate_post c post,?_⟩
  · apply (cons_iff c _ _ _ _).mpr
    exact ⟨t,send,(inputs c t xs _ _).mpr (.cons (e := Event.post id r) post .nil)⟩
  · simp [u,posted,Goal.settle,live,h.used]
  · intro nonempty
    apply inhibited c (settled 0)
    change w.queued = true ∨ w.cancelled = true
    rw [h.queued,h.cancelled]
    cases xs with
    | nil => contradiction
    | cons a xs => cases a <;> simp

-- Conversely, an observed execution of this shape cannot settle to a
-- different state. No assumptions on the intermediate endpoints are needed.
theorem actual {s u : State} {id : Sigil.Visit} {r : Receipt} (reach : Reachable (machine c) s)
    (xs : List Input) (run : Runs c s (.send id :: (xs.map Input.event ++ [.post id r])) u) :
    Outcome c s id xs r u := by
  obtain ⟨t,send,tail⟩ := (cons_iff c _ _ _ _).mp run
  obtain ⟨v,hit,done⟩ := (cons_iff c _ _ _ _).mp ((inputs c t xs _ u).mp tail)
  obtain ⟨post,result⟩ := settlement c reach send xs r
  cases done
  rw [post] at hit
  cases hit
  exact result

-- Even a prefix ending just after delivery cannot report a reminder.
theorem no_reminder {s u : State} {id : Sigil.Visit} {r : Receipt} {xs : List Input}
    (out : Outcome c s id xs r u) (someInput : xs ≠ []) (v owner : Nat)
    {es q} (run : Execution (Delivery.host c ⟨u,v⟩) Delivery.records .pending es q) :
    (.deliver owner,.reminder) ∉ es := by
  let w : Delivery.Window := ⟨u,v⟩
  have settled : Delivery.Settled c w := out.settled v
  have exclude {p q es} (reach : Reachable (Delivery.host c w) p)
      (trace : Execution (Delivery.host c w) Delivery.records p es q) :
      (.deliver owner,.reminder) ∉ es := by
    induction trace with
    | nil => simp
    | @cons a e b rest z hit _ ih =>
      simp only [Delivery.records,List.singleton_append,List.mem_cons]
      rintro (rfl | later)
      · have permit := (Delivery.refines c w settled).dispatch
          (Delivery.protocol_safe c w settled) reach hit
        obtain ⟨_,_,_,l,grant⟩ := permit
        have graph := (out.denied someInput).1
        simp [w,graph] at grant
      · exact ih (.next reach hit) later
  exact exclude (.start rfl) run

-- Start with the actual host execution, not an assumed ticket. Inputs
-- change only the two latches relative to the input-free Turns result.
theorem continuation (s : State) (r : Turns.Round) (xs : List Input)
    (start : Delivery.Settled c ⟨s,r.view⟩) (host : Turns.Delivered c s r) :
    Outcome c s (fresh c s) xs r.receipt (latched (Turns.next c s r) xs) := by
  obtain ⟨_,_,l,grant,_,send,post,_⟩ := Turns.admitted c s r start host
  have eq : Turns.next c s r = posted c (dispatched s l) r.receipt := by
    simp [Turns.next,advance,grant,post]
  rw [eq]
  exact (settlement c start.1 send xs r.receipt).2

-- Same reachable, active goal and identical receipt. No budget, status,
-- or spending stop masks either inhibitor. Repetitions are real steps.
@[coder_level 4] theorem witnesses :
    let cfg := fixture 100
    let s := (advance cfg true {state := initial cfg} (measured .progress)).state
    let r := Turns.Round.mk 17 (Delivery.success cfg ⟨s,17⟩) (measured .progress)
    let u := Turns.next cfg s r
    Delivery.Settled cfg ⟨s,17⟩ ∧ Turns.Delivered cfg s r ∧
    (∀ xs, Outcome cfg s (fresh cfg s) xs r.receipt (latched u xs)) ∧
    u.goal.status = .active ∧ u.goal.used = 54 ∧ u.bill.calls = 2 ∧
    (ticket cfg u).isSome = true ∧ (nativeTicket cfg u).isSome = true ∧
    Turns.Delivered cfg u ⟨18,Delivery.success cfg ⟨u,18⟩,measured .complete⟩ ∧
    Blocked cfg (latched u [.enqueue]) ∧ Blocked cfg (latched u [.cancel]) ∧
    Blocked cfg (latched u [.cancel,.enqueue,.cancel]) ∧
    Blocked cfg (latched u [.enqueue,.cancel,.enqueue]) := by
  intro cfg s r u
  have start : Delivery.Settled cfg ⟨s,17⟩ := Turns.witnesses.1
  let b := Turns.Round.mk 18 (Delivery.success cfg ⟨u,18⟩) (measured .complete)
  have chain : Turns.Chain cfg s 17 [r,b] := Turns.witnesses.2.1
  cases chain with
  | cons _ host tail =>
    cases tail with
    | cons _ next _ =>
      have all := fun xs => continuation cfg s r xs start host
      have done : Delivery.Settled cfg ⟨u,18⟩ := (all []).settled 18
      obtain ⟨_,_,l,grant,_⟩ := Turns.admitted cfg u b done next
      have native := (native_agrees cfg done.1).symm.trans grant
      exact ⟨start,host,all,rfl,rfl,rfl,by rw [grant]; rfl,by rw [native]; rfl,next,
        (all [.enqueue]).denied (by decide),(all [.cancel]).denied (by decide),
        (all [.cancel,.enqueue,.cancel]).denied (by decide),
        (all [.enqueue,.cancel,.enqueue]).denied (by decide)⟩

open Session GoalResume

/- An interrupted transport with NO usage result is a run exit, not a
zero-cost reply or a final view. This projection retains only the recorded
ledger. It says nothing about external spend for a lost physical request.
The parked state is a disk boundary (Consistent), not a live Session state. -/
def exitRun (w : State) (models : List Nat) : Saved :=
  ⟨{w with goal := Goal.reopen w.goal, pending := false, view := none},0,models⟩

-- Closing the run discards its unfinished visit without forging a reply.
-- The stopped run has no new send or post capability. An explicit new
-- run may reset cancellation, but never silently discard a queued item.
theorem interrupted (c : Config) {s t : State} {id : Sigil.Visit}
    (reach : Reachable (machine c) s) (send : step c s (.send id) = some t)
    (xs : List Input) (cancelled : .cancel ∈ xs) (models : List Nat)
    (history : models.length = s.bill.calls) :
    let w := latched t xs
    let p := exitRun w models
    Runs c s (.send id :: xs.map Input.event) w ∧
    Consistent c p ∧ p.state.goal.status = .paused ∧ p.state.goal.used = s.goal.used ∧
    p.state.bill = s.bill ∧ p.state.estimated = s.estimated ∧ p.state.cancelled = true ∧
    p.state.queued = decide (.enqueue ∈ xs) ∧ p.state.view = none ∧
    (∀ key extra, step c p.state (.post key extra) = none) ∧
    (∀ key, step c p.state (.send key) = none) := by
  intro w p
  obtain ⟨trace,h⟩ := waiting c reach send xs
  have tokens := balanced c h.reach
  have live := tokens.1 h.pending
  have park : Goal.reopen w.goal = {w.goal with status := .paused} := by simp [Goal.reopen,w,live]
  have stop : p.state.goal.status = .paused := by simp [p,exitRun,park]
  have latch : p.state.cancelled = true := h.cancelled.trans (decide_eq_true cancelled)
  have none := blocked c p.state (.inr (.inr (.inl latch)))
  have valid := ((safe c).reachable h.reach).1
  have same : t.estimated = s.estimated := by obtain ⟨_,_,_,rfl⟩ := sent c send; rfl
  refine ⟨.cons (e := .send id) send trace,⟨rfl,?_,?_,?_⟩,stop,?_,h.bill,same,latch,
    h.queued,rfl,by simp [step,p,exitRun],fun key => by simp [step,none]⟩
  · simp [p,exitRun,park,GoalValid,show w.goal.objective = c.objective from valid.1,
      show w.goal.budget = c.budget from valid.2.1]
  · simp only [p,exitRun,park]; exact ⟨by simp,tokens.2⟩
  · change models.length = 0 + (latched t xs).bill.calls
    rw [h.bill,history,Nat.zero_add]
  · simp only [p,exitRun,park]; exact h.used

-- Only an explicit submission under a new run may use this bridge. The
-- queue remains inhibited until the interactive owner handles that input.
@[coder_level 0] def release (p : Saved) : Saved := {p with state := {p.state with cancelled := false}}

theorem manual (c : Config) (p : Saved) (graph : Bool) (model : Nat) (r : Receipt)
    (ok : Consistent c p) :
    let t := submit c graph (release p) model r
    Consistent c t ∧ t.state.queued = p.state.queued ∧
    (p.state.queued = true → t = release p) ∧
    (t = release p ∨ (Permit c (reset c (release p)) (.send (fresh c (reset c (release p)))) ∧
       t.models = p.models ++ [model] ∧ calls t = calls p + 1 ∧
       t.state.goal.used = p.state.goal.used + r.amount.getD 0)) := by
  have valid : Consistent c (release p) := ⟨ok.1,ok.2.1,⟨ok.2.2.1.1,ok.2.2.1.2⟩,ok.2.2.2⟩
  obtain ⟨done,sent⟩ := preserve c graph (release p) model r valid
  refine ⟨done,?_,?_,?_⟩
  · rw [submit_eq]; cases ticket c (reset c (release p)) <;> rfl
  · intro queued
    rw [submit_eq,blocked c (reset c (release p)) (.inr (.inl queued))]
  · exact sent.imp_right fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

@[coder_level 4] theorem exit_witness (graph : Bool) :
    let cfg := fixture 100
    let t := dispatched (initial cfg) ⟨cfg.limit - 1,[fresh cfg (initial cfg)]⟩
    let p := exitRun (latched t [.cancel]) []
    let q := exitRun (latched t [.cancel,.enqueue]) []
    let new := {cfg with run := cfg.run + 1}
    let r := measured .progress
    let u := submit new graph (release p) 0 r
    Consistent cfg p ∧ p.state.goal.status = .paused ∧ calls p = 0 ∧
      u.state.goal.used = 27 ∧ calls u = 1 ∧
      submit new graph (release q) 0 r = release q := by
  intro cfg t p q new r u
  have init : Reachable (machine cfg) (initial cfg) :=
    .start ⟨rfl,by simp [cfg,fixture,Admissible,Option.mem_def]⟩
  have send : step cfg (initial cfg) (.send (fresh cfg (initial cfg))) = some t := rfl
  have clean := (interrupted cfg init send [.cancel] (by simp) [] rfl).2
  have busy := (interrupted cfg init send [.cancel,.enqueue] (by simp) [] rfl).2
  refine ⟨clean.1,clean.2.1,rfl,?_,?_,(manual new q graph 0 r busy.1).2.2.1 rfl⟩
  · unfold u; rw [submit_eq]; rfl
  · unfold u; rw [submit_eq]; rfl

end Coder.System.PendingInputs
