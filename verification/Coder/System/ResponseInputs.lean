import Coder.System.ResponsesPort
import Coder.System.PendingInputs

/-! A single actual send. The ResponsesPort child erases inputs; the live
Session projection does not. Only a positive poll at an issued slot arms
launch. A sampled cancellation between poll and launch revokes that arm.
No atomicity between sampling and an external socket write is asserted. -/
namespace Coder.System.ResponseInputs
open ResponsesPort (Request Key Reply Opened)
open PendingInputs (Input latched)

@[coder_level 1] structure State where
  base : ResponsesPort.State
  inputs : List Input := []
  arm : Option Key := none

@[coder_level 1] inductive Event where
  | sample (x : Input)
  | poll (k : Key)
  | op (e : ResponsesPort.Event)

@[coder_level 1] def live (s : State) := latched s.base.live s.inputs
@[coder_level 1] def start (q : Request) : State := {base := ResponsesPort.start q}

@[coder_level 0] def transport : Event → Option ResponsesPort.Event
  | .op e => some e
  | _ => none
@[coder_level 0] def signal : Event → Option Input
  | .sample x => some x
  | _ => none
@[coder_level 1] def front : Event → Option Session.Event
  | .sample x => some x.event
  | .poll _ => none
  | .op e => ResponsesPort.localEvent e

@[coder_level 1] def add (s : State) (x : Input) : State :=
  {s with inputs := s.inputs ++ [x], arm := if x = .cancel then none else s.arm}

-- Launch checks the one-shot arm, not a second assumed observation.
-- In particular, neither producing nor paying has a cancellation guard.
@[coder_level 1] def gate (s : State) : ResponsesPort.Event → Prop
  | .issue _ => (live s).cancelled = false
  | .launch k => s.arm = some k
  | _ => True

variable (q : Request)
@[coder_level 3] inductive Step : State → Event → State → Prop where
  | input {s} (x) : (live s).pending = true → Step s (.sample x) (add s x)
  | poll {s k} : s.base.io.slot = some (k,.issued) → (live s).cancelled = false →
      Step s (.poll k) {s with arm := some k}
  | op {s b e} : gate s e → ResponsesPort.Step q s.base e b →
      Step s (.op e) ⟨b,s.inputs,none⟩

@[coder_invariant, coder_level 3] def Armed (s : State) :=
  ∀ k, s.arm = some k → s.base.io.slot = some (k,.issued) ∧ (live s).cancelled = false

@[coder_invariant, coder_level 3] structure Valid (s : State) : Prop where
  child : ResponsesPort.Valid q s.base
  actual : Reachable (Session.machine q.cfg) (live s)
  grant : Armed s

@[coder_level 3] def Allowed (s : State) (e : Event) : Prop :=
  Coupled.Granted (ResponsesPort.system q) s.base (transport e) ∧
  Coupled.Granted (Session.machine q.cfg) (live s) (front e) ∧
  match e with
  | .sample _ => (live s).pending = true
  | .poll k => s.base.io.slot = some (k,.issued) ∧ (live s).cancelled = false
  | .op (.issue _) => (live s).cancelled = false
  | .op (.launch k) => s.arm = some k ∧ (live s).cancelled = false ∧
      (live s).pending = true ∧ (live s).tickets.used.head? = some k.visit
  | _ => True

@[coder_level 3] def system : Machine State Event :=
  ⟨fun s => Opened q ∧ s = start q,Step q,Valid q,Allowed q⟩
@[coder_level 2] abbrev Trace := Execution (system q) (fun e => [e])

variable {s t u : State} {k : Key} {r : Session.Receipt} {e : Event} {es fs : List Event}

@[coder_level 2] def child : Projection (system q) (ResponsesPort.system q) where
  state := State.base
  event := transport
  start := by rintro _ ⟨opened,rfl⟩; exact ⟨opened,rfl⟩
  simulate := by intro _ _ _ h; cases h with
    | op _ hit => exact hit
    | _ => rfl

@[coder_level 2] def channel := (child q).compose (ResponsesPort.channel q)

@[coder_level 1] theorem latch (s : State) (x : Input) :
    Session.step q.cfg (live s) x.event = some (live (add s x)) := by
  cases x <;> simp [Session.step,Input.event,live,add,latched]

-- A post commutes with these two latches, even if both are present.
@[coder_level 3] theorem simulate (h : Step q s e t) :
    Coupled.Move (Session.machine q.cfg) (live s) (front e) (live t) := by
  cases h with
  | input x _ => exact latch q _ x
  | poll => rfl
  | @op b a _ hit =>
    have m := hit.2.2.1
    change Coupled.Move _ _ (ResponsesPort.localEvent a) _
    cases g : ResponsesPort.localEvent a with
    | none =>
      rw [g] at m
      change b.live = s.base.live at m
      exact congrArg (fun x => latched x s.inputs) m
    | some f =>
      cases a <;> try contradiction
      case consume =>
        rename_i j reply _
        cases reply with
        | busy => contradiction
        | ok r =>
          cases g
          change Session.step q.cfg s.base.live (.post j.visit r) = some b.live at m
          change Session.step q.cfg (live s) (.post j.visit r) = some (latched b.live s.inputs)
          simp [Session.step] at m
          rw [← m.2]
          change (if s.base.live.pending && j.visit == Session.fresh q.cfg s.base.live then
            some (Session.posted q.cfg (live s) r) else none) = _
          simp only [m.1.1,m.1.2,BEq.rfl,Bool.and_self,↓reduceIte]
          rfl

@[coder_level 3] theorem safe : Safe (system q) := by
  constructor
  · rintro _ ⟨opened,rfl⟩
    have h : ResponsesPort.Valid q (ResponsesPort.start q) :=
      (ResponsesPort.safe q).initial _ ⟨opened,rfl⟩
    exact ⟨h,by simpa [live,start,latched] using h.reach,by simp [Armed,start]⟩
  intro s e t v h
  change Valid q s at v
  change Step q s e t at h
  have m := simulate q h
  have paid := Coupled.granted (Session.safe q.cfg) ((Session.safe q.cfg).reachable v.actual) m
  have actual : Reachable (Session.machine q.cfg) (live t) := by
    cases g : front e with
    | none => rw [g] at m; change live t = live s at m; rw [m]; exact v.actual
    | some f => rw [g] at m; exact .next v.actual (e := f) m
  have base : Coupled.Granted (ResponsesPort.system q) s.base (transport e) ∧
      ResponsesPort.Valid q t.base := by
    cases h with
    | op _ hit => exact (ResponsesPort.safe q).transition _ _ _ v.child hit
    | _ => exact ⟨trivial,v.child⟩
  refine ⟨⟨base.1,paid,?_⟩,base.2,actual,?_⟩
  · cases h with
    | input _ p => exact p
    | poll slot ok => exact ⟨slot,ok⟩
    | @op b a check hit =>
      cases a with
      | issue => exact check
      | launch k =>
        have auth : ResponsesPort.Authority q s.base k :=
          ((ResponsesPort.safe q).transition _ _ _ v.child hit).1.2.2
        exact ⟨check,(v.grant k check).2,auth.2.1,auth.2.2.1⟩
      | _ => trivial
  · cases h with
    | input x =>
      cases x with
      | cancel => simp [Armed,add]
      | enqueue =>
        intro j token
        have old := v.grant j token
        exact ⟨old.1,by simpa [live,latched,add] using old.2⟩
    | poll slot ok => intro k a; cases a; exact ⟨slot,ok⟩
    | op => simp [Armed]

@[coder_level 2] theorem append (left : Trace q s es t) (right : Trace q t fs u) :
    Trace q s (es ++ fs) u := by
  induction left with
  | nil => exact right
  | cons step _ ih => exact .cons step (ih right)

@[coder_level 2] theorem split (h : Trace q s (es ++ fs) t) :
    ∃ u, Trace q s es u ∧ Trace q u fs t := by
  induction es generalizing s with
  | nil => exact ⟨s,.nil,h⟩
  | cons e es ih =>
    cases h with
    | cons hit tail =>
      obtain ⟨u,a,b⟩ := ih tail
      exact ⟨u,.cons hit a,b⟩

@[coder_level 3] theorem project (h : Trace q s es t) :
    ResponsesPort.Trace q s.base (es.filterMap transport) t.base ∧
    PortHistory.Trace s.base.io (es.filterMap transport) t.base.io ∧
    t.inputs = s.inputs ++ es.filterMap signal ∧
    PendingInputs.Runs q.cfg (live s) (es.filterMap front) (live t) := by
  have tr : ResponsesPort.Trace q s.base (es.filterMap transport) t.base := Coupled.project (child q) h
  refine ⟨tr,(ResponsesPort.project q tr).1,?_⟩
  clear tr
  induction h with
  | nil => exact ⟨by simp,.nil⟩
  | @cons x a y xs z h _ ih =>
    obtain ⟨inputs,run⟩ := ih
    constructor
    · rw [inputs]; cases h <;> simp only [List.singleton_append,List.filterMap_cons,signal,add,List.append_assoc]
    · have m := simulate q h
      cases g : front a with
      | none =>
        rw [g] at m; change live y = live x at m
        simpa [List.filterMap_cons,g,m] using run
      | some f =>
        rw [g] at m
        simpa [List.filterMap_cons,g] using Execution.cons (e := f) m run

@[coder_level 3] theorem waiting (v : Valid q s) (pending : (live s).pending = true) :
    live s = latched q.waiting s.inputs ∧
    PendingInputs.Waiting q.cfg q.before q.visit s.inputs (live s) := by
  have eq : live s = latched q.waiting s.inputs :=
    congrArg (fun l => latched l s.inputs) (v.child.frozen pending)
  rw [eq]
  exact ⟨rfl,(PendingInputs.waiting q.cfg v.child.opened.1 v.child.opened.2 _).2⟩

@[coder_level 3] theorem prefixes (opened : Opened q) (run : Trace q (start q) (es ++ fs) t) :
    ∃ u, Trace q (start q) es u ∧ Trace q u fs t ∧ Valid q u ∧
      PortHistory.Balance {} (es.filterMap transport) u.base.io ∧
      PortHistory.Balance u.base.io (fs.filterMap transport) t.base.io ∧
      u.inputs = es.filterMap signal ∧
      PendingInputs.Runs q.cfg q.before (.send q.visit :: es.filterMap front) (live u) ∧
      (live u).tickets = q.waiting.tickets ∧
      (live u).bill.calls = q.before.bill.calls +
        ((es.filterMap transport).filterMap ResponsesPort.localEvent).length ∧
      ((es.filterMap transport).filterMap ResponsesPort.localEvent).length ≤ 1 ∧
      (∀ k f, u.base.io.slot = some (k,f) →
        PendingInputs.Waiting q.cfg q.before q.visit (es.filterMap signal) (live u) ∧
        ResponsesPort.Authority q u.base k ∧ ResponsesPort.Classified f) := by
  obtain ⟨u,pre,post⟩ := split q run
  have init : (system q).init (start q) := ⟨opened,rfl⟩
  have v : Valid q u := (safe q).reachable (pre.reachable (.start init))
  obtain ⟨base,left,inputs,actual⟩ := project q pre
  have first := (ResponsesPort.safe q).initial _ ⟨opened,rfl⟩
  have calls : u.base.live.tickets = q.waiting.tickets ∧
      u.base.live.bill.calls = q.before.bill.calls +
        ((es.filterMap transport).filterMap ResponsesPort.localEvent).length ∧
      ((es.filterMap transport).filterMap ResponsesPort.localEvent).length ≤ 1 := by
    rcases ResponsesPort.posting q first base with ⟨no,eq⟩ | ⟨r,_,one,_,eq,paid,_⟩
    · simp [no,eq,ResponsesPort.start,(ResponsesPort.admission q opened).2.2.2.2]
    · rw [paid,eq,one]; exact ⟨rfl,rfl,Nat.le_refl 1⟩
  have src : live (start q) = q.waiting := by simp [live,start,ResponsesPort.start,latched]
  rw [src] at actual
  have observed : u.inputs = es.filterMap signal := inputs
  refine ⟨u,pre,post,v,PortHistory.balance PortHistory.empty left,
    PortHistory.balance v.child.channel (project q post).2.1,observed,
    .cons (e := .send q.visit) opened.2 actual,calls.1,calls.2.1,calls.2.2,?_⟩
  intro j f slot
  obtain ⟨right,fits⟩ := v.child.slot _ _ slot
  have auth := ResponsesPort.authorized q v.child right
  exact ⟨observed ▸ (waiting q v auth.2.1).2,auth,fits⟩

-- Cancellation is sticky in the actual pending history, not a premise
-- about the final state or a property of the input-erasing child.
@[coder_level 3] theorem stopped (v : Valid q s) (cancelled : .cancel ∈ s.inputs) (j : Key) :
    ¬ Allowed q s (.op (.launch j)) ∧
    (∀ t, ¬ Step q s (.op (.launch j)) t) ∧
    (∀ t, ¬ Step q s (.op (.issue j)) t) ∧ (∀ t, ¬ Step q s (.poll j) t) := by
  have on : (live s).cancelled = true := by simp [live,latched,cancelled]
  have no : ¬ Allowed q s (.op (.launch j)) := fun h => Bool.false_ne_true (h.2.2.2.1.symm.trans on)
  exact ⟨no,fun _ h => no ((safe q).transition _ _ _ v h).1,
    fun _ h => Bool.false_ne_true (((safe q).transition _ _ _ v h).1.2.2.symm.trans on),
    fun _ h => Bool.false_ne_true (((safe q).transition _ _ _ v h).1.2.2.2.symm.trans on)⟩

@[coder_level 3] theorem no_launch (v : Valid q s) (cancelled : .cancel ∈ s.inputs)
    (h : Trace q s es t) :
    .cancel ∈ t.inputs ∧ (es.filterMap transport).filterMap ResponsesPort.wire = [] := by
  induction h with
  | nil => exact ⟨cancelled,rfl⟩
  | @cons x a y xs z hit _ ih =>
    have carry : .cancel ∈ y.inputs := by
      cases hit <;> simp [add,cancelled]
    obtain ⟨mem,none⟩ := ih ((safe q).transition _ _ _ v hit).2 carry
    refine ⟨mem,?_⟩
    cases a with
    | sample | poll => exact none
    | op b =>
      cases b with
      | launch j => exact ((stopped q v cancelled j).2.1 _ hit).elim
      | _ => exact none

@[coder_level 3] theorem cancellation (opened : Opened q)
    (run : Trace q (start q) (es ++ .sample .cancel :: fs) t) :
    ∃ u, Trace q (start q) es u ∧ Step q u (.sample .cancel) (add u .cancel) ∧
      Trace q (add u .cancel) fs t ∧ (add u .cancel).base = u.base ∧
      (add u .cancel).arm = none ∧ (live t).cancelled = true ∧
      (fs.filterMap transport).filterMap ResponsesPort.wire = [] := by
  obtain ⟨u,left,right⟩ := split q run
  have v := (safe q).reachable (left.reachable (.start ⟨opened,rfl⟩))
  cases right with
  | cons hit tail =>
    cases hit with
    | input _ p =>
      have h : Step q u (.sample .cancel) (add u .cancel) := .input _ p
      obtain ⟨mem,no⟩ := no_launch q ((safe q).transition _ _ _ v h).2 (by simp [add]) tail
      exact ⟨u,left,h,tail,rfl,rfl,by simp [live,latched,mem],no⟩

-- Once posted, even a valid repeated observation is outside this pending
-- window. Only rejected proposals can remain in its transport suffix.
@[coder_level 3] theorem retired (v : Valid q s) (off : (live s).pending = false)
    (run : Trace q s es t) : t = s ∧ es.filterMap front = [] ∧
    (es.filterMap transport).filter PortHistory.effect = [] := by
  have free : s.base.io.slot = none := by
    cases h : s.base.io.slot with
    | none => rfl
    | some pair =>
      have on := (ResponsesPort.authorized q v.child (v.child.slot _ _ h).1).2.1
      exact (Bool.false_ne_true (off.symm.trans on)).elim
  have empty : s.arm = none := by
    cases h : s.arm with
    | none => rfl
    | some j => have := (v.grant j h).1; rw [free] at this; contradiction
  induction run with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | @cons x a y xs z step _ ih =>
    cases step with
    | input _ on => exact (Bool.false_ne_true (off.symm.trans on)).elim
    | poll slot => rw [free] at slot; contradiction
    | op _ hit =>
      obtain ⟨rfl,j,r,rfl⟩ := ResponsesPort.stopped q v.child (.inl off) hit
      have eq : State.mk x.base x.inputs none = x := by rw [← empty]
      rw [eq] at ih
      exact ih v off free empty

@[coder_level 3] theorem paid (v : Valid q s)
    (hit : Step q s (.op (.consume k (.ok r))) t) :
    s.base.io.queue = some (k,.ok r) ∧ k.visit = q.visit ∧ ResponsesPort.Fits (.ok r) ∧
    Session.Permit q.cfg (live s) (.post k.visit r) ∧
    Session.step q.cfg (live s) (.post q.visit r) = some (live t) ∧
    t.inputs = s.inputs ∧ t.base.io.slot = none ∧ t.base.io.queue = none ∧
    (live t).pending = false ∧ PendingInputs.Outcome q.cfg q.before q.visit s.inputs r (live t) := by
  have allow := ((safe q).transition _ _ _ v hit).1
  have child : ResponsesPort.Allowed q s.base (.consume k (.ok r)) := allow.1
  have mail := child.1.2
  have key := (v.child.slot _ _ child.1.1).1.2.1
  have actual : Session.step q.cfg (live s) (.post k.visit r) = some (live t) := simulate q hit
  rw [key] at actual
  have same := (waiting q v child.2.2.1.2.1).1
  have link := PendingInputs.settlement q.cfg v.child.opened.1 v.child.opened.2 s.inputs r
  have eq : live t = Session.posted q.cfg (latched q.waiting s.inputs) r := by
    rw [same] at actual
    exact Option.some.inj (actual.symm.trans link.1)
  refine ⟨mail,key,child.2.2.2,allow.2.1,actual,?_,?_,?_,by rw [eq]; rfl,by rw [eq]; exact link.2⟩
  · cases hit; rfl
  all_goals
    cases hit with
    | @op b _ _ base =>
      obtain ⟨l,d,i⟩ := b
      have h : Port.Step s.base.io (.consume k (.ok r)) i := base.2.1
      cases h; rfl

-- Derive the matching discharge, without borrowing launch permission.
@[coder_level 3] theorem payable (v : Valid q s) (mail : s.base.io.queue = some (k,.ok r)) :
    ∃ t, Step q s (.op (.consume k (.ok r))) t ∧
      PendingInputs.Outcome q.cfg q.before q.visit s.inputs r (live t) := by
  have right := (v.child.slot _ _ (v.child.channel.2 _ _ mail)).1
  obtain ⟨_,on,fresh,_⟩ := ResponsesPort.admission q v.child.opened
  have post : Session.step q.cfg s.base.live (.post k.visit r) =
      some (Session.posted q.cfg s.base.live r) := by
    simp [Session.step,right.1,right.2.1,on,fresh]
  let b : ResponsesPort.State := ⟨Session.posted q.cfg s.base.live r,s.base.delays,
    {s.base.io with slot := none,queue := none,retired := s.base.io.retired+1}⟩
  have step : Step q s (.op (.consume k (.ok r))) ⟨b,s.inputs,none⟩ :=
    .op trivial ⟨trivial,.consume mail,post,by simp [b,ResponsesPort.delay]⟩
  have result := paid q v step
  exact ⟨_,step,result.2.2.2.2.2.2.2.2.2⟩

-- Custody can stutter through samples and rejections. A queued answer
-- excludes all competing effective operations, not just another payment.
@[coder_level 3] theorem held (v : Valid q s) (mail : s.base.io.queue = some (k,.ok r))
    (step : Step q s e t) : e = .op (.consume k (.ok r)) ∨
    (t.base = s.base ∧ (∃ x, e = .sample x) ∨
      t.base = s.base ∧ ∃ j p, e = .op (.reject j p)) := by
  have slot := v.child.channel.2 _ _ mail
  cases step with
  | input x => exact .inr (.inl ⟨rfl,x,rfl⟩)
  | poll phase => simp [slot] at phase
  | @op b a g hit =>
    have allow : Port.Allowed s.base.io a := ((ResponsesPort.safe q).transition _ _ _ v.child hit).1.1
    cases a with
    | consume j p =>
      have eq := mail.symm.trans allow.2
      cases eq; exact .inl rfl
    | reject j p =>
      obtain ⟨l,d,i⟩ := b
      obtain ⟨_,ch,m,w⟩ := hit
      change Port.Step s.base.io (.reject j p) i at ch
      change l = s.base.live at m
      change d = s.base.delays ++ [] at w
      cases ch; subst l; simp only [List.append_nil] at w; subst d
      exact .inr (.inr ⟨rfl,j,p,rfl⟩)
    | _ => simp [Port.Allowed,mail,slot] at allow

@[coder_level 3] theorem custody (v : Valid q s) (mail : s.base.io.queue = some (k,.ok r))
    (h : Trace q s es t) :
    (t.base = s.base ∧ t.base.io.queue = some (k,.ok r) ∧
      (es.filterMap transport).filter PortHistory.effect = [] ∧
      ∃ u, Step q t (.op (.consume k (.ok r))) u ∧
        PendingInputs.Outcome q.cfg q.before q.visit t.inputs r (live u)) ∨
    ((es.filterMap transport).filter PortHistory.effect = [.consume k (.ok r)] ∧
      t.base.io.slot = none ∧ t.base.io.queue = none ∧
      PendingInputs.Outcome q.cfg q.before q.visit t.inputs r (live t)) := by
  induction h with
  | nil => exact .inl ⟨rfl,mail,rfl,payable q v mail⟩
  | @cons x a y xs z hit tail ih =>
    have next := ((safe q).transition _ _ _ v hit).2
    rcases held q v mail hit with rfl|alternatives
    · obtain ⟨_,_,_,_,_,same,slot,free,off,out⟩ := paid q v hit
      obtain ⟨rfl,_,none⟩ := retired q next off tail
      exact .inr ⟨congrArg (List.cons (Port.Event.consume k (Reply.ok r))) none,slot,free,by rw [same]; exact out⟩
    · have same : y.base = x.base := alternatives.elim And.left And.left
      have later := ih next (by rw [same]; exact mail)
      rw [same] at later
      rcases alternatives with ⟨_,j,rfl⟩|⟨_,j,p,rfl⟩ <;> exact later

-- Exact cut law: preserve *all* original labels, including polls, input
-- repetitions and rejected proposals. Do not reconstruct the port suffix.
@[coder_level 0] def needs : Event → Bool
  | .poll _ | .op (.issue _) | .op (.launch _) => true
  | _ => false

@[coder_level 3] theorem quiet (v : Valid q s) (on : .cancel ∈ s.inputs) (run : Trace q s es t) :
    es.filter needs = [] := by
  induction run with
  | nil => rfl
  | @cons x a y xs z hit _ ih =>
    have next : .cancel ∈ y.inputs := by cases hit <;> simp [add,on]
    have tail := ih ((safe q).transition _ _ _ v hit).2 next
    cases a with
    | sample => exact tail
    | poll j => exact ((stopped q v on j).2.2.2 _ hit).elim
    | op b =>
      cases b with
      | issue j => exact ((stopped q v on j).2.2.1 _ hit).elim
      | launch j => exact ((stopped q v on j).2.1 _ hit).elim
      | _ => exact tail

@[coder_level 2] theorem samples (pending : (live s).pending = true) (xs : List Input) :
    ∃ u, Trace q s (xs.map Event.sample) u ∧ u.base = s.base ∧
      u.inputs = s.inputs ++ xs ∧ (.cancel ∉ xs → u.arm = s.arm) := by
  induction xs generalizing s with
  | nil => exact ⟨s,.nil,rfl,by simp,fun _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨u,rest,same,ds,arm⟩ := ih (s := add s x) pending
    refine ⟨u,.cons (.input x pending) rest,same,by simp [ds,add],?_⟩
    intro clear
    rw [arm (fun mem => clear (List.mem_cons_of_mem _ mem))]
    have ne : x ≠ .cancel := by intro eq; apply clear; simp [eq]
    simp [add,ne]

-- Only grant-dependent operations can distinguish a change to the arm
-- or an additional cancellation. Port operations read no other input data.
@[coder_level 2] def Compatible (s u : State) (es : List Event) :=
  u.base = s.base ∧ (es.filter needs = [] ∨
    (u.arm = s.arm ∧ (.cancel ∈ u.inputs → .cancel ∈ s.inputs)))

@[coder_level 3] theorem replay (run : Trace q s es t) (ok : Compatible s u es) :
    ∃ z, Trace q u es z ∧ z.base = t.base := by
  induction run generalizing u with
  | nil => exact ⟨u,.nil,ok.1⟩
  | @cons x a y xs z step _ ih =>
    obtain ⟨same,grant⟩ := ok
    have tail : xs.filter needs = [] ∨ u.arm = x.arm ∧ (.cancel ∈ u.inputs → .cancel ∈ x.inputs) := by
      rcases grant with none|agree
      · left; cases h : needs a <;> simp [h] at none; simpa using none
      · exact .inr agree
    have unchanged (dep : needs a = true) : u.arm = x.arm ∧
        ((live x).cancelled = false → (live u).cancelled = false) := by
      have agree := grant.resolve_left (by simp [dep])
      refine ⟨agree.1,?_⟩
      simp [live,latched,same]
      exact fun off clear => ⟨off,fun mem => clear (agree.2 mem)⟩
    have go {w} (h : Step q u a w) (ok : Compatible y w xs) :
        ∃ last, Trace q u (a :: xs) last ∧ last.base = z.base := by
      obtain ⟨last,rest,endEq⟩ := ih ok
      exact ⟨last,.cons h rest,endEq⟩
    cases step with
    | input j p =>
      refine go (.input j (by change u.base.live.pending = true; rw [same]; exact p)) ⟨same,?_⟩
      rcases tail with none|⟨arm,prior⟩
      · exact .inl none
      · right; simp [add,arm]; grind
    | @poll j slot clear =>
      refine go (.poll (k := j) (by rw [same]; exact slot) ((unchanged rfl).2 clear)) ⟨same,?_⟩
      exact tail.imp_right (fun h => ⟨rfl,h.2⟩)
    | @op b label guard hit =>
      have pass : gate u label := by
        cases label with
        | issue => exact (unchanged rfl).2 guard
        | launch => exact (unchanged rfl).1.trans guard
        | _ => trivial
      refine go (.op pass (b := b) (by rw [same]; exact hit)) ⟨rfl,?_⟩
      exact tail.imp_right (fun h => ⟨rfl,h.2⟩)

@[coder_level 3] theorem insert (v : Valid q s) (pending : (live s).pending = true)
    (run : Trace q s es t) (xs : List Input) :
    (∃ z, Trace q s (xs.map Event.sample ++ es) z ∧ z.base = t.base ∧
      z.inputs = s.inputs ++ xs ++ es.filterMap signal) ↔
    (.cancel ∈ xs → es.filter needs = []) := by
  constructor
  · rintro ⟨z,joined,_⟩ cancel
    obtain ⟨w,pre,post⟩ := split q joined
    have on : .cancel ∈ w.inputs := by
      rw [(project q pre).2.2.1]
      exact List.mem_append_right _ (List.mem_filterMap.mpr
        ⟨.sample .cancel,List.mem_map.mpr ⟨_,cancel,rfl⟩,rfl⟩)
    have preserves : ∀ {s t xs}, Valid q s → Trace q s xs t → Valid q t := by
      intro a b ys init h; induction h with
      | nil => exact init
      | cons hit _ ih => exact ih ((safe q).transition _ _ _ init hit).2
    exact quiet q (preserves v pre) on post
  · intro allowed
    obtain ⟨u,pre,same,ds,arm⟩ := samples q pending xs
    have compat : Compatible s u es := by
      refine ⟨same,?_⟩
      by_cases mem : .cancel ∈ xs
      · exact .inl (allowed mem)
      · exact .inr ⟨arm mem,by simp [ds,mem]⟩
    obtain ⟨z,rest,endEq⟩ := replay q run compat
    exact ⟨z,append q pre rest,endEq,by rw [(project q rest).2.2.1,ds]⟩

-- If a visit ends in the original execution, the same key and receipt
-- pay in the replay. No supplied final authority or independent answer.
@[coder_level 3] theorem splice (v : Valid q s) (pending : (live s).pending = true)
    (run : Trace q s es t) (done : (live t).pending = false)
    (xs : List Input) (nonempty : xs ≠ []) (can : .cancel ∈ xs → es.filter needs = []) :
    ∃ z k r, Trace q s (xs.map Event.sample ++ es) z ∧ z.base = t.base ∧
      z.inputs = s.inputs ++ xs ++ es.filterMap signal ∧
      .op (.consume k (.ok r)) ∈ es ∧ k.visit = q.visit ∧ ResponsesPort.Fits (.ok r) ∧
      (es.filterMap transport).filterMap ResponsesPort.localEvent = [.post q.visit r] ∧
      PendingInputs.Outcome q.cfg q.before q.visit t.inputs r (live t) ∧
      PendingInputs.Outcome q.cfg q.before q.visit z.inputs r (live z) ∧
      (live z).bill = (live t).bill ∧ (live z).tickets = (live t).tickets ∧
      PendingInputs.Blocked q.cfg (live z) ∧ ∀ round, ¬ Turns.Delivered q.cfg (live z) round := by
  obtain ⟨z,path,same,seq⟩ := (insert q v pending run xs).mpr can
  rcases ResponsesPort.posting q v.child (project q run).1 with
    ⟨_,eq⟩|⟨r,fits,one,_,eq,_⟩
  · change t.base.live.pending = false at done
    rw [eq] at done
    exact (Bool.false_ne_true (done.symm.trans pending)).elim
  have mem : Session.Event.post q.visit r ∈ (es.filterMap transport).filterMap ResponsesPort.localEvent :=
    by rw [one]; simp
  have origin : ∃ k, Event.op (.consume k (.ok r)) ∈ es ∧ k.visit = q.visit := by
    obtain ⟨a,seen,id⟩ := List.mem_filterMap.mp mem
    obtain ⟨b,pre,op⟩ := List.mem_filterMap.mp seen
    cases b with
    | op p =>
      cases op
      cases a <;> try contradiction
      case consume k reply =>
        cases reply with
        | busy => contradiction
        | ok got =>
          simp [ResponsesPort.localEvent] at id
          exact ⟨k,id.2 ▸ pre,id.1⟩
    | _ => contradiction
  obtain ⟨k,seen,id⟩ := origin
  have out (u : State) (h : u.base = t.base) :
      PendingInputs.Outcome q.cfg q.before q.visit u.inputs r (live u) := by
    unfold live
    rw [h,eq]
    exact (PendingInputs.settlement q.cfg v.child.opened.1 v.child.opened.2 _ r).2
  have blocked := (out z same).denied (by simp [seq,nonempty])
  exact ⟨z,k,r,path,same,seq,seen,id,fits,one,out t rfl,out z same,
    by simp [live,latched,same],by simp [live,latched,same],blocked,PendingInputs.no_round q.cfg blocked⟩

-- Arbitrary physical attempts can be lifted, not only the hand-picked
-- positive example. The inserted successful check is observable in the
-- parent, but is not a second attempt or a Session action.
@[coder_level 0] def checked : ResponsesPort.Event → List Event
  | .launch k => [.poll k,.op (.launch k)]
  | e => [.op e]

@[coder_level 1] theorem erase (as : List ResponsesPort.Event) :
    (as.flatMap checked).filterMap transport = as ∧ (as.flatMap checked).filterMap signal = [] := by
  induction as with
  | nil => exact ⟨rfl,rfl⟩
  | cons a as ih =>
    rw [List.flatMap_cons,List.filterMap_append,List.filterMap_append,ih.1,ih.2]
    cases a <;> exact ⟨rfl,rfl⟩

@[coder_level 3] theorem lift {a b : ResponsesPort.State} {as : List ResponsesPort.Event}
    (v : ResponsesPort.Valid q a) (tr : ResponsesPort.Trace q a as b) :
    Trace q ⟨a,[],none⟩ (as.flatMap checked) ⟨b,[],none⟩ := by
  induction tr with
  | nil => exact .nil
  | @cons x label y ys z hit _ ih =>
    obtain ⟨allow,next⟩ := (ResponsesPort.safe q).transition _ _ _ v hit
    have clear (k) (auth : ResponsesPort.Authority q x k) :
        (live ⟨x,[],none⟩).cancelled = false :=
      (waiting q (s := ⟨x,[],none⟩) ⟨v,by simpa [live,latched] using v.reach,by simp [Armed]⟩
        auth.2.1).2.cancelled
    cases label with
    | issue j => exact .cons (.op (clear j allow.2.2) hit) (ih next)
    | launch j =>
      exact .cons (.poll allow.1.1 (clear j allow.2.2)) (.cons (.op rfl hit) (ih next))
    | _ => exact .cons (.op trivial hit) (ih next)

-- A successful check cannot be inherited across a port operation. Only
-- queued-input observations may intervene between this poll and launch.
@[coder_level 2] theorem origin (run : Trace q s es t) (armed : t.arm = some k) :
    (s.arm = some k ∧ ∀ a ∈ es, a = .sample .enqueue) ∨
    ∃ pre w y gap, es = pre ++ .poll k :: gap ∧ Trace q s pre w ∧
      Step q w (.poll k) y ∧ Trace q y gap t ∧ ∀ a ∈ gap, a = .sample .enqueue := by
  induction run with
  | nil => exact .inl ⟨armed,by simp⟩
  | @cons x a y xs z step tail ih =>
    rcases ih armed with ⟨on,all⟩ | ⟨pre,w,p,gap,eq,first,poll,last,signals⟩
    · cases step with
      | input j p =>
        cases j with
        | enqueue => exact .inl ⟨on,by simpa using all⟩
        | cancel => contradiction
      | poll slot clear =>
        cases on
        exact .inr ⟨[],x,_,xs,rfl,.nil,.poll slot clear,tail,all⟩
      | op => contradiction
    · exact .inr ⟨a :: pre,w,p,gap,by rw [eq]; rfl,.cons step first,poll,last,signals⟩

@[coder_level 3] theorem launch (opened : Opened q)
    (run : Trace q (start q) (es ++ .op (.launch k) :: fs) t) :
    ∃ u v, Trace q (start q) es u ∧ Step q u (.op (.launch k)) v ∧ Trace q v fs t ∧
      u.base.io.slot = some (k,.issued) ∧ (live u).cancelled = false ∧
      .cancel ∉ es.filterMap signal ∧ ResponsesPort.Authority q u.base k ∧
      k.attempt = ((es.filterMap transport).filterMap ResponsesPort.wire).length + 1 ∧
      ∃ pre w y gap, es = pre ++ .poll k :: gap ∧ Trace q (start q) pre w ∧
        Step q w (.poll k) y ∧ Trace q y gap u ∧ ∀ a ∈ gap, a = .sample .enqueue := by
  obtain ⟨u,left,right,valid,_,_,inputs,_⟩ := prefixes q opened run
  cases right with
  | @cons _ _ v _ _ hit tail =>
    have permit := ((safe q).transition _ _ _ valid hit).1
    have arm : u.arm = some k := permit.2.2.1
    obtain ⟨slot,clear⟩ := valid.grant _ arm
    have actual := (origin q left arm).resolve_left (by simp [start])
    have ord := (ResponsesPort.order q ((ResponsesPort.safe q).initial _ ⟨opened,rfl⟩)
      (project q left).1).2
    change ResponsesPort.launched u.base.io = 0 + ((es.filterMap transport).filterMap ResponsesPort.wire).length at ord
    rw [Nat.zero_add,ResponsesPort.launched,slot] at ord
    have right := (valid.child.slot _ _ slot).1
    refine ⟨u,v,left,hit,tail,slot,clear,?_,ResponsesPort.authorized q valid.child right,
      right.2.2.1.trans (congrArg Nat.succ ord),actual⟩
    intro mem
    have bad : (live u).cancelled = true := by simp [live,latched,inputs,mem]
    exact Bool.false_ne_true (clear.symm.trans bad)

-- Controlled comparison at any actual launch. Both samples preserve the
-- transport child, but enqueue alone allows launch under the same arm.
@[coder_level 3] theorem contest (v : Valid q s) (hit : Step q s (.op (.launch k)) t) :
    let c := add s .cancel
    let i := add s .enqueue
    Step q s (.sample .cancel) c ∧ Step q s (.sample .enqueue) i ∧
    c.base = i.base ∧ ResponsesPort.Step q c.base (.launch k) t.base ∧
    ResponsesPort.Allowed q c.base (.launch k) ∧
    ¬ Allowed q c (.op (.launch k)) ∧ (∀ z, ¬ Step q c (.op (.launch k)) z) ∧
    (live i).queued = true ∧ Step q i (.op (.launch k)) (add t .enqueue) := by
  intro c i
  have permit := ((safe q).transition _ _ _ v hit).1
  have pend : (live s).pending = true := permit.2.2.2.2.1
  have cancel : Step q s (.sample .cancel) c := .input _ pend
  have veto := stopped q ((safe q).transition _ _ _ v cancel).2 (by simp [c,add]) k
  refine ⟨cancel,.input _ pend,rfl,(child q).simulate _ _ _ hit,permit.1,veto.1,veto.2.1,
    by simp [i,add,live,latched],?_⟩
  cases hit with
  | op ok step => exact .op ok step

@[coder_level 0] def returnWord (k : Key) (r : Session.Receipt) : List Event :=
  [.op (.produce k (.ok r)),.op (.enqueue k (.ok r)),.op (.consume k (.ok r))]

-- Build the contested cut for any admissible advice prefix. The same
-- original key can be held through cancellation after launch, or used
-- following a queue sample before launch. All three projections share
-- the same original logical send.
@[coder_level 3] theorem compare (opened : Opened q) (ds : List Nat)
    (room : ResponsesPort.room q ds = true) (measured : ResponsesPort.Fits (.ok r)) :
    let j := ResponsesPort.key q ds
    let back := returnWord j r
    ∃ pre s t z c i,
      Trace q (start q) pre s ∧ s.inputs = [] ∧ s.arm = some j ∧ j.attempt = ds.length + 1 ∧
      Step q s (.op (.launch j)) t ∧ Trace q t back z ∧
      (∀ u, ¬ Step q (add s .cancel) (.op (.launch j)) u) ∧
      Trace q t (.sample .cancel :: back) c ∧
      Trace q s (.sample .enqueue :: .op (.launch j) :: back) i ∧
      c.base = z.base ∧ i.base = z.base ∧
      PendingInputs.Outcome q.cfg q.before q.visit [] r (live z) ∧
      PendingInputs.Outcome q.cfg q.before q.visit [.cancel] r (live c) ∧
      PendingInputs.Outcome q.cfg q.before q.visit [.enqueue] r (live i) ∧
      PendingInputs.Blocked q.cfg (live c) ∧ PendingInputs.Blocked q.cfg (live i) ∧
      (live i).cancelled = false := by
  intro j back
  obtain ⟨as,tries,_⟩ := ResponsesPort.retries q opened ds room
  have initial : (system q).init (start q) := ⟨opened,rfl⟩
  have physical := ResponsesPort.append q tries (ResponsesPort.success q opened room measured)
  have lifted := lift q ((ResponsesPort.safe q).initial _ ⟨opened,rfl⟩) physical
  rw [List.flatMap_append] at lifted
  let pre := as.flatMap checked ++ [.op (.issue j),.poll j]
  let z : State := ⟨ResponsesPort.done q ds r,[],none⟩
  have path : Trace q (start q) (pre ++ .op (.launch j) :: back) z := by
    unfold pre; rw [List.append_assoc]; exact lifted
  obtain ⟨s,left,right⟩ := split q path
  have inputs : s.inputs = [] := by
    rw [(project q left).2.2.1]
    simp only [pre,List.filterMap_append,(erase as).2]; rfl
  have v := (safe q).reachable (left.reachable (.start initial))
  unfold back returnWord at right
  cases right with
  | @cons _ _ t _ _ hit tail =>
    obtain ⟨allow,next⟩ := (safe q).transition _ _ _ v hit
    have arm : s.arm = some j := allow.2.2.1
    have pend : (live s).pending = true := allow.2.2.2.2.1
    have keep : (live t).pending = true := by
      have eq : live t = live s := simulate q hit
      rw [eq,pend]
    have veto := (contest q v hit).2.2.2.2.2.2.1
    have after : Trace q s (.op (.launch j) :: back) z := .cons hit tail
    obtain ⟨c,pc,bc,ic⟩ := (insert q next keep tail [.cancel]).mpr (fun _ => rfl)
    obtain ⟨i,pi,bi,ii⟩ := (insert q v pend after [.enqueue]).mpr (by simp)
    have still : t.inputs = [] := by cases hit; exact inputs
    rw [still] at ic; rw [inputs] at ii
    have out (u : State) (xs : List Input) (eq : u.base = z.base) (ds : u.inputs = xs) :
        PendingInputs.Outcome q.cfg q.before q.visit xs r (live u) := by
      unfold live; rw [eq,ds]
      exact (PendingInputs.settlement q.cfg opened.1 opened.2 xs r).2
    have cancelled := out c [.cancel] bc ic
    have queued := out i [.enqueue] bi ii
    exact ⟨pre,s,t,z,c,i,left,inputs,arm,rfl,hit,tail,veto,pc,pi,bc,bi,
      out z [] rfl rfl,cancelled,queued,cancelled.denied (by decide),queued.denied (by decide),queued.cancelled⟩

-- No independent budget/goal stop masks the queue-only blocker.
open ResponsesPort.Controls in
@[coder_level 4] theorem witness :
    let q := request
    let j := ResponsesPort.key q [8]
    let back := returnWord j answer
    ∃ pre s t z c i,
      Trace q (start q) pre s ∧ j.attempt = 2 ∧ Step q s (.op (.launch j)) t ∧
      (∀ u, ¬ Step q (add s .cancel) (.op (.launch j)) u) ∧
      Trace q t back z ∧ Trace q t (.sample .cancel :: back) c ∧
      Trace q s (.sample .enqueue :: .op (.launch j) :: back) i ∧
      (Session.ticket q.cfg (live z)).isSome = true ∧
      (live c).bill.calls = 1 ∧ (live i).bill.calls = 1 ∧
      (live i).cancelled = false ∧ (live i).queued = true ∧
      PendingInputs.Blocked q.cfg (live c) ∧ PendingInputs.Blocked q.cfg (live i) := by
  intro q j back
  obtain ⟨pre,s,t,z,c,i,path,_,_,ord,hit,tail,veto,pc,pi,_,_,clean,cancel,queue,bc,bi,off⟩ :=
    compare q opened [8] rfl (r := answer) ⟨rfl,rfl⟩
  refine ⟨pre,s,t,z,c,i,path,ord,hit,veto,tail,pc,pi,?_,cancel.calls,queue.calls,off,queue.queued,bc,bi⟩
  have run := clean.run
  obtain ⟨a,send,rest⟩ := (PendingInputs.cons_iff _ _ _ _ _).mp run
  have same : a = q.waiting := Option.some.inj (send.symm.trans opened.2)
  subst a
  obtain ⟨b,post,last⟩ := (PendingInputs.cons_iff q.cfg q.waiting (.post q.visit answer) [] (live z)).mp rest
  have eq := Option.some.inj (post.symm.trans (PendingInputs.settlement q.cfg opened.1 opened.2 [] answer).1)
  cases last
  rw [eq]; rfl

-- Parent footprint. The child is one owned resource here, not a copy of
-- the port or of a second live Session. Reads include computing new values
-- of written resources, not copying untouched resources through the step.
@[coder_level 1] def Reads (x y : State) : Event → Prop
  | .sample _ => x.inputs = y.inputs ∧ (live x).pending = (live y).pending
  | .poll _ => x.base.io.slot = y.base.io.slot ∧ (live x).cancelled = (live y).cancelled
  | .op a => x.base = y.base ∧ match a with
    | .issue _ => (live x).cancelled = (live y).cancelled
    | .launch _ => x.arm = y.arm
    | _ => True

@[coder_level 1] def Outputs (x y : State) : Event → Prop
  | .sample .enqueue => x.inputs = y.inputs
  | .sample .cancel => x.inputs = y.inputs ∧ x.arm = y.arm
  | .poll _ => x.arm = y.arm
  | .op _ => x.base = y.base ∧ x.arm = y.arm

@[coder_level 2] theorem frame (h : Step q s e t) :
    match e with
    | .sample .enqueue => t.base = s.base ∧ t.arm = s.arm
    | .sample .cancel => t.base = s.base
    | .poll _ => t.base = s.base ∧ t.inputs = s.inputs
    | .op _ => t.inputs = s.inputs := by
  cases h with
  | input x => cases x <;> simp [add]
  | poll => exact ⟨rfl,rfl⟩
  | op => rfl

@[coder_level 3] theorem reads (h : Step q s e t) (agree : Reads s u e) :
    ∃ z, Step q u e z ∧ Outputs t z e := by
  cases h with
  | input x p =>
    refine ⟨_,.input x (agree.2.symm.trans p),?_⟩
    have same := agree.1
    cases x <;> simp [Outputs,add,same]
  | poll slot clear => exact ⟨_,.poll (agree.1.symm.trans slot) (agree.2.symm.trans clear),rfl⟩
  | @op b a guard hit =>
    have pass : gate u a := by
      cases a with
      | issue | launch => exact agree.2.symm.trans guard
      | _ => trivial
    exact ⟨_,.op pass (b := b) (by rw [← agree.1]; exact hit),rfl,rfl⟩

-- The launch permission reads the cancellation latch independently of
-- the operational arm test. Agreement of base and arm alone is not the
-- permission support on arbitrary (possibly malformed) states.
@[coder_level 1] def PermissionReads (x y : State) : Event → Prop
  | .sample _ => (live x).pending = (live y).pending
  | .poll _ => x.base.io.slot = y.base.io.slot ∧ (live x).cancelled = (live y).cancelled
  | .op a => x.base = y.base ∧ match a with
    | .issue _ => (live x).cancelled = (live y).cancelled
    | .launch _ => x.arm = y.arm ∧ (live x).cancelled = (live y).cancelled
    | _ => True

@[coder_level 3] theorem permission (agree : PermissionReads s u e) :
    Allowed q s e ↔ Allowed q u e := by
  cases e with
  | sample x =>
    change (live s).pending = (live u).pending at agree
    cases x <;> simp [Allowed,transport,front,Input.event,Coupled.Granted,Session.machine,Session.Permit,agree]
  | poll j => simp [Allowed,Coupled.Granted,front,transport,agree.1,agree.2]
  | op a =>
    have same := agree.1
    have projected : Coupled.Granted (Session.machine q.cfg) (live s) (front (.op a)) ↔
        Coupled.Granted (Session.machine q.cfg) (live u) (front (.op a)) := by
      cases a <;> try exact Iff.rfl
      case consume j r =>
        cases r with
        | busy => exact Iff.rfl
        | ok => simp [front,ResponsesPort.localEvent,Coupled.Granted,Session.machine,Session.Permit,
                      Session.fresh,live,latched,same]
    unfold Allowed; rw [projected,same]
    cases a with
    | issue => simp [agree.2]
    | launch =>
      have pending : (live s).pending = (live u).pending := by simp [live,latched,same]
      have head : (live s).tickets = (live u).tickets := by simp [live,latched,same]
      simp [agree.2.1,agree.2.2,pending,head]
    | _ => exact Iff.rfl

end Coder.System.ResponseInputs
