import Coder.System.Bridge
import Coder.System.Mixed

/-! A writer-owned *segment* beginning at an actual Bridge send. One fresh
run, ordinary progress text, successful delivery, one reserved completion.
The retained desk is the last confirmed snapshot, not a second execution of
the run. There is no release in this segment and no first-call crash edge. -/
namespace Coder.System.SecondWriter
open Session
open Reservation (Binding Phase)

-- Inputs index a candidate history. In particular neither a ticket nor a
-- claimed sequence of callbacks becomes valid just by being supplied here.
@[coder_level 1] structure Plan where
  key : Lease.Key
  first : Sigil.Ledger
  text : Receipt
  turn : Turns.Round

variable (p : Bridge.Profile) (q : Plan)

@[coder_level 0] def one := fresh p.cfg (initial p.cfg)
@[coder_level 1] def waiting := dispatched (initial p.cfg) q.first
@[coder_level 1] def middle := posted p.cfg (waiting p q) q.text
@[coder_level 0] def two := fresh p.cfg (middle p q)
@[coder_level 0] def prior : Lineage.Entry := ⟨p.origin.stamp 0,q.text.call⟩
@[coder_level 1] def pending (l : Sigil.Ledger) := dispatched (middle p q) l
@[coder_level 1] def binding (l : Sigil.Ledger) :=
  Selective.bind p.origin.supply (pending p q l) (two p q) q.turn.receipt
@[coder_level 1] def final (l : Sigil.Ledger) := posted p.cfg (pending p q l) q.turn.receipt

-- No separately chosen second state. Only the continuation ticket varies.
@[coder_level 1] inductive Point where
  | first | paid | sent (l : Sigil.Ledger) | held (l : Sigil.Ledger) | done (l : Sigil.Ledger)

@[coder_level 1] def front : Point → Lineage.Node
  | .first => (.live (waiting p q),[])
  | .paid => (.live (middle p q),[prior p q])
  | .sent l => (.live (pending p q l),[prior p q])
  | .held l =>
    let b := binding p q l
    (.held (pending p q l) b (Image.capture (b.job p.cfg (pending p q l))),[prior p q])
  | .done l => (.live (final p q l),[prior p q,⟨(binding p q l).stamp,q.turn.receipt.call⟩])

@[coder_level 0] abbrev Node := Refresh.State × Point
@[coder_level 0] abbrev Event := Lineage.Action × List Delivery.Event
@[coder_level 0] def answer : Event := (.run (.direct .text (one p) q.text),[])
@[coder_level 0] def deliver : Event := (.run (.accept (.send (two p q))),q.turn.events)
@[coder_level 0] def reserve (l : Sigil.Ledger) : Event :=
  (.run (.reserve Selective.singleton (binding p q l)),[])
@[coder_level 0] def settle (l : Sigil.Ledger) : Event := (.run (.settle (binding p q l)),[])

@[coder_level 1] def before (d : Refresh.State) : Bridge.State := ⟨d,Bridge.start p,.openSlot⟩
@[coder_level 1] def dispatchedNode (d : Refresh.State) : Bridge.State :=
  ⟨d,front p q .first,.owed q.key (.idle 0)⟩

-- A single parent prefix, with dispatch on that very desk.
@[coder_invariant, coder_level 3] def Launch (d : Refresh.State) :=
  (∃ es, Bridge.Trace p (Bridge.initial p) es (before p d)) ∧
  d.gate = .ready q.key ∧ ticket p.cfg (initial p.cfg) = some q.first

@[coder_level 3] theorem enter {d} (start : Launch p q d) :
    Bridge.Step p (before p d) (.send q.key (one p)) (dispatchedNode p q d) ∧
    Reachable (Bridge.system p) (dispatchedNode p q d) ∧
    Bridge.Owns p d q.key ∧ d.lock.core.disk = Bridge.seed p ∧
    GoalResume.reset p.cfg (d.localView q.key.process).saved = initial p.cfg ∧
    Permit p.cfg (initial p.cfg) (.send (one p)) := by
  obtain ⟨⟨_,pre⟩,ready,grant⟩ := start
  have reach := pre.reachable (.start rfl)
  have hit : Bridge.Step p (before p d) (.send q.key (one p)) (dispatchedNode p q d) :=
    .send ready (by simp [step,one,waiting,grant])
  have sent := Reachable.next reach hit
  have check := Bridge.dispatch_link p reach hit
  exact ⟨hit,sent,((Bridge.safe p).dispatch reach hit).2.1,
    (Bridge.both p sent).2.2.2.1,check.1,(ticket_spec p.cfg _ _ grant).1⟩

-- The delivery edge is a macro for the actual host execution. The host
-- authorizes the send, NOT an immediate post of its candidate tool reply.
@[coder_level 3] inductive Step : Node → Event → Node → Prop where
  | answer {d : Refresh.State} : d.gate = .ready q.key → q.text.update = .progress →
      Step (d,.first) (answer p q) (d,.paid)
  | deliver {d : Refresh.State} {l} : d.gate = .ready q.key →
      Turns.Delivered p.cfg (middle p q) q.turn →
      ticket p.cfg (middle p q) = some l → Step (d,.paid) (deliver p q) (d,.sent l)
  | reserve {d : Refresh.State} {l} : d.gate = .ready q.key → q.turn.receipt.update = .complete →
      Step (d,.sent l) (reserve p q l) (d,.held l)
  | settle {d : Refresh.State} {l} : d.gate = .ready q.key →
      Step (d,.held l) (settle p q l) (d,.done l)

@[coder_level 2] def Continued (l : Sigil.Ledger) :=
  Turns.Delivered p.cfg (middle p q) q.turn ∧ ticket p.cfg (middle p q) = some l

@[coder_invariant, coder_level 3] def History : Point → Prop
  | .first => True
  | .paid => q.text.update = .progress
  | .sent l => q.text.update = .progress ∧ Continued p q l
  | .held l | .done l => q.text.update = .progress ∧ Continued p q l ∧ q.turn.receipt.update = .complete

@[coder_invariant, coder_level 3] def Valid (s : Node) :=
  Launch p q s.1 ∧ Reachable (Lineage.system p.cfg p.origin) (front p q s.2) ∧ History p q s.2

@[coder_level 3] def Allowed (s : Node) (e : Event) :=
  Bridge.Owns p s.1 q.key ∧ Lineage.Guard p.cfg p.origin (front p q s.2).2 (front p q s.2).1 e.1 ∧
  match e.1 with
  | .run (.accept (.send _)) => s.2 = .paid ∧ e.2 = Delivery.success p.cfg ⟨middle p q,q.turn.view⟩
  | _ => e.2 = []

@[coder_level 3] def system : Machine Node Event where
  init s := Launch p q s.1 ∧ s.2 = .first
  step := Step p q
  valid := Valid p q
  permitted := Allowed p q

@[coder_level 3] theorem simulate {s e t} (hit : Step p q s e t) :
    s.1 = t.1 ∧ Lineage.Step p.cfg p.origin (front p q s.2) e.1 (front p q t.2) := by
  cases hit with
  | answer _ progress =>
    have post : step p.cfg (waiting p q) (.post (one p) q.text) = some (middle p q) := by
      simp [step,middle,one,waiting,dispatched,fresh]
    exact ⟨rfl,.run (.direct ⟨rfl,progress⟩ post)⟩
  | deliver _ _ grant =>
    exact ⟨rfl,.run (.accept trivial (by simp [step,two,pending,grant]))⟩
  | @reserve d l _ complete =>
    have offered : Selective.Offer p.cfg p.origin.supply (pending p q l)
        Selective.singleton (binding p q l) := ⟨⟨rfl,complete⟩,⟨rfl,rfl⟩,rfl,rfl⟩
    exact ⟨rfl,.run (.reserve offered)⟩
  | settle => exact ⟨rfl,.run .settle⟩

@[coder_level 3] theorem paid_window
    (reach : Reachable (Lineage.system p.cfg p.origin) (front p q .paid)) :
    Delivery.Settled p.cfg ⟨middle p q,q.turn.view⟩ := by
  have live : Slice.Active p.cfg (middle p q) :=
    ((Lineage.safe p.cfg p.origin).reachable reach).1.1.1.1
  exact ⟨live.1,rfl,Nat.succ_pos _⟩

@[coder_level 3] theorem safe : Safe (system p q) := by
  constructor
  · rintro ⟨d,i⟩ ⟨launch,eq⟩
    change i = .first at eq
    subst i
    exact ⟨launch,(Bridge.both p (enter p q launch).2.1).1,trivial⟩
  · intro s e t ok hit
    change Step p q s e t at hit
    obtain ⟨launch,reach,hist⟩ := ok
    obtain ⟨fixed,edge⟩ := simulate p q hit
    refine ⟨⟨(enter p q launch).2.2.1,(Lineage.safe p.cfg p.origin).dispatch reach edge,?_⟩,
      by rw [← fixed]; exact launch,.next reach edge,?_⟩
    · cases hit <;> try rfl
      case deliver _ host _ => exact ⟨rfl,(Turns.admitted p.cfg _ _ (paid_window p q reach) host).1⟩
    · cases hit with
      | answer _ progress => exact progress
      | deliver _ host grant => exact ⟨hist,host,grant⟩
      | reserve _ complete => exact ⟨hist.1,hist.2,complete⟩
      | settle => exact hist

-- The desk is not an unconstrained product factor. At the same point,
-- loss of the key or closure disables every action even before reachability.
@[coder_level 2] theorem excluded {d : Refresh.State} (off : d.gate ≠ .ready q.key)
    (i : Point) (e : Event) : ¬ Allowed p q (d,i) e ∧ ∀ t, ¬ Step p q (d,i) e t := by
  refine ⟨fun ok => off ok.1.1,?_⟩
  intro t hit
  cases hit <;> exact off (by assumption)

@[coder_level 1] abbrev Trace := Execution (system p q) (fun e => [e])

@[coder_level 3] theorem forward {s es t} (run : Trace p q s es t) :
    t.1 = s.1 ∧ Lineage.Trace p.cfg p.origin (front p q s.2) (es.map Prod.fst) (front p q t.2) := by
  induction run with
  | nil => exact ⟨rfl,.nil⟩
  | cons hit _ ih =>
    obtain ⟨same,edge⟩ := simulate p q hit
    exact ⟨ih.1.trans same.symm,.cons edge ih.2⟩

@[coder_level 2] theorem append {s es m fs t} (left : Lineage.Trace p.cfg p.origin s es m)
    (right : Lineage.Trace p.cfg p.origin m fs t) :
    Lineage.Trace p.cfg p.origin s (es ++ fs) t := by
  induction left with
  | nil => exact right
  | cons edge _ ih => exact .cons edge (ih right)

-- Recover the actual Bridge prefix and attach the lineage projection of
-- this very execution to its endpoint, not merely to a reachable lookalike.
@[coder_level 3] theorem splice {d es t} (start : Launch p q d)
    (run : Trace p q (d,.first) es t) :
    t.1 = d ∧ Bridge.Owns p t.1 q.key ∧
    (∃ pre, Bridge.Trace p (Bridge.initial p) pre (before p d) ∧
      Lineage.Trace p.cfg p.origin (Bridge.start p)
        (pre.filterMap Bridge.frontEvent ++ .run (.accept (.send (one p))) :: es.map Prod.fst)
        (front p q t.2)) ∧
    ∀ i obs, LockIdentity.apply p.fd p.cfg t.1.lock (.reclaim i obs) = (.lease .busy,t.1.lock) := by
  obtain ⟨same,right⟩ := forward p q run
  obtain ⟨sent,_,owner,_⟩ := enter p q start
  obtain ⟨pre,h⟩ := start.1
  have left : Lineage.Trace p.cfg p.origin (Bridge.start p)
      (pre.filterMap Bridge.frontEvent) (Bridge.start p) :=
    Bridge.projectTrace p (Bridge.front p) h
  have edge : Lineage.Step p.cfg p.origin (Bridge.start p) (.run (.accept (.send (one p))))
      (front p q .first) := (Bridge.front p).simulate _ _ _ sent
  change t.1 = d at same
  refine ⟨same,by rw [same]; exact owner,⟨pre,h,append p left (.cons edge right)⟩,?_⟩
  have held := owner.2.2.1
  intro i obs
  rw [same]
  exact LockIdentity.busy p.fd p.cfg d.lock (by intro eq; rw [eq] at held; cases held) i obs

@[coder_level 1] def path (l : Sigil.Ledger) := [answer p q,deliver p q,reserve p q l]

-- Use the actual progress post to derive the delivery window. Its host
-- supplies the existential ticket; the caller need not guess the second ledger.
@[coder_level 3] theorem progress {d} (start : Launch p q d) (text : q.text.update = .progress) :
    Reachable (system p q) (d,.paid) ∧ Delivery.Settled p.cfg ⟨middle p q,q.turn.view⟩ := by
  have paid : Reachable (system p q) (d,.paid) := .next (.start ⟨start,rfl⟩) (Step.answer start.2.1 text)
  exact ⟨paid,paid_window p q ((safe p q).reachable paid).2.1⟩

@[coder_level 3] theorem hold {d} (start : Launch p q d) (text : q.text.update = .progress)
    (host : Turns.Delivered p.cfg (middle p q) q.turn) (tool : q.turn.receipt.update = .complete) :
    ∃ l, Trace p q (d,.first) (path p q l) (d,.held l) ∧
      Reachable (system p q) (d,.held l) ∧
      q.turn.events = Delivery.success p.cfg ⟨middle p q,q.turn.view⟩ ∧
      Permit p.cfg (middle p q) (.send (two p q)) := by
  have paid := (progress p q start text).1
  have line : Reachable (Lineage.system p.cfg p.origin) (.live (middle p q),[prior p q]) :=
    ((safe p q).reachable paid).2.1
  obtain ⟨order,permit,l,grant,_⟩ := Lineage.continuation p.cfg p.origin line rfl (Nat.succ_pos _) host
  have run : Trace p q (d,.first) (path p q l) (d,.held l) :=
    .cons (Step.answer start.2.1 text) (.cons (Step.deliver start.2.1 host grant)
      (.cons (Step.reserve start.2.1 tool) .nil))
  exact ⟨l,run,run.reachable (.start ⟨start,rfl⟩),order,permit⟩

@[coder_level 3] theorem denied {d l}
    (stop : (middle p q).goal.status ≠ .active ∨ (middle p q).cancelled = true ∨
      (middle p q).queued = true ∨ p.cfg.limit ≤ (middle p q).bill.calls ∨
      Spending.policy p.cfg.cap (spent (middle p q)) ≠ .allow) :
    ¬ Reachable (system p q) (d,.held l) := by
  intro reached
  obtain ⟨launch,_,text,⟨host,_⟩,_⟩ := (safe p q).reachable reached
  exact Turns.denied p.cfg _ _ _ (progress p q launch text).2 stop host

-- Every reachable reservation, not just the route constructed in hold.
@[coder_invariant, coder_level 3] structure Bound (d : Refresh.State) (l : Sigil.Ledger) : Prop where
  owner : Bridge.Owns p d q.key
  checked : GoalResume.reset p.cfg (d.localView q.key.process).saved = initial p.cfg
  ordered : q.turn.events = Delivery.success p.cfg ⟨middle p q,q.turn.view⟩
  launch : Permit p.cfg (middle p q) (.send (two p q))
  send : step p.cfg (middle p q) (.send (two p q)) = some (pending p q l)
  distinct : one p ≠ two p q
  old : ∀ r, step p.cfg (pending p q l) (.post (one p) r) = none
  permit : Permit p.cfg (pending p q l) (binding p q l).post
  held : Lineage.Linked p.origin [prior p q] (pending p q l)
  stamp : (binding p q l).stamp = p.origin.stamp 1
  fresh : (binding p q l).stamp ≠ (prior p q).stamp
  base : (binding p q l).base = Lineage.basis p.origin [prior p q]
  unpaid : (pending p q l).bill = Accounting.record {} q.text.call

@[coder_level 3] theorem bound {d l} (reach : Reachable (system p q) (d,.held l)) : Bound p q d l := by
  obtain ⟨start,line,text,⟨host,grant⟩,_⟩ := (safe p q).reachable reach
  obtain ⟨_,_,owner,_,source,_⟩ := enter p q start
  obtain ⟨order,permit,t,ticket,_,send,_⟩ :=
    Turns.admitted p.cfg _ _ (progress p q start text).2 host
  cases Option.some.inj (ticket.symm.trans grant)
  have v := (Lineage.safe p.cfg p.origin).reachable line
  have diff : one p ≠ two p q := by
    intro eq
    have bad : 1 = (2 : Nat) := congrArg Sigil.Visit.serial eq
    cases bad
  refine ⟨owner,source,order,permit,send,diff,?_,v.1.1.1.2 _ rfl,v.2.1,rfl,?_,v.2.2.1,rfl⟩
  · intro r
    have stale : one p ≠ fresh p.cfg (pending p q l) := diff
    simp [step,stale]
  · intro eq
    exact Nat.succ_ne_zero 0 (p.origin.unique 1 0 eq)

-- Exact existence test from the post-progress gate and callback labels.
-- Neither the continuation ledger nor host reachability is a premise.
@[coder_level 3] theorem criterion {d} (start : Launch p q d) :
    (∃ l, Reachable (system p q) (d,.held l)) ↔
      q.text.update = .progress ∧
      SigilGoal.allowed (middle p q).goal (gate p.cfg (middle p q)) = true ∧
      q.turn.events = Delivery.success p.cfg ⟨middle p q,q.turn.view⟩ ∧
      q.turn.receipt.update = .complete := by
  constructor
  · rintro ⟨l,h⟩
    obtain ⟨_,_,text,_,tool⟩ := (safe p q).reachable h
    have a := bound p q h
    obtain ⟨_,_,_,_,active,room,idle,live,cap⟩ := a.launch
    exact ⟨text,by simp [SigilGoal.allowed,gate,active,room,idle,live,cap],a.ordered,tool⟩
  · rintro ⟨text,allowed,order,tool⟩
    have host : Turns.Delivered p.cfg (middle p q) q.turn := by
      have ready := Turns.enabled p.cfg (middle p q) q.turn.view q.turn.receipt allowed
      rw [← order] at ready
      exact ready
    obtain ⟨l,_,reach,_⟩ := hold p q start text host tool
    exact ⟨l,reach⟩

-- For every reachable held endpoint, the constructed path ends at its
-- exact ledger. The reservation also agrees with the executable screen.
@[coder_level 4] theorem common {d l} (reach : Reachable (system p q) (d,.held l)) :
    Trace p q (d,.first) (path p q l) (d,.held l) ∧
    Selective.offer p.cfg p.origin.supply (pending p q l) Selective.singleton
      (two p q) q.turn.receipt = (.reserve Selective.singleton (binding p q l),
        (front p q (.held l)).1) ∧
    ∃ pre, Bridge.Trace p (Bridge.initial p) pre (before p d) ∧
      Lineage.Trace p.cfg p.origin (Bridge.start p)
        (pre.filterMap Bridge.frontEvent ++ .run (.accept (.send (one p))) ::
          (path p q l).map Prod.fst) (front p q (.held l)) := by
  obtain ⟨start,_,text,⟨host,grant⟩,tool⟩ := (safe p q).reachable reach
  obtain ⟨t,run,also,_⟩ := hold p q start text host tool
  have actual : ticket p.cfg (middle p q) = some t := ((safe p q).reachable also).2.2.2.1.2
  have eq := Option.some.inj (actual.symm.trans grant)
  subst t
  have offer : Selective.Offer p.cfg p.origin.supply (pending p q l)
      Selective.singleton (binding p q l) := ⟨⟨rfl,tool⟩,⟨rfl,rfl⟩,rfl,rfl⟩
  exact ⟨run,(Selective.capture_exact p.cfg p.origin.supply offer).1,(splice p q start run).2.2.1⟩

-- The replay starts at the *same* writer cache. It is a functional
-- comparison, not authority to issue any of the already admitted calls.
@[coder_level 1] def seedTrace (d : Refresh.State) : Session.Trace :=
  {state := GoalResume.reset p.cfg (d.localView q.key.process).saved}

@[coder_level 3] theorem first_replay {d} (start : Launch p q d) (graph : Bool) :
    advance p.cfg graph (seedTrace p q d) q.text = ⟨middle p q,[2],[10,20]⟩ := by
  have aligned := (enter p q start).2.2.2.2.1
  have reach : Reachable (machine p.cfg) (initial p.cfg) := .start ⟨rfl,p.admissible⟩
  have native := native_agrees p.cfg reach
  have post : step p.cfg (waiting p q) (.post (one p) q.text) = some (middle p q) := by
    simp [step,middle,one,waiting,dispatched,fresh]
  unfold seedTrace
  rw [aligned]
  simp only [advance,← native,start.2.2,ite_self]
  unfold waiting one at post
  rw [post]; rfl

-- Both controllers replay exactly one user submission, one reminder and
-- two debits. This uses the same receipt at the host and at the held slot.
@[coder_level 4] theorem replay {d l} (reach : Reachable (system p q) (d,.held l)) (graph : Bool) :
    [q.text,q.turn.receipt].foldl (advance p.cfg graph) (seedTrace p q d) =
      ⟨final p q l,[2,2],[10,20,30,20]⟩ := by
  obtain ⟨start,_,text,⟨host,grant⟩,_⟩ := (safe p q).reachable reach
  have ready := (progress p q start text).2
  have chain : Turns.Chain p.cfg (middle p q) q.turn.view [q.turn] := .cons rfl host .nil
  have tail := Turns.replay p.cfg ⟨middle p q,[2],[10,20]⟩ _ _ ready chain graph
  have aligned : Turns.next p.cfg (middle p q) q.turn = final p q l := by
    have post : step p.cfg (pending p q l) (.post (two p q) q.turn.receipt) = some (final p q l) := by
      simp [step,final,two,pending,dispatched,fresh]
    unfold pending two at post
    simp [Turns.next,advance,grant,post]
  rw [List.foldl_cons,first_replay p q start]
  simpa [aligned] using tail

-- A candidate snapshot before release; constructing it is not a durable write.
@[coder_level 1] def snapshot (l : Sigil.Ledger) : GoalResume.Saved :=
  {state := final p q l,models := [p.model,p.model]}

@[coder_invariant, coder_level 3] structure Posted (d : Refresh.State) (l : Sigil.Ledger) : Prop where
  retained : Bridge.Owns p d q.key
  consistent : GoalResume.Consistent p.cfg (snapshot p q l)
  calls : (final p q l).bill.calls = 2
  bill : (final p q l).bill = Accounting.record (Accounting.record {} q.text.call) q.turn.receipt.call
  units : (final p q l).goal.used = q.text.amount.getD 0 + q.turn.receipt.amount.getD 0
  stamps : ((front p q (.done l)).2.map Lineage.Entry.stamp).Nodup
  tokens : (final p q l).tickets.left + 2 = p.cfg.limit
  stopped : (final p q l).goal.status ≠ .active
  closed : ∀ e t, ¬ Step p q (d,.done l) e t

@[coder_level 3] theorem posted_once {d l} (reach : Reachable (system p q) (d,.done l)) :
    Posted p q d l := by
  obtain ⟨start,line,text,⟨host,grant⟩,tool⟩ := (safe p q).reachable reach
  have valid := (Lineage.safe p.cfg p.origin).reachable line
  have live : Slice.Active p.cfg (final p q l) := valid.1.1.1.1
  have link : Lineage.Linked p.origin (front p q (.done l)).2 (final p q l) := valid.2
  have active := (ticket_spec p.cfg _ l grant).1.2.2.2.2.1
  have firstUsed : (middle p q).goal.used = q.text.amount.getD 0 := by
    simp [middle,waiting,posted,dispatched,initial,Goal.settle]
  have cost₁ : q.first.left + 1 = p.cfg.limit := (ticket_spec p.cfg _ _ start.2.2).2.2.1
  have cost₂ : l.left + 1 = q.first.left := (ticket_spec p.cfg _ _ grant).2.2.1
  refine ⟨(enter p q start).2.2.1,⟨rfl,live.2.1.1,live.2.2,rfl⟩,rfl,rfl,?_,
    Lineage.unique p.origin link,?_,?_,?_⟩
  · simp [final,pending,posted,dispatched,Goal.settle,active,firstUsed]
  · change l.left + 2 = p.cfg.limit; omega
  · change (Goal.settle (pending p q l).goal q.turn.receipt.amount q.turn.receipt.update).status ≠ .active
    rw [tool]
    exact (GoalBatch.stop_closes _ _ false {} .complete rfl rfl).2
  · intro e t hit; cases hit

@[coder_level 3] theorem finish {d l} (reach : Reachable (system p q) (d,.held l)) :
    Step p q (d,.held l) (settle p q l) (d,.done l) ∧ Posted p q d l ∧
    ∀ e t, Step p q (d,.held l) e t → e = settle p q l ∧ t = (d,.done l) := by
  have edge : Step p q (d,.held l) (settle p q l) (d,.done l) := .settle (bound p q reach).owner.1
  refine ⟨edge,posted_once p q (.next reach edge),?_⟩
  intro e t hit; cases hit; exact ⟨rfl,rfl⟩

-- A one-reply Restart is NOT the publication operation for this run.
-- Even the correct writer cannot obtain the two-call snapshot that way.
@[coder_level 3] theorem no_single_commit {d l} (reach : Reachable (system p q) (d,.held l))
    {key e t} (hit : Refresh.Step p.fd p.cfg d (.commit key e) t) :
    t.lock.core.disk ≠ snapshot p q l := by
  have start := ((safe p q).reachable reach).1
  obtain ⟨_,sent,_,seed,_⟩ := enter p q start
  have ok : Refresh.Valid p.fd p.cfg d := ((Bridge.safe p).reachable sent).2.1
  obtain ⟨_,_,cache,saved,_⟩ := Refresh.latest p.fd p.cfg ok hit
  rw [cache,seed] at saved
  intro eq
  have size := congrArg GoalResume.calls (saved.symm.trans eq)
  rw [GoalResume.restart,GoalResume.submit_eq] at size
  split at size
  · exact Nat.zero_ne_add_one 1 size
  · exact (by decide : (1 : Nat) ≠ 2) size

-- An alternative continuation of the *same held projection*. This is not
-- a live settlement followed by recovery, nor a new edge of the old writer.
@[coder_level 3] theorem second_cut {d l} (reach : Reachable (system p q) (d,.held l))
    (cut : Recovery.Cut) :
    let b := binding p q l
    let j := b.job p.cfg (pending p q l)
    let img := Image.capture j
    let disk := Image.load p.cfg (Recovery.interrupt j cut) img
    let book := [prior p q,Lineage.debit j]
    Lineage.Trace p.cfg p.origin (front p q (.held l))
      [.run (.crash b cut),.run .recover] (.stopped j cut disk img,book) ∧
    Recovery.Durable j disk ∧ Lineage.Linked p.origin book disk.session ∧
    disk.session.bill = (final p q l).bill ∧ disk.session.goal.used = (final p q l).goal.used ∧
    (∀ later, Image.load p.cfg disk later = disk) ∧
    ((Goal.settle j.source.goal j.receipt.amount .progress).status = .active →
      disk.session.goal.status = if Recovery.committed cut then .complete else .paused) := by
  intro b j img disk book
  have path : Lineage.Trace p.cfg p.origin (front p q (.held l))
      [.run (.crash b cut),.run .recover] (.stopped j cut disk img,book) :=
    .cons (Lineage.Step.run .crash) (.cons (Lineage.Step.run .recover) .nil)
  obtain ⟨_,line,_,_,tool⟩ := (safe p q).reachable reach
  have stopped := (Lineage.safe p.cfg p.origin).reachable (path.reachable line)
  have eq : disk = Recovery.settled j cut := Image.sufficient j cut
  have active : j.source.goal.status = .active := (bound p q reach).launch.2.2.2.2.1
  have usage := Recovery.usage_once j cut active
  rw [Recovery.normalize] at usage
  refine ⟨path,stopped.1.1.1.1.2.2.1,stopped.2.1,?_,?_,?_,?_⟩
  · rw [eq]; exact usage.2.1
  · rw [eq,usage.1]
    change (pending p q l).goal.status = .active at active
    simp [final,posted,Goal.settle,active]
    <;> rfl
  · intro later; rw [eq]; exact Image.closed j cut later
  · intro room; rw [eq,← Recovery.normalize]; exact Recovery.completion_boundary j cut tool room

-- Productive, parametric acquisition on a fresh desk. No coherence claim
-- about a pre-existing cache is used: force the reload path.
@[coder_level 3] theorem acquire (epoch : q.key.epoch = 1)
    (grant : ticket p.cfg (initial p.cfg) = some q.first) : ∃ d, Launch p q d := by
  let root := Refresh.initial (Bridge.seed p)
  let own := Refresh.claimed p.fd root q.key
  let d := Refresh.updated own q.key .reloaded
  have key : Lease.Key.mk q.key.process 1 = q.key := by rw [← epoch]
  have take : Refresh.Step p.fd p.cfg root
      (.reclaim q.key.process (.path p.fd) (.lease (.acquired q.key))) own := by
    have hit := Refresh.Step.take (fd := p.fd) (c := p.cfg) (s := root) q.key.process rfl
    change Refresh.Step p.fd p.cfg root
      (.reclaim q.key.process (.path p.fd) (.lease (.acquired ⟨q.key.process,1⟩)))
      (Refresh.claimed p.fd root ⟨q.key.process,1⟩) at hit
    rw [key] at hit; exact hit
  have refreshed : Refresh.Step p.fd p.cfg own (.refresh q.key {before := false} .reloaded) d :=
    .refresh (k := q.key) {before := false} rfl (by intro bad; cases bad)
  have run : Bridge.Trace p (Bridge.initial p)
      [.manage (.reclaim q.key.process (.path p.fd) (.lease (.acquired q.key))),
       .manage (.refresh q.key {before := false} .reloaded)] (before p d) :=
    .cons (Bridge.Step.manage trivial take) (.cons (Bridge.Step.manage trivial refreshed) .nil)
  exact ⟨d,⟨_,run⟩,rfl,grant⟩

namespace Example

@[coder_level 1] def profile (graph : Bool) : Bridge.Profile :=
  ⟨Mixed.cfg,by simp [Mixed.cfg,Admissible,fixture,Option.mem_def],
    ⟨3,41⟩,Mixed.origin,graph,5⟩

@[coder_level 1] def plan : Plan :=
  ⟨⟨7,1⟩,⟨2,[Mixed.first]⟩,Mixed.text,
    ⟨17,Delivery.success Mixed.cfg ⟨Mixed.progress,17⟩,Mixed.finalReply⟩⟩

-- Do not use Mixed.reach. Derive the actual overlapping state including
-- the pending image and book, then substitute it in its repair-loss trace.
@[coder_level 4] theorem witness (graph : Bool) :
    let p := profile graph
    let l : Sigil.Ledger := ⟨1,[Mixed.second,Mixed.first]⟩
    ∃ d, Launch p plan d ∧ Trace p plan (d,.first) (path p plan l) (d,.held l) ∧
      Reachable (system p plan) (d,.held l) ∧ Bound p plan d l ∧
      front p plan (.held l) = Mixed.ready ∧
      Lineage.Trace p.cfg p.origin (front p plan (.held l))
        [.run (.crash Mixed.binding .debited),.repairLoss,.run .recover,.run .recover]
        (Mixed.finish .cleared) ∧ Posted p plan d l ∧
      (final p plan l).goal.used = 55 ∧ (final p plan l).goal.status = .complete ∧
      (front p plan (.done l)).2.map Lineage.Entry.stamp = [70,71] := by
  intro p l
  obtain ⟨d,start⟩ := acquire p plan rfl rfl
  have host : Turns.Delivered p.cfg (middle p plan) plan.turn :=
    Turns.enabled Mixed.cfg Mixed.progress 17 Mixed.finalReply rfl
  obtain ⟨t,run,reach,_⟩ := hold p plan start rfl host rfl
  have grant : ticket p.cfg (middle p plan) = some l := rfl
  have actual : ticket p.cfg (middle p plan) = some t := ((safe p plan).reachable reach).2.2.2.1.2
  have eq := Option.some.inj (actual.symm.trans grant)
  subst t
  have overlap : front p plan (.held l) = Mixed.ready := rfl
  refine ⟨d,start,run,reach,bound p plan reach,overlap,?_,(finish p plan reach).2.1,rfl,rfl,rfl⟩
  rw [overlap]; exact Mixed.witness.1

end Example
end Coder.System.SecondWriter
