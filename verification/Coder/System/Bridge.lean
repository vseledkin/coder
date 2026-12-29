import Coder.System.LineageFrame
import Coder.System.Refresh
import Coder.System.LineageOrder

/-! One explicit resume of a fresh paused goal, one singleton update.
Refresh.commit is the *summary* of the existing call, never a second send.
Ghost scheduling contract only: lease epochs, attempts, acknowledgments and the
book are not Rust capabilities. In particular an admitted response with the
run-local cancel bit set does NOT imply Rust executed a tool after cancellation. -/
namespace Coder.System.Bridge
open Reservation (Binding Phase)

@[coder_level 1] structure Profile where
  cfg : Session.Config
  admissible : Session.Admissible cfg
  fd : LockIdentity.Identity
  origin : Lineage.Origin
  graph : Bool
  model : Nat

variable (p : Profile)

@[coder_level 1] def seed : GoalResume.Saved :=
  let s := Session.initial p.cfg
  { state := {s with goal := {s.goal with status := .paused}} }

@[coder_level 2] theorem seeded : GoalResume.Consistent p.cfg (seed p) := by
  simp [GoalResume.Consistent,seed,Session.initial,Session.GoalValid,Session.Balanced,GoalResume.calls]

@[coder_level 2] theorem reset_seed : GoalResume.reset p.cfg (seed p) = Session.initial p.cfg := by
  have h := p.admissible
  cases b : p.cfg.budget with
  | none => simp [GoalResume.reset,seed,Session.initial,Goal.resume,b]
  | some n =>
    have pos : 0 < n := h n b
    simp [GoalResume.reset,seed,Session.initial,Goal.resume,b,Nat.ne_of_gt pos]

@[coder_level 0] def payment (b : Binding) : GoalResume.Restart :=
  ⟨p.graph,p.model,p.cfg.run,p.cfg.cap,b.receipt⟩

@[coder_level 1] def flight (l : Sigil.Ledger) (stop : Bool) : Session.State :=
  {Session.dispatched (Session.initial p.cfg) l with cancelled := stop}

-- Per-run cancellation is not part of the saved restart prefix.
@[coder_level 1] def durable (s : Session.State) : GoalResume.Saved :=
  {state := {s with cancelled := false}, models := [p.model]}

@[coder_level 3] theorem collapse {l : Sigil.Ledger} (grant : Session.ticket p.cfg (Session.initial p.cfg) = some l)
    (stop : Bool) (b : Binding) :
    GoalResume.restart p.cfg (seed p) (payment p b) =
      durable p (Session.posted p.cfg (flight p l stop) b.receipt) := by
  change GoalResume.submit p.cfg p.graph (seed p) p.model b.receipt = _
  rw [GoalResume.submit_eq, reset_seed, grant]
  rfl

-- Ghost protocol. (lease, attempt) identifies one outstanding save, not a
-- billing id. Rust uses synchronous fallible calls, not these ACK messages.
@[coder_level 1] inductive IOState
  | idle (next : Nat)
  | writing (attempt : Nat)
  | unknown (attempt : Nat)
  deriving DecidableEq
@[coder_level 1] inductive Window | openSlot | owed (k : Lease.Key) (io : IOState) | closed deriving DecidableEq
@[coder_level 1] structure State where
  desk : Refresh.State
  front : Lineage.Node
  window : Window

@[coder_level 1] def start : Lineage.Node := (.live (Session.initial p.cfg), [])
@[coder_level 1] def initial : State := ⟨Refresh.initial (seed p), start p, .openSlot⟩

@[coder_level 1] inductive Event where
  | manage (a : Refresh.Event)
  | send (k : Lease.Key) (id : Sigil.Visit)
  | cancel (k : Lease.Key)
  | reserve (k : Lease.Key) (b : Binding)
  | write (k : Lease.Key) (a : Nat) (b : Binding)
  | failed (k : Lease.Key) (a : Nat) | uncertain (k : Lease.Key) (a : Nat)
  | commit (k : Lease.Key) (a : Nat) (b : Binding)
  | stale (k : Lease.Key)

@[coder_level 0] def frontEvent : Event → Option Lineage.Action
  | .send _ id => some (.run (.accept (.send id)))
  | .cancel _ => some (.run (.accept .cancel))
  | .reserve _ b => some (.run (.reserve Selective.singleton b))
  | .commit _ _ b => some (.run (.settle b))
  | _ => none

@[coder_level 0] def deskEvent : Event → Option Refresh.Event
  | .manage a => some a
  | .commit k _ b => some (.commit k (payment p b))
  | _ => none

@[coder_level 0] def setup : Refresh.Event → Prop
  | .commit .. => False
  | _ => True

-- The held Lineage image is the payload: it cannot change underneath a write.
@[coder_level 3] inductive Step : State → Event → State → Prop where
  | manage {d t a n} : setup a → Refresh.Step p.fd p.cfg d a t →
      Step ⟨d,n,.openSlot⟩ (.manage a) ⟨t,n,.openSlot⟩
  | send {d : Refresh.State} {k s t id xs} : d.gate = .ready k →
      Session.step p.cfg s (.send id) = some t →
      Step ⟨d,(.live s,xs),.openSlot⟩ (.send k id) ⟨d,(.live t,xs),.owed k (.idle 0)⟩
  | cancel {d k s xs} : Step ⟨d,(.live s,xs),.owed k (.idle 0)⟩ (.cancel k)
      ⟨d,(.live {s with cancelled := true},xs),.owed k (.idle 0)⟩
  | reserve {d k s xs b} : Selective.Offer p.cfg p.origin.supply s Selective.singleton b →
      Step ⟨d,(.live s,xs),.owed k (.idle 0)⟩ (.reserve k b)
        ⟨d,(.held s b (Image.capture (b.job p.cfg s)),xs),.owed k (.idle 0)⟩
  | write {d k a s b i xs} : Step ⟨d,(.held s b i,xs),.owed k (.idle a)⟩ (.write k a b)
      ⟨d,(.held s b i,xs),.owed k (.writing a)⟩
  | failed {d k n a} : Step ⟨d,n,.owed k (.writing a)⟩ (.failed k a) ⟨d,n,.owed k (.idle (a+1))⟩
  | uncertain {d k n a} : Step ⟨d,n,.owed k (.writing a)⟩ (.uncertain k a) ⟨d,n,.owed k (.unknown a)⟩
  | commit {d t k s b i xs a} : Refresh.Step p.fd p.cfg d (.commit k (payment p b)) t →
      Step ⟨d,(.held s b i,xs),.owed k (.writing a)⟩ (.commit k a b)
        ⟨t,(.live (Session.posted p.cfg s b.receipt),xs ++ [⟨b.stamp,b.receipt.call⟩]),.closed⟩
  | stale {s : State} {k} : s.desk.gate ≠ .ready k → Step s (.stale k) s

@[coder_invariant, coder_level 3] def Running (n : Lineage.Node) (io : IOState) : Prop :=
  n.2 = [] ∧ ∃ l stop, Session.ticket p.cfg (Session.initial p.cfg) = some l ∧
    match n.1 with
    | .live s => s = flight p l stop ∧ io = .idle 0
    | .held s .. => s = flight p l stop
    | _ => False

@[coder_invariant, coder_level 3] def Joined (s : State) : Prop :=
  let d := s.desk
  match s.window with
  | .openSlot => d.lock.core.disk = seed p ∧ s.front = start p
  | .owed k io => d.lock.core.disk = seed p ∧ d.gate = .ready k ∧ Running p s.front io
  | .closed => d.gate = .free ∧ ∃ t, s.front.1 = .live t ∧
      d.lock.core.disk = durable p t ∧ t.bill.calls = 1 ∧ s.front.2.length = 1

@[coder_level 1] def Init (s : State) := s = initial p
@[coder_invariant, coder_level 3] def Valid (s : State) :=
  Lineage.Valid p.cfg p.origin s.front ∧ Refresh.Valid p.fd p.cfg s.desk ∧ Joined p s

@[coder_level 3] def Owns (d : Refresh.State) (k : Lease.Key) :=
  d.gate = .ready k ∧ d.lock.evidence = some (k,p.fd) ∧
  d.lock.core.held.map Lease.Writer.key = some k ∧ k.epoch = d.lock.core.epoch ∧
  (d.localView k.process).saved = d.lock.core.disk

-- A necessary model guard, not a sufficient authorization for Rust effects.
-- Stage separately checks the exact outstanding (lease, attempt).
@[coder_level 3] def Authority (s : State) : Event → Prop
  | .manage a => setup a ∧ Refresh.Allowed p.fd p.cfg s.desk a
  | .send k id => Owns p s.desk k ∧ Session.Permit p.cfg (Footprint.state s.front.1) (.send id)
  | .cancel k => Owns p s.desk k ∧ ∃ w, s.front.1 = .live w
  | .reserve k b => Owns p s.desk k ∧ Session.Permit p.cfg (Footprint.state s.front.1) b.post ∧
      ∃ w, s.front.1 = .live w ∧ Selective.Tool Selective.singleton b.receipt ∧
        Selective.Allocated p.origin.supply w b
  | .write k _ b | .commit k _ b => Owns p s.desk k ∧ (Reservation.view s.front.1).2 = some b ∧
      Session.Permit p.cfg (Footprint.state s.front.1) b.post ∧ b.stamp ∉ s.front.2.map Lineage.Entry.stamp
  | .failed k _ | .uncertain k _ => Owns p s.desk k
  | .stale k => s.desk.gate ≠ .ready k

@[coder_level 1] def Stage (s : State) : Event → Prop
  | .manage _ | .send .. => s.window = .openSlot
  | .cancel k | .reserve k _ => s.window = .owed k (.idle 0)
  | .write k a _ => s.window = .owed k (.idle a)
  | .failed k a | .uncertain k a | .commit k a _ => s.window = .owed k (.writing a)
  | .stale _ => True

@[coder_level 3] def EffectAllowed (s : State) (e : Event) := Stage s e ∧ Authority p s e

@[coder_level 3] def system : Machine State Event := ⟨Init p,Step p,Valid p,EffectAllowed p⟩

@[coder_level 3] def front : Projection (system p) (Lineage.system p.cfg p.origin) where
  state := State.front
  event := frontEvent
  start := by rintro _ rfl; exact ⟨⟨_,⟨rfl,p.admissible⟩,rfl⟩,rfl⟩
  simulate := by
    intro s a t hit
    change Step p s a t at hit
    cases hit with
    | send _ h => exact Lineage.Step.run (.accept trivial h)
    | cancel => exact Lineage.Step.run (.accept (e := .cancel) trivial rfl)
    | reserve h => exact Lineage.Step.run (.reserve h)
    | commit => exact Lineage.Step.run .settle
    | _ => rfl

@[coder_level 3] def desk : Projection (system p) (Refresh.system p.fd p.cfg (seed p)) where
  state := State.desk
  event := deskEvent p
  start := by rintro _ rfl; exact ⟨rfl,seeded p⟩
  simulate := by
    intro s a t hit
    change Step p s a t at hit
    cases hit with
    | manage _ h | commit h => exact h
    | _ => rfl

@[coder_level 3] theorem owns {d : Refresh.State} {k} (v : Refresh.Valid p.fd p.cfg d) (ready : d.gate = .ready k) :
    Owns p d k := by
  have held : d.lock.core.held.map Lease.Writer.key = some k := by rw [← v.2.1,ready]; rfl
  refine ⟨ready, ?_, held, ?_, by rw [v.2.2 k ready]⟩
  · rw [v.1.2]; cases h : d.lock.core.held <;> simp [h] at held ⊢; exact held
  · cases h : d.lock.core.held with
    | none => simp [h] at held
    | some w => simp [h] at held; rw [← held]; exact (v.1.1.2 w h).2

@[coder_level 2] theorem setup_frame {d t a} (before : setup a) (hit : Refresh.Step p.fd p.cfg d a t) :
    t.lock.core.disk = d.lock.core.disk := by
  cases hit with
  | commit => contradiction
  | refresh => simp only [Refresh.updated]; split <;> rfl
  | _ => rfl

@[coder_level 3] theorem holding {d k z i b s xs}
    (ok : Valid p ⟨d,(.held s b i,xs),.owed k z⟩) :
    Owns p d k ∧ Session.Permit p.cfg s b.post ∧ b.stamp ∉ xs.map Lineage.Entry.stamp := by
  exact ⟨owns p ok.2.1 ok.2.2.2.1,ok.1.1.1.1.2 b rfl,ok.1.2.2.2⟩

@[coder_level 3] theorem bridge {s e t} (ok : Valid p s) (hit : Step p s e t) :
    Authority p s e ∧ Joined p t := by
  cases hit with
  | @manage d t a n before h =>
    exact ⟨⟨before,((Refresh.safe p.fd p.cfg (seed p)).transition d a t ok.2.1 h).1⟩,
      (setup_frame p before h).trans ok.2.2.1,ok.2.2.2⟩
  | @send d k s t id xs ready h =>
    have frontEq : (Phase.live s,xs) = start p := ok.2.2.2
    change (Phase.live s,xs) = (.live (Session.initial p.cfg),[]) at frontEq
    cases frontEq
    obtain ⟨rfl,l,tk,rfl⟩ := Session.sent p.cfg h
    exact ⟨⟨owns p ok.2.1 ready,(Session.ticket_spec p.cfg _ l tk).1⟩,
      ok.2.2.1,ready,rfl,l,false,tk,rfl,rfl⟩
  | @cancel d k s xs =>
    obtain ⟨disk,ready,empty,l,stop,tk,eq,free⟩ := ok.2.2
    change s = flight p l stop at eq
    subst s
    exact ⟨⟨owns p ok.2.1 ready,_,rfl⟩,disk,ready,empty,l,true,tk,rfl,rfl⟩
  | @reserve d k s xs b offer =>
    obtain ⟨disk,ready,empty,l,stop,tk,eq,_⟩ := ok.2.2
    have edge : Selective.Step p.cfg p.origin.supply (.live s) (.reserve Selective.singleton b) _ :=
      .reserve offer
    have permit := (Selective.simulate p.cfg p.origin.supply ok.1.1 edge).1.2.2
    exact ⟨⟨owns p ok.2.1 ready,permit,s,rfl,offer.1,offer.2.1⟩,disk,ready,empty,l,stop,tk,eq⟩
  | write =>
    obtain ⟨owner,permit,fresh⟩ := holding p ok
    exact ⟨⟨owner,rfl,permit,fresh⟩,ok.2.2⟩
  | @failed d k n a | @uncertain d k n a =>
    obtain ⟨disk,ready,empty,l,stop,tk,eq⟩ := ok.2.2
    refine ⟨owns p ok.2.1 ready,disk,ready,empty,l,stop,tk,?_⟩
    cases n with
    | mk phase book => cases phase <;> simp_all only [reduceCtorEq,and_false]
  | @commit d t k s b i xs a h =>
    obtain ⟨owner,permit,fresh⟩ := holding p ok
    obtain ⟨disk,_,empty,l,stop,tk,eq⟩ := ok.2.2
    change s = flight p l stop at eq
    change xs = [] at empty
    subst s xs
    obtain ⟨_,_,cache,after,free⟩ := Refresh.latest p.fd p.cfg ok.2.1 h
    change d.lock.core.disk = seed p at disk
    rw [cache,disk,collapse p tk stop] at after
    exact ⟨⟨owner,rfl,permit,fresh⟩,free,_,rfl,after,rfl,rfl⟩
  | stale off => exact ⟨off,ok.2.2⟩

@[coder_level 3] theorem safe : Safe (system p) := by
  apply combine (front p) (desk p) (Lineage.safe p.cfg p.origin)
    (Refresh.safe p.fd p.cfg (seed p)) (Joined p)
  · intro s; exact Iff.rfl
  · rintro _ rfl; exact ⟨rfl,rfl⟩
  · intro s e t ok hit
    obtain ⟨auth,join⟩ := bridge p ok hit
    refine ⟨⟨?_,auth⟩,join⟩
    change Step p s e t at hit
    cases hit <;> first | rfl | trivial

-- Permit alone cannot inspect a stamp, journal basis, or tool shape.
@[coder_level 3] theorem reserve_exact {s k b} (reach : Reachable (system p) s) :
    EffectAllowed p s (.reserve k b) ↔ ∃ t, Step p s (.reserve k b) t := by
  constructor
  · obtain ⟨d,⟨n,xs⟩,w⟩ := s
    rintro ⟨stage,_,permit,u,live,tool,allocated⟩
    change w = .owed k (.idle 0) at stage
    change n = .live u at live
    subst n w
    exact ⟨_,.reserve ⟨tool,allocated,permit.1,permit.2.1⟩⟩
  · rintro ⟨t,hit⟩; exact (safe p).dispatch reach hit

@[coder_level 3] theorem cancel_exact {s k} (reach : Reachable (system p) s) :
    EffectAllowed p s (.cancel k) ↔ ∃ t, Step p s (.cancel k) t := by
  constructor
  · obtain ⟨d,⟨n,xs⟩,w⟩ := s
    rintro ⟨stage,_,u,live⟩
    change w = .owed k (.idle 0) at stage
    change n = .live u at live
    subst n w
    exact ⟨_,.cancel⟩
  · rintro ⟨t,hit⟩; exact (safe p).dispatch reach hit

@[coder_level 3] theorem wrong_stamp {s t k b} (reach : Reachable (system p) s)
    (hit : Step p s (.reserve k b) t) :
    let c := {b with stamp := b.stamp + 1}
    Stage s (.reserve k c) ∧ Owns p s.desk k ∧
      Session.Permit p.cfg (Footprint.state s.front.1) c.post ∧
      ¬EffectAllowed p s (.reserve k c) ∧ ¬EffectAllowed p t (.cancel k) := by
  intro c
  obtain ⟨stage,owner,permit,u,live,_,allocated⟩ := (safe p).dispatch reach hit
  refine ⟨stage,owner,permit,?_,?_⟩
  · rintro ⟨_,_,_,v,same,_,wrong⟩
    cases Phase.live.inj (live.symm.trans same)
    exact Nat.succ_ne_self _ (wrong.1.trans allocated.1.symm)
  · cases hit; rintro ⟨_,_,_,bad⟩; cases bad

@[coder_level 3] theorem both {s} (r : Reachable (system p) s) :
    Reachable (Lineage.system p.cfg p.origin) s.front ∧
    Reachable (Refresh.system p.fd p.cfg (seed p)) s.desk ∧
    Reachable (Lease.system p.cfg (seed p)) s.desk.lock.core ∧ Joined p s :=
  ⟨(front p).reachable r,(desk p).reachable r,
    ((Refresh.projection p.fd p.cfg (seed p)).compose
     (LockIdentity.projection p.fd p.cfg (seed p))).reachable ((desk p).reachable r),
    ((safe p).reachable r).2.2⟩

-- The checked cache really is the source of the ticket, not just some
-- other session with an equal owner number or call count.
@[coder_level 3] theorem dispatch_link {s t k id} (h : Reachable (system p) s)
    (hit : Step p s (.send k id) t) :
    let source := GoalResume.reset p.cfg (s.desk.localView k.process).saved
    source = Footprint.state s.front.1 ∧ Session.Permit p.cfg source (.send id) ∧
    s.desk.lock.evidence = some (k,p.fd) := by
  have valid := (safe p).reachable h
  have auth := (bridge p valid hit).1
  cases hit with
  | @send d k f t id xs ready send =>
    have eq : (Phase.live f,xs) = start p := valid.2.2.2
    have cache := auth.1.2.2.2.2
    have source : GoalResume.reset p.cfg (d.localView k.process).saved = f := by
      change (d.localView k.process).saved = d.lock.core.disk at cache
      have disk : d.lock.core.disk = seed p := valid.2.2.1
      rw [cache,disk,reset_seed]
      exact (congrArg (fun n : Lineage.Node => Footprint.state n.1) eq).symm
    exact ⟨source,source.symm ▸ auth.2,auth.1.2.1⟩

@[coder_level 3] theorem durable_book {s} (h : Reachable (system p) s)
    (closed : s.window = .closed) :
    let disk := s.desk.lock.core.disk
    disk.state.bill = (s.front.2.map Lineage.Entry.call).foldl Accounting.record {} ∧
    disk.state.goal = (Footprint.state s.front.1).goal ∧ (s.front.2.map Lineage.Entry.stamp).Nodup := by
  have v := (safe p).reachable h
  have rel : Joined p s := v.2.2
  simp only [Joined,closed] at rel
  obtain ⟨_,f,eq,paid,_⟩ := rel
  have linked : Lineage.Match p.origin s.front.2 s.front.1 := v.1.2
  rw [eq] at linked
  change Lineage.Linked p.origin s.front.2 f at linked
  dsimp only
  rw [paid,eq]
  exact ⟨linked.2.1,rfl,Lineage.unique p.origin linked⟩

@[coder_level 1] abbrev Trace := Execution (system p) (fun e => [e])

-- Only participant traces filter events. The parent exposes every event.
@[coder_level 3] theorem projectTrace {S E : Type} {m : Machine S E} (a : Projection (system p) m)
    {s t xs} (run : Trace p s xs t) :
    Execution m (fun e => [e]) (a.state s) (xs.filterMap a.event) (a.state t) := by
  induction run with
  | nil => exact .nil
  | @cons s e u xs t hit _ ih =>
    have sim := a.simulate _ _ _ hit
    cases h : a.event e with
    | none => simp only [List.singleton_append,List.filterMap_cons,h] at sim ⊢; rwa [← sim]
    | some f => simp only [List.singleton_append,List.filterMap_cons,h] at sim ⊢; exact .cons sim ih

-- Same global prefix, not two separately selected executions.
@[coder_level 4] theorem provenance {s t xs k a b} (run : Trace p (initial p) xs s)
    (hit : Step p s (.commit k a b) t) :
    (∃ x out, (out = Refresh.Outcome.current ∨ out = .reloaded) ∧ x.sameId = true ∧
      x.sameCwd = true ∧ Refresh.Event.refresh k x out ∈ xs.filterMap (deskEvent p)) ∧
    Lineage.Action.run (.reserve Selective.singleton b) ∈ xs.filterMap frontEvent ∧
    t.front.2 = s.front.2 ++ [⟨b.stamp,b.receipt.call⟩] ∧
    t.desk.lock.core.disk = durable p (Footprint.state t.front.1) ∧
    t.desk.lock.core.disk.state.bill = Accounting.record (Footprint.state s.front.1).bill b.receipt.call := by
  have left : Lineage.Trace p.cfg p.origin (start p) (xs.filterMap frontEvent) s.front :=
    projectTrace p (front p) run
  have right : Refresh.Trace p.fd p.cfg (seed p) (Refresh.initial (seed p))
      (xs.filterMap (deskEvent p)) s.desk := projectTrace p (desk p) run
  have valid := (safe p).reachable (run.reachable (.start rfl))
  have after := (bridge p valid hit).2
  cases hit with
  | @commit d t _ f _ i book _ close =>
    obtain ⟨_,_,_,pre,tail,x,out,seq,verdict,sid,cwd,_⟩ := Refresh.writer (seeded p) right close
    refine ⟨⟨x,out,verdict,sid,cwd,by rw [seq]; simp⟩,?_,rfl,?_⟩
    · rcases Lineage.held_origin p.cfg p.origin left with ⟨bad,_⟩ | ⟨ys,zs,eq,_⟩
      · cases bad
      · rw [eq]; simp
    · obtain ⟨_,z,eq,full,_⟩ := after
      change Phase.live (Session.posted p.cfg f b.receipt) = .live z at eq
      cases eq
      exact ⟨full,congrArg (fun d : GoalResume.Saved => d.state.bill) full⟩

-- Frame and support at participant granularity. Reads are operational
-- dependencies of Step; pre-dispatch Authority additionally consults the desk.
@[coder_level 0] inductive Part | desk | front | window deriving DecidableEq

@[coder_level 2] def reads : Event → List Part
  | .manage _ => [.desk,.window]
  | .stale _ => [.desk]
  | .failed .. | .uncertain .. => [.window]
  | .cancel _ | .reserve .. | .write .. => [.window,.front]
  | .send .. | .commit .. => [.desk,.front,.window]

@[coder_level 2] def writes : Event → List Part
  | .manage _ => [.desk]
  | .send .. => [.front,.window]
  | .cancel _ | .reserve .. => [.front]
  | .write .. | .failed .. | .uncertain .. => [.window]
  | .commit .. => [.desk,.front,.window]
  | .stale _ => []

@[coder_level 0] def Same (s t : State) : Part → Prop
  | .desk => s.desk = t.desk
  | .front => s.front = t.front
  | .window => s.window = t.window

@[coder_level 3] theorem frame {s t e} (hit : Step p s e t) (f : Part) (out : f ∉ writes e) : Same s t f := by
  cases hit <;> cases f <;> first | rfl | exact False.elim (out (by simp [writes]))

@[coder_level 1] def Agree (s t : State) (fields : List Part) :=
  (Part.desk ∈ fields → s.desk = t.desk) ∧ (Part.front ∈ fields → s.front = t.front) ∧
    (Part.window ∈ fields → s.window = t.window)

-- Changing only unread participants cannot disable this transition or
-- alter its written projections. No validity premise or post-state guard.
@[coder_level 3] theorem replay {s t e u} (hit : Step p s e t) (h : Agree s u (reads e)) :
    ∃ v, Step p u e v ∧ Agree t v (writes e) := by
  obtain ⟨d,n,w⟩ := u
  cases hit <;> simp [Agree,reads] at h
  case manage before ready =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨_,.manage before ready,by simp [Agree,writes]⟩
  case send ready grant =>
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨_,.send ready grant,by simp [Agree,writes]⟩
  case commit post =>
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨_,.commit post,by simp [Agree,writes]⟩
  case stale off =>
    rw [← h]; exact ⟨_,.stale off,by simp [Agree,writes]⟩
  case failed => subst w; exact ⟨_,.failed,by simp [Agree,writes]⟩
  case uncertain => subst w; exact ⟨_,.uncertain,by simp [Agree,writes]⟩
  case cancel => obtain ⟨rfl,rfl⟩ := h; exact ⟨_,.cancel,by simp [Agree,writes]⟩
  case reserve offered => obtain ⟨rfl,rfl⟩ := h; exact ⟨_,.reserve offered,by simp [Agree,writes]⟩
  case write => obtain ⟨rfl,rfl⟩ := h; exact ⟨_,.write,by simp [Agree,writes]⟩

@[coder_level 1] def permissionReads (a : Event) := Part.desk :: reads a

@[coder_level 3] theorem permission_support {s t e} (h : Agree s t (permissionReads e)) :
    EffectAllowed p s e ↔ EffectAllowed p t e := by
  obtain ⟨d,n,w⟩ := s
  obtain ⟨d',n',w'⟩ := t
  cases e <;> simp [Agree,permissionReads,reads] at h <;>
    simp_all only [EffectAllowed,Stage,Authority]

-- Both acknowledged and possibly-committed writes exclude resubmission.
@[coder_invariant, coder_level 1] def Terminal : Window → Prop
  | .closed | .owed _ (.unknown _) => True
  | _ => False

@[coder_level 2] theorem terminal {s : State} (h : Terminal s.window) {t xs} (run : Trace p s xs t) :
    t = s ∧ ∀ e ∈ xs, ∃ j, e = Event.stale j := by
  induction run with
  | nil => exact ⟨rfl,by simp⟩
  | @cons s e u xs t hit tail ih =>
    change Step p s e u at hit
    cases hit <;> try exact False.elim h
    obtain ⟨eq,only⟩ := ih h
    refine ⟨eq,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | later
    · exact ⟨_,rfl⟩
    · exact only _ later

-- The old process may be the current process; a key still needs its epoch.
@[coder_level 3] theorem stale_block {a : Nat} {s : State} {k : Lease.Key} {b : Binding} (reach : Reachable (system p) s)
    (past : k.epoch < s.desk.lock.core.epoch) :
    Step p s (.stale k) s ∧ ¬ EffectAllowed p s (.write k a b) ∧
    ¬ EffectAllowed p s (.commit k a b) ∧ ∀ t, ¬ Step p s (.commit k a b) t := by
  have off : s.desk.gate ≠ .ready k := fun ready =>
    Nat.ne_of_lt past (owns p ((safe p).reachable reach).2.1 ready).2.2.2.1
  have reject : ¬ EffectAllowed p s (.commit k a b) := fun a => off a.2.1.1
  exact ⟨.stale off,fun a => off a.2.1.1,reject,fun _ hit => reject ((safe p).dispatch reach hit)⟩

-- A locally legal release after dispatch is NOT a joint step. Even both
-- reachable children, with exactly the right payload, do not suffice.
@[coder_level 3] theorem torn {d n k io} (reach : Reachable (system p) ⟨d,n,.owed k io⟩) :
    let released := Refresh.close d d.lock.core.disk
    Reachable (Refresh.system p.fd p.cfg (seed p)) released ∧
    Reachable (Lineage.system p.cfg p.origin) n ∧
    ¬ Reachable (system p) ⟨released,n,.owed k io⟩ := by
  intro released
  have v := (safe p).reachable reach
  have ready : d.gate = .ready k := v.2.2.2.1
  have key := (owns p v.2.1 ready).2.2.1
  obtain ⟨w,hw,_⟩ := Option.map_eq_some_iff.mp key
  refine ⟨.next ((desk p).reachable reach) (Refresh.Step.release w hw),
    (front p).reachable reach,?_⟩
  intro bad
  have impossible : Refresh.Gate.free = .ready k := ((safe p).reachable bad).2.2.2.1
  cases impossible

-- Relate the executable screen (which does not require an equality
-- decider for receipts) to the one constructor permitted to fill this slot.
@[coder_level 3] theorem screened {s t k b} (hit : Step p s (.reserve k b) t) :
    Selective.offer p.cfg p.origin.supply (Footprint.state s.front.1)
        Selective.singleton b.id b.receipt = (.reserve Selective.singleton b,t.front.1) := by
  cases hit with
  | reserve offer => exact (Selective.capture_exact p.cfg p.origin.supply offer).1

-- The ingress screen is a proposal, not an implementation API. A rejected
-- packet is not an event. Routing a success still requires the frozen binding.
@[coder_level 1] inductive Ack where
  | failed | uncertain | saved (b : Binding)

@[coder_level 0] def Ack.event (k : Lease.Key) (a : Nat) : Ack → Event
  | .failed => .failed k a
  | .uncertain => .uncertain k a
  | .saved b => .commit k a b

@[coder_level 1] def routeAck (w : Window) (k : Lease.Key) (a : Nat) (r : Ack) : Option Event :=
  if w = .owed k (.writing a) then some (r.event k a) else none

@[coder_level 2] theorem stale_ack {s : State} {k a} (miss : s.window ≠ .owed k (.writing a)) (r : Ack) :
    routeAck s.window k a r = none ∧ ¬ EffectAllowed p s (r.event k a) ∧
    ∀ t, ¬ Step p s (r.event k a) t := by
  refine ⟨ite_eq_right miss,fun allowed => miss ?_,?_⟩
  · cases r <;> exact allowed.1
  · intro t hit
    cases r <;> cases hit <;> exact miss rfl

-- An exact attempt id cannot authorize a substituted receipt.
@[coder_level 3] theorem substituted {s : State} {b c : Binding}
    (frozen : (Reservation.view s.front.1).2 = some b) (changed : b ≠ c) (k a) :
    ¬ EffectAllowed p s (.commit k a c) ∧ ∀ t, ¬ Step p s (.commit k a c) t := by
  constructor
  · intro ok; exact changed (Option.some.inj (frozen.symm.trans ok.2.2.1))
  · intro t hit; cases hit; exact changed (Option.some.inj frozen.symm)

-- A suffix invariant established by failure, not required at initialization.
@[coder_invariant, coder_level 1] def Retired (a : Nat) : Window → Prop
  | .openSlot => False
  | .owed _ (.idle n) | .owed _ (.writing n) => a < n
  | .owed _ (.unknown _) | .closed => True

@[coder_level 1] theorem advances {s t e a} (past : Retired a s.window) (hit : Step p s e t) :
    Retired a t.window := by
  cases hit <;> first | exact past | exact False.elim past | trivial | exact Nat.lt_succ_of_lt past

@[coder_level 2] theorem no_reuse {s u t k a xs} (failure : Step p s (.failed k a) u) (tail : Trace p u xs t) :
    u.front = s.front ∧ u.desk = s.desk ∧ u.window = .owed k (.idle (a+1)) ∧
    (∀ j b v, ¬ Step p t (.write j a b) v) ∧
    ∀ j r, routeAck t.window j a r = none ∧ ¬ EffectAllowed p t (r.event j a) ∧
      ∀ v, ¬ Step p t (r.event j a) v := by
  have past : Retired a u.window := by cases failure; exact Nat.lt_succ_self _
  have still : Retired a t.window := by
    clear failure
    induction tail with
    | nil => exact past
    | cons hit _ ih => exact ih (advances p past hit)
  refine ⟨by cases failure; rfl,by cases failure; rfl,by cases failure; rfl,?_,?_⟩
  · intro j b v hit; cases hit; exact Nat.lt_irrefl a still
  · intro j r
    apply stale_ack p _ r
    intro eq; rw [eq] at still; exact Nat.lt_irrefl a still

-- No physical outcome is inferred from silence. Preserve the pending image
-- and both confirmed projections; neither retry nor a late success can settle.
@[coder_level 2] theorem no_replay {s u t k a xs} (lost : Step p s (.uncertain k a) u) (tail : Trace p u xs t) :
    t = u ∧ t.front = s.front ∧ t.desk = s.desk ∧ t.window = .owed k (.unknown a) ∧
    (∀ e ∈ xs, ∃ j, e = Event.stale j) ∧ (∀ j i b v, ¬ Step p t (.write j i b) v) ∧
    ∀ j i r, routeAck t.window j i r = none ∧ ∀ v, ¬ Step p t (r.event j i) v := by
  have last : u.window = .owed k (.unknown a) := by cases lost; rfl
  obtain ⟨rfl,h⟩ := terminal p (by rw [last]; trivial) tail
  refine ⟨rfl,by cases lost; rfl,by cases lost; rfl,last,h,?_,?_⟩
  · intro j i b v hit; cases hit; cases last
  · intro j i r; have off := stale_ack p (s := t) (k := j) (a := i) (by rw [last]; intro eq; cases eq) r
    exact ⟨off.1,off.2.2⟩

-- Enabledness, not fairness: no premise about receiving a response, a
-- successful store step or even the existence of a held binding is needed.
@[coder_level 3] theorem enabled {s : State} {k a} (reach : Reachable (system p) s)
    (busy : s.window = .owed k (.writing a)) :
    ∃ b, (Reservation.view s.front.1).2 = some b ∧
      (∃ u v, Step p s (.failed k a) u ∧ Step p u (.write k (a+1) b) v) ∧
      (∃ z, Step p s (.uncertain k a) z) ∧
      ∃ t, Step p s (.commit k a b) t ∧ Reachable (system p) t ∧
        t.desk.lock.core.held = none ∧ t.front.2 = [⟨b.stamp,b.receipt.call⟩] ∧
        t.desk.lock.core.disk.state.bill = Accounting.record {} b.receipt.call := by
  obtain ⟨d,⟨phase,xs⟩,w⟩ := s
  change w = _ at busy
  subst w
  have ok := (safe p).reachable reach
  obtain ⟨_,ready,empty,l,stop,_,live⟩ := ok.2.2
  change xs = [] at empty
  subst xs
  change d.gate = .ready k at ready
  obtain ⟨writer,held,rfl⟩ := Option.map_eq_some_iff.mp (owns p ok.2.1 ready).2.2.1
  cases phase with
  | live => cases live.2
  | down | stopped => exact False.elim live
  | held f b i =>
    have save : Refresh.Step p.fd p.cfg d (.commit writer.key (payment p b))
        (Refresh.savedAfter p.cfg d writer (payment p b)) := .commit writer _ held ready
    have step := Step.commit (s := f) (i := i) (xs := []) (a := a) save
    have done := Reachable.next reach step
    refine ⟨b,rfl,⟨_,_,.failed,.write⟩,⟨_,.uncertain⟩,_,step,done,rfl,rfl,?_⟩
    exact (durable_book p done rfl).1

-- Backwards through an arbitrary suffix: a pending write was either there
-- throughout, or a matching send-to-store occurred after the start.
@[coder_level 2] theorem write_origin {s t xs k a b} (run : Trace p s xs t)
    (busy : t.window = .owed k (.writing a)) (has : (Reservation.view t.front.1).2 = some b) :
    (s = t ∧ ∀ e ∈ xs, ∃ j, e = Event.stale j) ∨
    ∃ pre post, xs = pre ++ .write k a b :: post ∧ ∀ e ∈ post, ∃ j, e = Event.stale j := by
  induction run with
  | nil => exact .inl ⟨rfl,by simp⟩
  | @cons s e u xs t hit _ ih =>
    rcases ih busy has with ⟨rfl,inert⟩ | ⟨pre,post,eq,inert⟩
    · change Step p s e u at hit
      cases hit <;> try solve | cases busy
      case stale =>
        refine .inl ⟨rfl,?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | later
        · exact ⟨_,rfl⟩
        · exact inert _ later
      case write =>
        cases busy
        cases has
        exact .inr ⟨[],xs,rfl,inert⟩
    · exact .inr ⟨e :: pre,post,by simp [eq],inert⟩

-- Every successful save comes from the very last non-refusal, publishes the
-- frozen debit and leaves no future write, even if the same ACK arrives again.
@[coder_level 4] theorem settled {s t z xs ys k a b} (run : Trace p (initial p) xs s)
    (saved : Step p s (.commit k a b) t) (tail : Trace p t ys z) :
    (∃ pre post, xs = pre ++ .write k a b :: post ∧ ∀ e ∈ post, ∃ j, e = Event.stale j) ∧
    routeAck s.window k a (.saved b) = some (.commit k a b) ∧
    z = t ∧ z.front.2 = [⟨b.stamp,b.receipt.call⟩] ∧
    z.desk.lock.core.disk.state.bill = Accounting.record {} b.receipt.call ∧
    (∀ e ∈ ys, ∃ j, e = Event.stale j) ∧ ∀ j i r, routeAck z.window j i r = none := by
  have reach : Reachable (system p) s := run.reachable (.start rfl)
  have stage : s.window = .owed k (.writing a) := ((safe p).dispatch reach saved).1
  have payload := ((safe p).dispatch reach saved).2.2.1
  have endgate : t.window = .closed := by cases saved; rfl
  have empty : s.front.2 = [] := by
    have link := (both p reach).2.2.2
    simp only [Joined,stage] at link
    exact link.2.2.1
  have book := (provenance p run saved).2.2.1
  have bill := (durable_book p (.next reach saved) endgate).1
  obtain ⟨rfl,later⟩ := terminal p (by rw [endgate]; trivial) tail
  rw [empty,List.nil_append] at book
  refine ⟨?_,ite_eq_left stage,rfl,book,?_,later,?_⟩
  · rcases write_origin p run stage payload with ⟨rfl,_⟩ | h
    · cases stage
    · exact h
  · rw [bill,book]; rfl
  · intro j i r; exact ite_eq_right (by rw [endgate]; intro h; cases h)

namespace Example

@[coder_level 0] def other : Lease.Key := ⟨7,1⟩
@[coder_level 0] def key : Lease.Key := ⟨7,2⟩
@[coder_level 1] def first := Refresh.claimed p.fd (Refresh.initial (seed p)) other
@[coder_level 1] def prior := Refresh.updated (first p) other .current
@[coder_level 1] def released := Refresh.close (prior p) (seed p)
@[coder_level 1] def acquired := Refresh.claimed p.fd (released p) key
@[coder_level 1] def checked := Refresh.updated (acquired p) key .current
@[coder_level 0] def visit := Session.fresh p.cfg (Session.initial p.cfg)

@[coder_level 1] def frozen (l : Sigil.Ledger) (r : Session.Receipt) (stop : Bool := true) :=
  Selective.bind p.origin.supply (flight p l stop) (visit p) r

@[coder_level 1] def waiting (l : Sigil.Ledger) (r : Session.Receipt) (stop : Bool := true) : State :=
  let s := flight p l stop
  let b := frozen p l r stop
  ⟨checked p,(.held s b (Image.capture (b.job p.cfg s)),[]),.owed key (.writing 1)⟩

@[coder_level 1] def path (l : Sigil.Ledger) (r : Session.Receipt) (stop : Bool := true) : List Event :=
  let b := frozen p l r stop
  [.manage (.reclaim 7 (.path p.fd) (.lease (.acquired other))),.manage (.refresh other {} .current),
   .manage (.release other),
   .manage (.reclaim 7 (.path p.fd) (.lease (.acquired key))),.manage (.refresh key {} .current),
   .send key (visit p)] ++ (if stop then [.cancel key] else []) ++
   [.reserve key b,.stale other,.write key 0 b,.failed key 0,.write key 1 b]

@[coder_level 3] theorem progress {l : Sigil.Ledger} (grant : Session.ticket p.cfg (Session.initial p.cfg) = some l)
    {r : Session.Receipt} (tool : r.update = .complete) (stop : Bool := true) :
    Trace p (initial p) (path p l r stop) (waiting p l r stop) := by
  have old : Refresh.Step p.fd p.cfg (Refresh.initial (seed p))
      (.reclaim 7 (.path p.fd) (.lease (.acquired other))) (first p) := .take 7 rfl
  have once : Refresh.Step p.fd p.cfg (first p) (.refresh other {} .current) (prior p) :=
    .refresh (k := other) {} rfl (fun _ => rfl)
  have give : Refresh.Step p.fd p.cfg (prior p) (.release other) (released p) :=
    .release ⟨other,seed p⟩ rfl
  have take : Refresh.Step p.fd p.cfg (released p)
      (.reclaim 7 (.path p.fd) (.lease (.acquired key))) (acquired p) := .take 7 rfl
  have ready : Refresh.Step p.fd p.cfg (acquired p) (.refresh key {} .current) (checked p) :=
    .refresh (k := key) {} rfl (fun _ => rfl)
  have send : Session.step p.cfg (Session.initial p.cfg) (.send (visit p)) =
      some (Session.dispatched (Session.initial p.cfg) l) := by simp [Session.step,visit,grant]
  have offer : Selective.Offer p.cfg p.origin.supply (flight p l stop)
      Selective.singleton (frozen p l r stop) := ⟨⟨rfl,tool⟩,⟨rfl,rfl⟩,rfl,rfl⟩
  have reject : (checked p).gate ≠ .ready other := by change Refresh.Gate.ready key ≠ .ready other; decide
  refine .cons (Step.manage trivial old) (.cons (Step.manage trivial once)
    (.cons (Step.manage trivial give) ?_))
  refine .cons (Step.manage trivial take) (.cons (Step.manage trivial ready)
    (.cons (Step.send rfl send) ?_))
  cases stop
  · exact .cons (Step.reserve offer) (.cons (Step.stale reject)
      (.cons Step.write (.cons Step.failed (.cons Step.write .nil))))
  · exact .cons Step.cancel (.cons (Step.reserve offer) (.cons (Step.stale reject)
      (.cons Step.write (.cons Step.failed (.cons Step.write .nil)))))

-- Construct the commit; do not assume that the writer can close.
@[coder_level 4] theorem productive {l : Sigil.Ledger} (grant : Session.ticket p.cfg (Session.initial p.cfg) = some l)
    {r : Session.Receipt} (tool : r.update = .complete) (stop : Bool := true) :
    let s := waiting p l r stop
    let b := frozen p l r stop
    Reachable (system p) s ∧ (Footprint.state s.front.1).cancelled = stop ∧
    s.desk.lock.core.disk.state.bill.calls = 0 ∧ s.front.2 = [] ∧
    (∃ u, Step p s (.uncertain key 1) u ∧ Reachable (system p) u ∧ u.window = .owed key (.unknown 1)) ∧
    ∃ t, Step p s (.commit key 1 b) t ∧ Reachable (system p) t ∧
      t.front.2 = [⟨b.stamp,r.call⟩] ∧ (Footprint.state t.front.1).cancelled = stop ∧
      t.desk.lock.core.disk.state.bill = Accounting.record {} r.call ∧
      t.desk.lock.core.disk.state.goal.used = r.amount.getD 0 ∧ t.desk.lock.core.held = none := by
  intro s b
  have run := progress p grant tool stop
  have reached : Reachable (system p) s := run.reachable (.start rfl)
  obtain ⟨c,frozenEq,_,⟨u,lost⟩,t,edge,done,free,book,bill⟩ :=
    enabled p reached (k := key) (a := 1) rfl
  have eq : c = b := Option.some.inj frozenEq.symm
  subst c
  have paid := (provenance p run edge).2.2.2.1
  dsimp only [s,waiting,b] at lost edge
  refine ⟨reached,rfl,rfl,rfl,⟨u,lost,.next reached lost,by cases lost; rfl⟩,
    t,edge,done,book,?_,bill,?_,free⟩
  · cases edge; rfl
  · rw [paid]; cases edge; change 0 + r.amount.getD 0 = _; exact Nat.zero_add _

@[coder_level 1] def exampleProfile (graph : Bool) : Profile :=
  ⟨Session.fixture 100,by simp [Session.Admissible,Session.fixture,Option.mem_def],
    ⟨3,41⟩,⟨19,fun i => 731+i,by intro i j h; omega⟩,graph,5⟩

@[coder_level 4] theorem witnesses (graph : Bool) :
    let p := exampleProfile graph
    let l : Sigil.Ledger := ⟨63,[visit p]⟩
    let r := GoalResume.billed .complete 2
    let s := waiting p l r
    Trace p (initial p) (path p l r) s ∧
    ∃ t, Step p s (.commit key 1 (frozen p l r)) t ∧ Reachable (system p) t ∧
      (t.front.2.map Lineage.Entry.stamp) = [731] ∧ t.desk.lock.core.disk.state.goal.used = 27 ∧
      t.desk.lock.core.disk.state.bill.calls = 1 ∧ t.desk.lock.core.disk.state.bill.cost = 20000000 := by
  intro p l r s
  have grant : Session.ticket p.cfg (Session.initial p.cfg) = some l := rfl
  obtain ⟨_,_,_,_,_,t,edge,reach,book,_,bill,units,_⟩ := productive p grant (r := r) rfl
  exact ⟨progress p grant rfl,t,edge,reach,by rw [book]; rfl,units,by rw [bill]; rfl,by rw [bill]; rfl⟩

-- With cancellation absent, a current key does not license a retired attempt.
-- Conversely a current attempt does not license a replaced reservation.
@[coder_level 4] theorem controls (graph : Bool) :
    let p := exampleProfile graph
    let l : Sigil.Ledger := ⟨63,[visit p]⟩
    let r := GoalResume.billed .complete 2
    let s := waiting p l r false
    let b := frozen p l r false
    let changed := {b with receipt := {b.receipt with update := .pause}}
    Reachable (system p) s ∧ (Footprint.state s.front.1).cancelled = false ∧
    (∀ response, routeAck s.window key 0 response = none ∧
      ∀ t, ¬ Step p s (response.event key 0) t) ∧
    (∀ t, ¬ Step p s (.commit key 1 changed) t) ∧
    (∃ u, Step p s (.uncertain key 1) u ∧ routeAck u.window key 1 (.saved b) = none) ∧
    ∃ t, Step p s (.commit key 1 b) t ∧ Reachable (system p) t ∧
      t.desk.lock.core.disk.state.bill.calls = 1 ∧ t.desk.lock.core.disk.state.goal.used = 27 ∧
      routeAck t.window key 1 (.saved b) = none := by
  intro p l r s b changed
  have grant : Session.ticket p.cfg (Session.initial p.cfg) = some l := rfl
  obtain ⟨reach,quiet,_,_,⟨u,lost,_,unknown⟩,t,hit,done,_,_,bill,used,_⟩ :=
    productive p grant (r := r) rfl false
  have close : t.window = .closed := by cases hit; rfl
  have different : b ≠ changed := by
    intro eq
    have bad : Goal.Update.complete = .pause := congrArg (fun c : Binding => c.receipt.update) eq
    cases bad
  refine ⟨reach,quiet,?_,(substituted p (s := s) rfl different key 1).2,
    ⟨u,lost,by rw [unknown]; rfl⟩,t,hit,done,by rw [bill]; rfl,used,by rw [close]; rfl⟩
  intro response
  have off : s.window ≠ .owed key (.writing 0) := by
    change Window.owed key (.writing 1) ≠ .owed key (.writing 0); decide
  exact ⟨(stale_ack p off response).1,(stale_ack p off response).2.2⟩

end Example
end Coder.System.Bridge
