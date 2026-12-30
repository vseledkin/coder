import Coder.System.PairJoin
import Coder.System.InputSource

/-! Restricted executable splice: first dispatch pending, source changes,
first post, second logical dispatch. No additional issue or physical send. -/
namespace Coder.System.ForegroundSpine
open SecondWriter (Plan waiting middle one two pending)

@[coder_level 1] structure State where
  auth : PairAuthority.State
  live : Session.State
  edits : List InputSource.Event

@[coder_level 1] inductive Event where
  | input (x : InputSource.Event)
  | sample (seen : Option PairAuthority.Scope)
  | answer
  | send

variable (p : Bridge.Profile) (q : Plan) (a : PairAuthority.Scope) (screen : Bool)

@[coder_level 1] def inputs (xs : List InputSource.Event) :=
  xs.foldl InputSource.update (InputSource.start screen)

@[coder_level 1] def signal : InputSource.Event → Option Session.Event
  | .cancel => some .cancel
  | .line _ => if screen then none else some .enqueue
  | _ => none

@[coder_level 1] def front : Event → Option Session.Event
  | .input x => signal screen x
  | .sample _ => none
  | .answer => some (.post (one p) q.text)
  | .send => some (.send (two p q))

@[coder_level 1] def writer : Event → Option PairAuthority.Event
  | .input _ => none
  | .sample x => some (.sample x)
  | .answer => some (.act (SecondWriter.answer p q))
  | .send => some (.act (SecondWriter.deliver p q))

@[coder_level 1] def advance (s : Session.State) : Option Session.Event → Option Session.State
  | none => some s
  | some e => Session.step p.cfg s e

@[coder_level 2] def choose (s : State) :=
  let i := inputs screen s.edits
  Decision.choose p.cfg p.graph s.live (i.changes.foldl Sample.apply i.inbox)

@[coder_level 2] def ready (s : State) : Bool :=
  decide (choose p screen s = .saved) && s.auth.sampled && PairAuthority.intact a s.auth.observed &&
    decide (q.turn.events = Delivery.success p.cfg ⟨middle p q,a.view⟩)

-- The ticket comes from the actual Session transition. There is no .send
-- argument for it, for queue emptiness, or for a pre-approved outcome.
@[coder_level 3] def next (s : State) : Event → Option State
  | .sample x => some {s with auth := {s.auth with observed := x :: s.auth.observed, sampled := true}}
  | .input x => match s.auth.writer.2 with
    | .first => (advance p s.live (signal screen x)).map fun v =>
        {s with live := v, edits := s.edits ++ [x]}
    | _ => none
  | .answer => match s.auth.writer.2 with
    | .first => if s.auth.writer.1.gate = .ready q.key ∧ q.text.update = .progress then
        (Session.step p.cfg s.live (.post (one p) q.text)).map fun v =>
          {s with live := v, auth := {s.auth with writer := (s.auth.writer.1,.paid), sampled := false}}
      else none
    | _ => none
  | .send => match s.auth.writer.2 with
    | .paid => if ready p q a screen s then
        (Session.step p.cfg s.live (.send (two p q))).map fun v =>
          {s with live := v, auth := {s.auth with writer := (s.auth.writer.1,.sent v.tickets), sampled := false}}
      else none
    | _ => none

@[coder_invariant, coder_level 3] def Link (s : State) : Prop :=
  let i := inputs screen s.edits
  match s.auth.writer.2 with
  | .first => s.live = PendingInputs.latched (waiting p q) i.latched
  | .paid => s.live = InputSource.posted p q i
  | .sent l => s.live = pending p q l ∧ i.latched = [] ∧ WriterGate.lines i = []
  | _ => False

@[coder_invariant, coder_level 3] def Valid (s : State) :=
  Reachable (PairAuthority.system p q a) s.auth ∧ Reachable (Session.machine p.cfg) s.live ∧
    Link p q screen s

@[coder_level 3] def Init (s : State) :=
  (PairAuthority.system p q a).init s.auth ∧ s.edits = [] ∧ s.live = waiting p q

@[coder_level 1] def Stage (s : State) : Event → Prop
  | .sample _ => True
  | .answer | .input _ => s.auth.writer.2 = .first
  | .send => s.auth.writer.2 = .paid

@[coder_level 2] theorem stage {s e t} (h : next p q a screen s e = some t) : Stage s e := by
  cases e <;> cases k : s.auth.writer.2 <;> simp [Stage,k] <;> simp [next,k] at h

@[coder_level 3] def Allowed (s : State) (e : Event) :=
  Coupled.Granted (Session.machine p.cfg) s.live (front p q screen e) ∧
  Coupled.Granted (PairAuthority.system p q a) s.auth (writer p q e) ∧
  Stage s e ∧ (e = .send → (WriterGate.result p q (inputs screen s.edits)).2 = .delivered)

@[coder_level 3] def system : Machine State Event :=
  ⟨Init p q a,fun s e t => next p q a screen s e = some t,Valid p q a screen,Allowed p q a screen⟩

@[coder_level 2] theorem visible (xs : List InputSource.Event) :
    Sample.visible (inputs screen xs).inbox = screen := by
  have fixed (i : WriterGate.Inputs) : (xs.foldl InputSource.update i).inbox = i.inbox := by
    induction xs generalizing i with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons,ih]; cases x <;> rfl
  rw [inputs,fixed]; cases screen <;> rfl

@[coder_level 2] theorem latch (xs : List InputSource.Event) (x : InputSource.Event) :
    advance p (PendingInputs.latched (waiting p q) (inputs screen xs).latched) (signal screen x) =
    some (PendingInputs.latched (waiting p q) (inputs screen (xs ++ [x])).latched) := by
  have h := visible screen xs
  unfold inputs at *
  cases x <;> cases screen <;>
    simp [List.foldl_append,InputSource.update,signal,advance,Session.step,PendingInputs.latched,h]

@[coder_level 3] theorem send_iff {d obs fresh xs live}
    (pre : Reachable (PairAuthority.system p q a) ⟨(d,.paid),obs,fresh⟩)
    (atPaid : live = InputSource.posted p q (inputs screen xs)) :
    let s : State := ⟨⟨(d,.paid),obs,fresh⟩,live,xs⟩
    ready p q a screen s = true ↔ ∃ l, WriterGate.Send p q a d obs fresh (inputs screen xs) l := by
  intro s
  refine Iff.trans ?_ (InputSource.admission p q a pre screen p.graph xs).symm
  simp [ready,choose,s,atPaid,inputs,PairAuthority.intact_iff,and_assoc]

-- Recover the exact Session ticket and matching authority transition.
-- This direction also excludes a deny-all implementation of next.
@[coder_level 3] theorem fire {d obs fresh xs live l}
    (pre : Reachable (PairAuthority.system p q a) ⟨(d,.paid),obs,fresh⟩)
    (atPaid : live = InputSource.posted p q (inputs screen xs))
    (go : WriterGate.Send p q a d obs fresh (inputs screen xs) l) :
    let s : State := ⟨⟨(d,.paid),obs,fresh⟩,live,xs⟩
    next p q a screen s .send = some ⟨⟨(d,.sent l),obs,false⟩,pending p q l,xs⟩ ∧
    Session.step p.cfg live (.send (two p q)) = some (pending p q l) ∧
    (inputs screen xs).latched = [] ∧ WriterGate.lines (inputs screen xs) = [] := by
  intro s
  have ok := (send_iff p q a screen pre atPaid).mpr ⟨l,go⟩
  obtain ⟨_,_,_,_,_,empty,clear,_⟩ := (WriterGate.criterion p q a pre _).mp ⟨l,go⟩
  have fixed : live = middle p q := by
    rw [atPaid]; simp [InputSource.posted,empty,PendingInputs.latched,middle]
  obtain ⟨same,_,grant,_⟩ := WriterGate.send p q a pre go
  rw [same] at grant
  have hit : Session.step p.cfg live (.send (two p q)) = some (pending p q l) := by
    rw [fixed]; simp [Session.step,two,grant,pending]
  exact ⟨by simp [next,s,ok,hit]; rfl,hit,empty,clear⟩

@[coder_level 1] theorem move_advance {s e t} (hit : advance p s e = some t) :
    Coupled.Move (Session.machine p.cfg) s e t := by
  cases e with
  | none => exact (Option.some.inj hit).symm
  | some _ => exact hit

variable {s t : State} {e : Event}
@[coder_level 3] theorem simulate (v : Valid p q a screen s) (hit : next p q a screen s e = some t) :
    Coupled.Move (Session.machine p.cfg) s.live (front p q screen e) t.live ∧
    Coupled.Move (PairAuthority.system p q a) s.auth (writer p q e) t.auth ∧
    (e = .send → (WriterGate.result p q (inputs screen s.edits)).2 = .delivered) ∧
    Link p q screen t := by
  obtain ⟨⟨⟨d,point⟩,obs,b⟩,live,xs⟩ := s
  obtain ⟨pre,_,link⟩ := v
  cases e with
  | sample x =>
    cases hit; exact ⟨rfl,.sample _ _,by simp,link⟩
  | input x =>
    cases point <;> try contradiction
    change live = PendingInputs.latched (waiting p q) (inputs screen xs).latched at link
    subst live
    simp only [next,latch,Option.map_some,Option.some.injEq] at hit
    subst t
    exact ⟨move_advance p (latch p q screen xs x),rfl,by simp,rfl⟩
  | answer =>
    cases point <;> try contradiction
    change live = PendingInputs.latched (waiting p q) (inputs screen xs).latched at link
    subst live
    have post : Session.step p.cfg (PendingInputs.latched (waiting p q) (inputs screen xs).latched)
        (.post (one p) q.text) = some (InputSource.posted p q (inputs screen xs)) := by
      simp [Session.step,InputSource.posted,one,PendingInputs.latched,waiting,Session.dispatched,Session.fresh]
    simp only [next,post,Option.map_some] at hit
    split at hit
    · rename_i ok; cases hit
      exact ⟨post,PairAuthority.Step.act (.answer ok.1 ok.2) (by simp [PairAuthority.needs])
        (by simp [PairAuthority.needs]),by simp,rfl⟩
    · contradiction
  | send =>
    cases point <;> try contradiction
    change live = InputSource.posted p q (inputs screen xs) at link
    have ok : ready p q a screen ⟨⟨(d,.paid),obs,b⟩,live,xs⟩ = true := by
      simp only [next] at hit; split at hit <;> first | assumption | contradiction
    obtain ⟨l,go⟩ := (send_iff p q a screen pre link).mp ok
    obtain ⟨nextHit,post,clean⟩ := fire p q a screen pre link go
    have eq := Option.some.inj (hit.symm.trans nextHit)
    subst t
    exact ⟨post,go.2,fun _ => go.1,rfl,clean⟩

@[coder_level 2] theorem after {S E : Type} {m : Machine S E} {s t e} (r : Reachable m s)
    (hit : Coupled.Move m s e t) : Reachable m t := by
  cases e with
  | none => change t = s at hit; rwa [hit]
  | some f => exact .next r (e := f) hit

@[coder_level 3] theorem safe : Safe (system p q a screen) := by
  constructor
  · intro s start
    obtain ⟨hw,ed,live⟩ := start
    have init : Reachable (Session.machine p.cfg) (Session.initial p.cfg) := .start ⟨rfl,p.admissible⟩
    have sent : Session.step p.cfg (Session.initial p.cfg) (.send (one p)) = some (waiting p q) := by
      simp [Session.step,one,waiting,hw.2.1.1.2.2]
    refine ⟨.start hw,by rw [live]; exact Reachable.next (e := Session.Event.send (one p)) init sent,?_⟩
    simp [Link,ed,live,hw.2.1.2,inputs,InputSource.start,PendingInputs.latched]
  · intro s e t v hit
    obtain ⟨frontHit,writerHit,gate,link⟩ := simulate p q a screen v hit
    exact ⟨⟨Coupled.granted (Session.safe p.cfg) ((Session.safe p.cfg).reachable v.2.1) frontHit,
      Coupled.granted (PairAuthority.safe p q a) ((PairAuthority.safe p q a).reachable v.1) writerHit,stage p q a screen hit,gate⟩,
      after v.1 writerHit,after v.2.1 frontHit,link⟩

-- One actual synchronized edge at the paid boundary. The new channel
-- starts empty here, not at each later event of a publication trace.
@[coder_level 1] def cut (w : PairAuthority.State) : PairJoin.State :=
  ⟨w,⟨.idle w.writer 0,{}⟩⟩

@[coder_level 3] theorem splice (dst : Fence.Address) (v : Valid p q a screen s)
    (hit : next p q a screen s .send = some t) :
    PairJoin.Init p q a (cut s.auth) ∧ t.edits = s.edits ∧
    PairJoin.Step p q a dst (inputs screen s.edits) (cut s.auth)
      (.writer (.localStep (.advance (SecondWriter.deliver p q)))) (cut t.auth) ∧
    ∃ l, t.auth.writer.2 = .sent l ∧ t.live.tickets = l ∧
      WriterGate.Send p q a s.auth.writer.1 s.auth.observed s.auth.sampled (inputs screen s.edits) l := by
  obtain ⟨⟨⟨d,point⟩,obs,b⟩,live,xs⟩ := s
  obtain ⟨pre,_,link⟩ := v
  cases point <;> try contradiction
  change live = InputSource.posted p q (inputs screen xs) at link
  have ok : ready p q a screen ⟨⟨(d,.paid),obs,b⟩,live,xs⟩ = true := by
    simp only [next] at hit; split at hit <;> first | assumption | contradiction
  obtain ⟨l,go⟩ := (send_iff p q a screen pre link).mp ok
  have eq := Option.some.inj (hit.symm.trans (fire p q a screen pre link go).1)
  subst t
  have edge : SecondWriter.Step p q (d,.paid) (SecondWriter.deliver p q) (d,.sent l) :=
    (PairAuthority.project p q a).simulate _ _ _ go.2
  exact ⟨⟨pre,rfl,rfl⟩,rfl,⟨fun _ _ => go.1,go.2,trivial,PairPort.Move.advance edge,rfl⟩,l,rfl,rfl,go⟩

@[coder_level 0] inductive Field where
  | desk | point | observed | sampled | live | edits
  deriving DecidableEq

@[coder_level 1] def Same (s t : State) : Field → Prop
  | .desk => s.auth.writer.1 = t.auth.writer.1
  | .point => s.auth.writer.2 = t.auth.writer.2
  | .observed => s.auth.observed = t.auth.observed
  | .sampled => s.auth.sampled = t.auth.sampled
  | .live => s.live = t.live
  | .edits => s.edits = t.edits

@[coder_level 1] def Agree (s t : State) (fields : List Field) := ∀ f ∈ fields, Same s t f

@[coder_level 1] def reads : Event → List Field
  | .sample _ => [.observed]
  | .input _ => [.point,.live,.edits]
  | .answer => [.point,.desk,.live]
  | .send => [.point,.live,.edits,.observed,.sampled]

@[coder_level 1] def writes : Event → List Field
  | .sample _ => [.observed,.sampled]
  | .input _ => [.edits,.live]
  | .answer | .send => [.point,.live,.sampled]

@[coder_level 1] def permissionReads : Event → List Field
  | .sample _ => []
  | .input _ => [.point]
  | .answer => [.desk,.point,.observed,.sampled,.live]
  | .send => [.desk,.point,.observed,.sampled,.live,.edits]

@[coder_level 3] theorem frame (hit : next p q a screen s e = some t) (f : Field) (out : f ∉ writes e) :
    Same s t f := by
  cases e with
  | sample => cases hit; cases f <;> first | rfl | exact False.elim (out (by simp [writes]))
  | input =>
    simp only [next] at hit
    split at hit <;> try contradiction
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hit
    cases f <;> first | rfl | exact False.elim (out (by simp [writes]))
  | answer | send =>
    simp only [next] at hit
    split at hit <;> try contradiction
    split at hit <;> try contradiction
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hit
    cases f <;> first | rfl | exact False.elim (out (by simp [writes]))

@[coder_level 1] def Matches (fs : List Field) : Option State → Option State → Prop
  | none,none => True
  | some u,some v => Agree u v fs
  | _,_ => False

-- Full-label replay checks the disabled branch too. No reachability or
-- global equality premise, even when the writer's desk differs on send.
@[coder_level 3] theorem replay (h : Agree s t (reads e)) :
    Matches (writes e) (next p q a screen s e) (next p q a screen t e) := by
  obtain ⟨⟨⟨d,k⟩,obs,b⟩,v,xs⟩ := s
  obtain ⟨⟨⟨f,j⟩,seen,c⟩,w,ys⟩ := t
  cases e <;> simp [Agree,reads,Same] at h
  case sample =>
    subst seen; simp [next,Matches,writes,Agree,Same]
  case input x =>
    obtain ⟨rfl,rfl,rfl⟩ := h
    cases k <;> cases g : advance p v (signal screen x) <;> simp [next,g,Matches,writes,Agree,Same]
  case answer =>
    obtain ⟨rfl,rfl,rfl⟩ := h
    cases k <;> simp only [next] <;> try trivial
    split <;> cases g : Session.step p.cfg v (.post (one p) q.text) <;> simp [Matches,writes,Agree,Same]
  case send =>
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    cases k <;> simp only [next] <;> try trivial
    have fixed : ready p q a screen ⟨⟨(f,.paid),obs,b⟩,v,xs⟩ =
        ready p q a screen ⟨⟨(d,.paid),obs,b⟩,v,xs⟩ := rfl
    rw [fixed]; split <;> cases g : Session.step p.cfg v (.send (two p q)) <;>
      simp [Matches,writes,Agree,Same]

@[coder_level 3] theorem permission (h : Agree s t (permissionReads e)) :
    Allowed p q a screen s e ↔ Allowed p q a screen t e := by
  obtain ⟨⟨⟨d,k⟩,obs,b⟩,v,xs⟩ := s
  obtain ⟨⟨⟨f,j⟩,seen,c⟩,w,ys⟩ := t
  cases e with
  | input x =>
    simp [Agree,permissionReads,Same] at h
    subst j
    cases x <;> cases screen <;>
      simp [Allowed,Stage,writer,front,signal,Coupled.Granted,Session.machine,Session.Permit]
  | sample => simp [Allowed,Stage,writer,front,Coupled.Granted,PairAuthority.system,PairAuthority.EffectAllowed]
  | answer =>
    simp [Agree,permissionReads,Same] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    simp [Allowed,Stage]
  | send =>
    simp [Agree,permissionReads,Same] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
    rfl

-- A visible edit is not a permanent enqueue. It can nevertheless veto
-- the next send even when BOTH child states are identical, with the
-- same fresh authority sample and successful local ticket check.
@[coder_level 3] theorem competing {d : Refresh.State} (enrol : PairAuthority.Enrolled p q a)
    (launch : SecondWriter.Launch p q d) (progress : q.text.update = .progress)
    (active : (middle p q).goal.status = .active) (room : 0 < q.first.left)
    (allow : Spending.policy p.cfg.cap (Session.spent (middle p q)) = .allow)
    (order : q.turn.events = Delivery.success p.cfg ⟨middle p q,a.view⟩) (id : Nat) :
    ∃ s t u, Reachable (system p q a true) s ∧ Reachable (system p q a true) t ∧
      s.edits = [] ∧ t.edits = [.line id] ∧ s.auth = t.auth ∧ s.live = t.live ∧
      next p q a true s .send = some u ∧
      PairAuthority.Step p q a t.auth (.act (SecondWriter.deliver p q)) u.auth ∧
      Session.step p.cfg t.live (.send (two p q)) = some u.live ∧
      next p q a true t .send = none ∧ ¬ Allowed p q a true t .send := by
  let start : State := ⟨⟨(d,.first),[some a],false⟩,waiting p q,[]⟩
  let paid : State := ⟨⟨(d,.paid),[some a],false⟩,middle p q,[]⟩
  let s : State := {paid with auth := {paid.auth with observed := [some a,some a],sampled := true}}
  let t : State := {s with edits := [.line id]}
  let m := system p q a true
  have initial : Reachable m start := .start ⟨⟨enrol,⟨launch,rfl⟩,rfl,rfl⟩,rfl,rfl⟩
  have first (xs : List InputSource.Event) : m.step {start with edits := xs} .answer {paid with edits := xs} := by
    change next p q a true _ _ = _
    simp [next,start,paid,progress,launch.2.1,Session.step,waiting,Session.dispatched,one,Session.fresh,middle]
  have sample (xs : List InputSource.Event) : m.step {paid with edits := xs} (.sample (some a))
      {s with edits := xs} := rfl
  have reach : Reachable m s := .next (.next initial (first [])) (sample [])
  have line : Reachable m {start with edits := [.line id]} :=
    .next initial (show m.step start (.input (.line id)) _ from rfl)
  have other : Reachable m t := .next (.next line (first [.line id])) (sample [.line id])
  have pre : Reachable (PairAuthority.system p q a) ⟨(d,.paid),[some a,some a],true⟩ :=
    ((safe p q a true).reachable reach).1
  have can := (WriterGate.criterion p q a pre (inputs true [])).mpr
    ⟨rfl,by simp,order,active,room,rfl,rfl,allow⟩
  obtain ⟨l,go⟩ := can
  have atPaid : middle p q = InputSource.posted p q (inputs true []) := by
    simp [InputSource.posted,inputs,InputSource.start,PendingInputs.latched,middle]
  obtain ⟨hit,live,_⟩ := fire p q a true pre atPaid go
  have notClean : (WriterGate.result p q (inputs true [.line id])).2 ≠ .delivered := by
    intro yes
    have clean := ((WriterGate.test p q launch _).2.2.1.mp yes).2.2.2.1
    change [id] = [] at clean
    contradiction
  have no : ¬ Allowed p q a true t .send := fun h => notClean (h.2.2.2 rfl)
  refine ⟨s,t,_,reach,other,rfl,rfl,rfl,rfl,hit,go.2,live,?_,no⟩
  cases h : next p q a true t .send with
  | none => rfl
  | some u => exact (no ((safe p q a true).dispatch other (e := .send) (t := u) h)).elim

@[coder_level 1] theorem separates (h : ∀ f, Same s t f) : s = t := by
  obtain ⟨⟨⟨d,k⟩,obs,b⟩,v,xs⟩ := s
  obtain ⟨⟨⟨f,j⟩,seen,c⟩,w,ys⟩ := t
  have vals := And.intro (h .desk) (And.intro (h .point) (And.intro (h .observed)
    (And.intro (h .sampled) (And.intro (h .live) (h .edits)))))
  simp [Same] at vals
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := vals
  rfl

@[coder_level 2] theorem projectCons {S E : Type} {m : Machine S E} {x y z : S}
    {label : Option E} {es : List E} (h : Coupled.Move m x label y)
    (rest : Execution m (fun e => [e]) y es z) :
    Execution m (fun e => [e]) x (label.toList ++ es) z := by
  cases label with
  | none => change y = x at h; subst y; exact rest
  | some e => exact .cons (e := e) h rest

-- Do not replace the full word by its two projections: screen edits
-- are intentional stutters in both, but visible to the joined gate.
@[coder_level 3] theorem traces {es} (v : Valid p q a screen s)
    (run : Execution (system p q a screen) (fun e => [e]) s es t) :
    Execution (Session.machine p.cfg) (fun e => [e]) s.live (es.filterMap (front p q screen)) t.live ∧
    PairAuthority.Trace p q a s.auth (es.filterMap (writer p q)) t.auth := by
  induction run with
  | nil => exact ⟨.nil,.nil⟩
  | @cons x e y es z hit _ ih =>
    obtain ⟨left,right,_⟩ := simulate p q a screen v (e := e) hit
    obtain ⟨live,auth⟩ := ih ((safe p q a screen).transition x e y v hit).2
    constructor
    · cases h : front p q screen e <;> simpa [h] using projectCons left live
    · cases h : writer p q e <;> simpa [h] using projectCons right auth

end Coder.System.ForegroundSpine
