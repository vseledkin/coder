import Coder.System.RouteWriter

/-! A live join at a paid cut. Authority samples can change between private
steps (even after a halt); the posted session and its input source cannot.
No restart or second invocation. A sample never resets the graph. -/
namespace Coder.System.RouteCursor
open Handles HandlePath ForegroundSpine RouteWriter

@[coder_level 1] structure Cursor where
  writer : State
  pc : Node
  marks : List Mark

@[coder_level 1] inductive Action where
  | sample (v : Option PairAuthority.Scope)
  | host (ms : List Mark)
  | send (v : Value) (id : Sigil.Visit)

variable (p : Bridge.Profile) (q : SecondWriter.Plan) (a : PairAuthority.Scope) (screen : Bool)

@[coder_level 2] def begin (s : State) : Cursor := ⟨s,.final (RouteWriter.frame p).host,[]⟩

@[coder_level 2] def refresh (s : State) (v : Option PairAuthority.Scope) : State :=
  {s with auth := {s.auth with observed := v :: s.auth.observed,sampled := true}}

-- Do not assume writer dispatch. A failed join would stutter the writer
-- on an actual private send. The preservation proof rules this out.
@[coder_level 3] def advanceWriter (s : State) := (next p q a screen s .send).getD s

@[coder_level 3] inductive Move : Cursor → Action → Cursor → Prop where
  | sample {s x ms} (v) : Move ⟨s,x,ms⟩ (.sample v) ⟨refresh s v,x,ms⟩
  | host {s x ms y fs} : Step p.cfg (session p q screen s.edits) x fs y →
      (.ask,.sent) ∉ fs.filterMap (emit p.cfg 0) → Move ⟨s,x,ms⟩ (.host fs) ⟨s,y,ms ++ fs⟩
  | send {s x ms y v k} : Step p.cfg (session p q screen s.edits) x [.ask v k] y →
      s.auth.sampled = true → (∀ u ∈ s.auth.observed, u = some a) →
      q.turn.events = report p a (ms ++ [Mark.ask v k]) →
      Move ⟨s,x,ms⟩ (.send v k) ⟨advanceWriter p q a screen s,y,ms ++ [Mark.ask v k]⟩

@[coder_level 1] def project : Action → Option Event
  | .sample v => some (.sample v)
  | .host _ => none
  | .send .. => some .send

@[coder_level 2] def Init (c : Cursor) := Reachable (system p q a screen) c.writer ∧
  c.writer.auth.writer.2 = .paid ∧ c = begin p c.writer

@[coder_invariant, coder_level 3] def Joined (c : Cursor) :=
  Reachable (system p q a screen) c.writer ∧
  Run p.cfg (session p q screen c.writer.edits) (.final (RouteWriter.frame p).host) c.marks c.pc ∧
  (if (.ask,.sent) ∈ c.marks.filterMap (emit p.cfg 0) then
    ∃ l, c.writer.auth.writer.2 = .sent l ∧ c.writer.live = SecondWriter.pending p q l ∧
      c.pc = .sent (pending p.cfg.limit 1) (expected p.cfg.limit 1).ask.value
        (some (Session.dispatched (session p q screen c.writer.edits) l))
   else c.writer.auth.writer.2 = .paid)

@[coder_level 3] def Permit (c : Cursor) (e : Action) :=
  Coupled.Granted (system p q a screen) c.writer (project e) ∧
  ∀ v id, e = .send v id →
    let t := session p q screen c.writer.edits
    let k := Route.readGate p.cfg (Session.initial p.cfg) (reply q screen c.writer.edits) (Route.sealed (RouteWriter.frame p))
    id = Session.fresh p.cfg t ∧ id ∉ t.tickets.used ∧
    ∃ l, SigilGoal.ask t.goal k t.tickets (RouteClaim.store p.cfg c.marks) (RouteClaim.request p.cfg 2) = some l

@[coder_level 3] def machine : Machine Cursor Action :=
  ⟨Init p q a screen,Move p q a screen,Joined p q a screen,Permit p q a screen⟩

variable {s : State} {x y : Node} {ms fs : List Mark}

@[coder_level 3] theorem before (h : Joined p q a screen ⟨s,x,ms⟩)
    (go : Step p.cfg (session p q screen s.edits) x fs y) :
    (.ask,.sent) ∉ ms.filterMap (emit p.cfg 0) ∧ s.auth.writer.2 = .paid := by
  have j := h.2.2
  split at j
  · obtain ⟨_,_,_,eq⟩ := j; dsimp only at eq; rw [eq] at go; cases go; rename_i off; cases off
  · exact ⟨by assumption,j⟩

@[coder_level 3] theorem preserve {c e u} (ok : Joined p q a screen c) (step : Move p q a screen c e u) :
    Permit p q a screen c e ∧ Joined p q a screen u ∧
    Coupled.Move (system p q a screen) c.writer (project e) u.writer := by
  have good := ForegroundSpine.safe p q a screen
  cases step with
  | @sample s x ms v =>
    have change : (system p q a screen).step s (.sample v) (refresh s v) := rfl
    exact ⟨⟨good.dispatch ok.1 change,by intros; contradiction⟩,
      ⟨.next ok.1 change,ok.2⟩,change⟩
  | @host s x ms y fs go silent =>
    obtain ⟨clean,atPaid⟩ := before p q a screen ok go
    have path : Run p.cfg (session p q screen s.edits) x fs y := by
      simpa using Run.cons go Run.nil
    refine ⟨⟨trivial,by intros; contradiction⟩,⟨ok.1,splice ok.2.1 path,?_⟩,rfl⟩
    simp [List.filterMap_append,clean,silent,atPaid]
  | @send s x ms y v k go fresh all log =>
    have atPaid := (before p q a screen ok go).2
    rcases s with ⟨⟨⟨d,point⟩,obs,b⟩,live,edits⟩
    change point = .paid at atPaid; subst point
    let s : State := ⟨⟨(d,.paid),obs,b⟩,live,edits⟩
    let t := session p q screen edits
    have path : Run p.cfg t x [.ask v k] y := Run.cons go Run.nil
    have hit : Issue p q a screen s ms x [.ask v k] y := ⟨path,by simp [emit],fresh,all,log⟩
    obtain ⟨_,_,l,claim,last,fired,_⟩ := issued p q a screen ok.1 ok.2.1 hit
    let dest : State := ⟨⟨(d,.sent l),obs,false⟩,SecondWriter.pending p q l,edits⟩
    have link : (system p q a screen).step s .send dest := fired
    have eq : advanceWriter p q a screen s = dest := by unfold advanceWriter s; rw [fired]; rfl
    have full := splice ok.2.1 path
    have ask : (Delivery.Action.ask,Delivery.Result.sent) ∈ (ms ++ [Mark.ask v k]).filterMap (emit p.cfg 0) := by simp [emit]
    have unused := ((single (RouteChecks.paid_cut p q a screen ok.1).2.1 full).2.2.2 ask).2.2.2.1
    have id : k = Session.fresh p.cfg t := by cases go; rfl
    have same : RouteClaim.store p.cfg (ms ++ [Mark.ask v k]) = RouteClaim.store p.cfg ms := by
      funext j; simp [RouteClaim.store,List.filterMap_cons,RouteClaim.binding]
    rw [same] at claim
    change Permit p q a screen ⟨s,x,ms⟩ (.send v k) ∧ Joined p q a screen ⟨advanceWriter p q a screen s,y,ms ++ [Mark.ask v k]⟩ ∧
      Coupled.Move (system p q a screen) s (some .send) (advanceWriter p q a screen s)
    rw [eq]
    refine ⟨⟨good.dispatch ok.1 link,?_⟩,⟨.next ok.1 link,full,?_⟩,link⟩
    · intro _ _ e; cases e; exact ⟨id,by rw [id]; exact unused,l,claim⟩
    · rw [ite_eq_left ask]; exact ⟨l,rfl,rfl,last⟩

@[coder_level 3] theorem safe : Safe (machine p q a screen) := by
  constructor
  · rintro ⟨s,x,ms⟩ ⟨reach,atPaid,eq⟩
    change Cursor.mk s x ms = ⟨s,.final (RouteWriter.frame p).host,[]⟩ at eq
    cases eq
    exact ⟨reach,Run.nil,atPaid⟩
  · intro c e u ok step
    have h := preserve p q a screen ok step
    exact ⟨h.1,h.2.1⟩

-- Post-halt samples are observable, but do not advance or revive a PC.
@[coder_level 3] theorem terminal {c : Cursor} {e u} (stop : liveHost c.pc = none)
    (step : Move p q a screen c e u) :
    u.pc = c.pc ∧ u.marks = c.marks ∧ ∃ v, e = .sample v ∧ u.writer = refresh c.writer v := by
  cases step with
  | sample v => exact ⟨rfl,rfl,v,rfl,rfl⟩
  | host go _ | send go _ _ _ =>
    cases go <;> simp_all [liveHost]

end Coder.System.RouteCursor
