import Coder.System.RouteLive
import Coder.System.RouteReady

/-! The writer and private controller share a single execution. Preserve the
pre-ask prefix, including samples that do not produce controller marks. -/
namespace Coder.System.CursorTrace
open ForegroundSpine Handles HandlePath RouteWriter RouteCursor RouteLive

@[coder_level 1] def marks : Action → List Mark
  | .sample _ => []
  | .host ms => ms
  | .send v k => [.ask v k]

@[coder_level 1] def sends : Action → Nat
  | .send .. => 1
  | _ => 0

variable (p : Bridge.Profile) (q : SecondWriter.Plan) (a : PairAuthority.Scope) (screen : Bool)
variable {c d : Cursor} {es : List Action}

@[coder_level 3] theorem project (here : Reachable (machine p q a screen) c)
    (run : Trace p q a screen c es d) :
    Reachable (machine p q a screen) d ∧ d.writer.edits = c.writer.edits ∧
    d.marks = c.marks ++ es.flatMap marks ∧
    (d.marks.filterMap (emit p.cfg 0)).count (.ask,.sent) =
      (c.marks.filterMap (emit p.cfg 0)).count (.ask,.sent) + (es.map sends).sum := by
  unfold Trace at run
  induction run with
  | nil => exact ⟨here,rfl,by simp,by simp⟩
  | @cons c e t es d go tail ih =>
    obtain ⟨reach,edits,word,count⟩ := ih (.next here go)
    change Move p q a screen c e t at go
    refine ⟨reach,edits.trans ?_,?_,?_⟩
    · cases go with
      | sample | host => rfl
      | @send s x ms y v k step fresh all log =>
        simp only [advanceWriter,next]
        split <;> try rfl
        split <;> try rfl
        cases Session.step p.cfg s.live (.send (SecondWriter.two p q)) <;> rfl
    · cases go <;> simp [word,marks]
    · cases go with
      | sample => simp [count,sends]
      | host _ quiet => simp [count,sends,List.count_eq_zero_of_not_mem quiet]
      | send => simp [count,sends,emit,Nat.add_assoc]

end Coder.System.CursorTrace

/- Every finite prefix, without an assumption of successful delivery, a
matching callback list, or even an ask. The pre-state is the writer at
its paid cut. A projection of this writer alone cannot restart the PC. -/
namespace Coder.System.CursorTrace
open ForegroundSpine Handles HandlePath RouteWriter RouteCursor RouteLive

variable (p : Bridge.Profile) (q : SecondWriter.Plan) (a : PairAuthority.Scope) (screen : Bool)
variable {s : State} {d : Cursor} {es : List Action}

@[coder_level 3] theorem one_answer (reach : Reachable (system p q a screen) s)
    (paid : s.auth.writer.2 = .paid) (run : Trace p q a screen (begin p s) es d) :
    let r := reply q screen s.edits
    let i := inputs screen s.edits
    let t := session p q screen s.edits
    let k := Route.readGate p.cfg (Session.initial p.cfg) r (Route.sealed (RouteWriter.frame p))
    let v := RouteClaim.request p.cfg 2
    let out := d.marks.filterMap (emit p.cfg 0)
    d.writer.edits = s.edits ∧ d.marks = es.flatMap marks ∧
    InputSource.Valid i ∧ Route.inboxLines r = WriterGate.lines i ∧
    t.goal = Goal.settle (SecondWriter.waiting p q).goal q.text.amount q.text.update ∧
    k = Session.gate p.cfg t ∧
    d.marks <+: script p.cfg t 0 ∧ (out.map Prod.snd).count .reminder ≤ 1 ∧
    (es.map sends).sum ≤ 1 ∧
    ((es.map sends).sum ≠ 0 → d.marks = script p.cfg t 0 ∧
      Sigil.route SigilGoal.edges (SigilGoal.signal t.goal k) = some .turn ∧
      v.visit ∉ t.tickets.used ∧ ∃ l,
        SigilGoal.ask t.goal k t.tickets (RouteClaim.store p.cfg d.marks) v = some l ∧
        l.left + 1 = t.tickets.left ∧ l.used = v.visit :: t.tickets.used ∧
        d.writer.auth.writer.2 = .sent l ∧ d.writer.live = SecondWriter.pending p q l ∧
        ∀ g k' data, SigilGoal.ask g k' l data v = none) := by
  intro r i t k v out
  obtain ⟨endReach,equal,record,count⟩ := project p q a screen (startPaid p q a screen reach paid) run
  change d.writer.edits = s.edits at equal
  have traced : d.marks = es.flatMap marks := by simpa [begin] using record
  have numbered : out.count (.ask,.sent) = (es.map sends).sum := by simpa [begin] using count
  have joined : Joined p q a screen d := (RouteCursor.safe p q a screen).reachable endReach
  have path := joined.2.1
  rw [equal] at path
  have w : Route.Window p.cfg 0 (Session.initial p.cfg) (SecondWriter.waiting p q) r (RouteWriter.frame p) := by
    unfold r
    rcases s with ⟨⟨⟨u,point⟩,obs,b⟩,live,edits⟩
    change point = .paid at paid
    subst point
    exact window p q a screen reach
  obtain ⟨coherent,_,lines,_⟩ := InputSource.history screen s.edits
  obtain ⟨_,_,gate,goal,_⟩ := Route.source w
  obtain ⟨pre,reminders,asks,_,hit⟩ := RouteClaim.authorized w path
  refine ⟨equal,traced,coherent,?_,goal,gate,pre,reminders,numbered ▸ asks,?_⟩
  · exact (Sample.history i.inbox i.changes).2.1.symm.trans lines
  intro nonempty
  have present : (.ask,.sent) ∈ out := List.count_pos_iff.mp (by omega)
  obtain ⟨word,_,_,route,fresh,l,claim,left,used,_,last,_,_,off⟩ := hit present
  have status := joined.2.2
  rw [ite_eq_left present] at status
  obtain ⟨m,mark,live,same⟩ := status
  rw [equal] at same
  have eq : m = l := by
    have h := same.symm.trans last
    simp [Session.dispatched] at h
    exact h.2.1
  subst m
  exact ⟨word,route,fresh,l,claim,left,used,mark,live,off⟩

end Coder.System.CursorTrace

/- Locate an actual send, even when the writer projection contains
arbitrarily many observations before and after it. -/
namespace Coder.System.CursorTrace
open ForegroundSpine Handles HandlePath RouteWriter RouteCursor RouteLive

variable (p : Bridge.Profile) (q : SecondWriter.Plan) (a : PairAuthority.Scope) (screen : Bool)
variable {c d : Cursor} {es : List Action}

@[coder_level 3] theorem locate (run : Trace p q a screen c es d)
    (hit : (es.map sends).sum ≠ 0) :
    ∃ pre z v k u, ∃ vs : List (Option PairAuthority.Scope), es = pre ++ Action.send v k :: vs.map Action.sample ∧
      Trace p q a screen c pre z ∧ Move p q a screen z (.send v k) u ∧
      Trace p q a screen u (vs.map Action.sample) d ∧
      d.pc = u.pc ∧ d.marks = u.marks ∧ liveHost d.pc = none := by
  unfold Trace at run
  induction run with
  | nil => exact (hit rfl).elim
  | @cons c e t es d step tail ih =>
    change Move p q a screen c e t at step
    cases e with
    | sample _ | host _ =>
      obtain ⟨pre,z,v,k,u,vs,rfl,path,go,more,pc,word,dead⟩ := ih (by simpa [sends] using hit)
      exact ⟨_ :: pre,z,v,k,u,vs,rfl,prepend p q a screen step path,go,more,pc,word,dead⟩
    | send v k =>
      have stop : liveHost t.pc = none := by cases step with | send go _ _ _ => cases go; rfl
      obtain ⟨pc,word,⟨vs,rfl⟩,_⟩ := frozen p q a screen stop tail
      exact ⟨[],c,v,k,t,vs,rfl,.nil,step,tail,pc,word,by rw [pc,stop]⟩

end Coder.System.CursorTrace
