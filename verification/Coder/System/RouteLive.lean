import Coder.System.RouteCursor
import Coder.System.RouteExample

/-! Reachable paths of the joined paid cursor. Retain each host action,
including a denial or abandonment with no additional successful mark. -/
namespace Coder.System.RouteLive
open Handles HandlePath ForegroundSpine RouteWriter RouteCursor

variable (p : Bridge.Profile) (q : SecondWriter.Plan) (a : PairAuthority.Scope) (screen : Bool)

@[coder_level 3] def Trace := Execution (machine p q a screen) (fun e => [e])

@[coder_level 2] theorem prepend {c d u : Cursor} {e : Action} {es : List Action}
    (go : Move p q a screen c e d) (run : Trace p q a screen d es u) :
    Trace p q a screen c (e :: es) u :=
  Execution.cons (m := machine p q a screen) (observe := fun e => [e]) (e := e) go run

variable {s : State} {ms fs : List Mark} {x y : Node}

@[coder_level 3] theorem startPaid (reach : Reachable (system p q a screen) s)
    (paid : s.auth.writer.2 = .paid) : Reachable (machine p q a screen) (begin p s) :=
  .start ⟨reach,paid,rfl⟩

@[coder_level 2] theorem classify (go : Step p.cfg (session p q screen s.edits) x fs y) :
    (.ask,.sent) ∉ fs.filterMap (emit p.cfg 0) ∨
      ∃ v k, fs = [.ask v k] ∧ liveHost y = none := by
  cases go <;> first | exact .inr ⟨_,_,rfl,rfl⟩ | exact .inl (by simp [emit])

-- The suffix may start partway through a private run. Only its ask needs
-- writer evidence, but the report covers the entire accumulated word.
@[coder_level 3] theorem lift (here : Reachable (machine p q a screen) ⟨s,x,ms⟩)
    (run : Run p.cfg (session p q screen s.edits) x fs y)
    (check : (.ask,.sent) ∈ fs.filterMap (emit p.cfg 0) →
      s.auth.sampled = true ∧ (∀ u ∈ s.auth.observed, u = some a) ∧
      q.turn.events = report p a (ms ++ fs)) :
    let hit := (.ask,.sent) ∈ fs.filterMap (emit p.cfg 0)
    let dest := Cursor.mk (if hit then advanceWriter p q a screen s else s) y (ms ++ fs)
    ∃ es, Trace p q a screen ⟨s,x,ms⟩ es dest ∧
      es.filterMap RouteCursor.project = (if hit then [.send] else []) ∧
      Reachable (machine p q a screen) dest := by
  induction run generalizing ms with
  | nil =>
    simp only [List.filterMap_nil,List.not_mem_nil,ite_false,List.append_nil]
    exact ⟨[],.nil,rfl,here⟩
  | @cons x hs z ts y go tail ih =>
    rcases classify p q screen (s := s) go with quiet | ⟨v,k,rfl,closed⟩
    · have step : Move p q a screen ⟨s,x,ms⟩ (.host hs) ⟨s,z,ms ++ hs⟩ := .host go quiet
      have next : Reachable (machine p q a screen) ⟨s,z,ms ++ hs⟩ := .next here step
      simp only [List.filterMap_append,List.mem_append,quiet,false_or] at check ⊢
      obtain ⟨es,trace,eq,reach⟩ := ih next (by rw [List.append_assoc]; exact check)
      rw [← List.append_assoc]
      exact ⟨.host hs :: es,prepend p q a screen step trace,eq,reach⟩
    · obtain ⟨rfl,rfl⟩ := HandlePath.terminal closed tail
      obtain ⟨fresh,all,log⟩ := check (by simp [emit])
      have step : Move p q a screen ⟨s,x,ms⟩ (.send v k)
          ⟨advanceWriter p q a screen s,y,ms ++ [.ask v k]⟩ := .send go fresh all log
      simp only [List.append_nil,List.filterMap_cons,emit,List.filterMap_nil,List.mem_singleton,ite_true]
      exact ⟨[.send v k],prepend p q a screen step .nil,rfl,.next here step⟩

-- Post-stop activity is real, not a stuck-state assumption. Every finite
-- suffix is sample-only and retains both the exact PC and mark prefix.
@[coder_level 3] theorem frozen {c d : Cursor} {es : List Action}
    (stop : liveHost c.pc = none) (run : Trace p q a screen c es d) :
    d.pc = c.pc ∧ d.marks = c.marks ∧
    (∃ vs : List (Option PairAuthority.Scope), es = vs.map Action.sample) ∧
    ∀ v k u, ¬ Move p q a screen d (.send v k) u := by
  have off (z : Cursor) (h : liveHost z.pc = none) (v k u) : ¬ Move p q a screen z (.send v k) u := by
    intro go
    obtain ⟨_,_,_,eq,_⟩ := RouteCursor.terminal p q a screen h go
    contradiction
  unfold Trace at run
  induction run with
  | nil => exact ⟨rfl,rfl,⟨[],rfl⟩,off _ stop⟩
  | @cons c e t es d step _ ih =>
    obtain ⟨pc,marks,v,rfl,_⟩ := RouteCursor.terminal p q a screen stop step
    obtain ⟨same,word,⟨vs,rfl⟩,no⟩ := ih (pc ▸ stop)
    exact ⟨same.trans pc,word.trans marks,⟨v :: vs,rfl⟩,no⟩

-- A silent projection need not be a silent cursor execution.
@[coder_level 3] def Private (c d : Cursor) : Prop :=
  Reachable (machine p q a screen) c ∧ Reachable (machine p q a screen) d ∧
  ∃ es, Trace p q a screen c es d ∧ es.filterMap RouteCursor.project = []

@[coder_level 3] theorem prefixPath (here : Reachable (machine p q a screen) ⟨s,x,ms⟩)
    (run : Run p.cfg (session p q screen s.edits) x fs y)
    (quiet : (.ask,.sent) ∉ fs.filterMap (emit p.cfg 0)) :
    Private p q a screen ⟨s,x,ms⟩ ⟨s,y,ms ++ fs⟩ := by
  have path := lift p q a screen here run (fun bad => (quiet bad).elim)
  simp only [quiet,ite_false] at path
  obtain ⟨es,trace,eq,reach⟩ := path
  exact ⟨here,reach,es,trace,eq⟩

-- A singleton writer send locates the actual authorized edge. In
-- particular the permission reads the pre-ask marks, not the final word.
@[coder_level 3] theorem atSend {c d : Cursor} {es : List Action}
    (here : Reachable (machine p q a screen) c) (run : Trace p q a screen c es d)
    (one : es.filterMap RouteCursor.project = [.send]) :
    ∃ pre z v k, es = pre ++ [Action.send v k] ∧ Trace p q a screen c pre z ∧
      z.writer = c.writer ∧ Reachable (machine p q a screen) z ∧
      Permit p q a screen z (.send v k) ∧ Move p q a screen z (.send v k) d := by
  unfold Trace at run
  induction run with
  | nil => contradiction
  | @cons c e t es d step tail ih =>
    have grant : Permit p q a screen c e := (RouteCursor.safe p q a screen).dispatch here step
    have more := ih (.next here step)
    change Move p q a screen c e t at step
    cases step with
    | sample => simp [RouteCursor.project] at one
    | @host s x ms y fs go quiet =>
      obtain ⟨pre,z,v,k,rfl,path,eq,reach,auth,last⟩ := more one
      exact ⟨.host fs :: pre,z,v,k,rfl,prepend p q a screen (.host go quiet) path,eq,reach,auth,last⟩
    | @send s x ms y v k go fresh all log =>
      have dead : liveHost y = none := by cases go; rfl
      cases tail with
      | nil => exact ⟨[],_,v,k,rfl,.nil,rfl,here,grant,.send go fresh all log⟩
      | cons later _ =>
        obtain ⟨_,_,_,rfl,_⟩ := RouteCursor.terminal p q a screen (c := ⟨_,y,_⟩) dead later
        simp [RouteCursor.project] at one

-- One actual writer send, not just a successful handle mark. Its ledger
-- is shared by the foreground pending state and private sent endpoint.
@[coder_level 3] def Sent (c : Cursor) : Prop :=
  let t := session p q screen c.writer.edits
  Reachable (machine p q a screen) c ∧
  ∃ es d l, Trace p q a screen c es d ∧ es.filterMap RouteCursor.project = [.send] ∧
    Reachable (machine p q a screen) d ∧ next p q a screen c.writer .send = some d.writer ∧
    d.writer.auth.writer.2 = .sent l ∧ d.writer.live = SecondWriter.pending p q l ∧
    d.marks = script p.cfg t 0 ∧
    d.pc = .sent (pending p.cfg.limit 1) (expected p.cfg.limit 1).ask.value (some (Session.dispatched t l))

variable {desk : Refresh.State} {obs : PairAuthority.Samples} {b : Bool} {live : Session.State}
  {edits : List InputSource.Event}

@[coder_level 3] theorem fromCut
    (here : Reachable (machine p q a screen) ⟨⟨⟨(desk,.paid),obs,b⟩,live,edits⟩,x,ms⟩)
    (hit : Issue p q a screen ⟨⟨(desk,.paid),obs,b⟩,live,edits⟩ ms x fs y) :
    Sent p q a screen ⟨⟨⟨(desk,.paid),obs,b⟩,live,edits⟩,x,ms⟩ := by
  let s : State := ⟨⟨(desk,.paid),obs,b⟩,live,edits⟩
  have ok : Joined p q a screen ⟨s,x,ms⟩ := (RouteCursor.safe p q a screen).reachable here
  obtain ⟨word,_,l,_,last,fired,_⟩ := issued p q a screen ok.1 ok.2.1 hit
  have path := lift p q a screen here hit.1 (fun _ => hit.2.2)
  simp only [hit.2.1,ite_true] at path
  obtain ⟨es,trace,proj,_⟩ := path
  let dest : State := ⟨⟨(desk,.sent l),obs,false⟩,SecondWriter.pending p q l,edits⟩
  have eq : advanceWriter p q a screen s = dest := by unfold advanceWriter s; rw [fired]; rfl
  change Trace p q a screen _ _ ⟨advanceWriter p q a screen s,y,ms ++ fs⟩ at trace
  rw [eq] at trace
  exact ⟨here,es,_,l,trace,proj,trace.reachable here,fired,rfl,rfl,word,last⟩

@[coder_level 3] theorem fromEntry
    (reach : Reachable (system p q a screen) ⟨⟨(desk,.paid),obs,b⟩,live,edits⟩)
    (on : (next p q a screen ⟨⟨(desk,.paid),obs,b⟩,live,edits⟩ .send).isSome = true) :
    Sent p q a screen (begin p ⟨⟨(desk,.paid),obs,b⟩,live,edits⟩) := by
  obtain ⟨_,_,hit⟩ := (entry p q a screen reach).mp on
  exact fromCut p q a screen (startPaid p q a screen reach rfl) hit

-- The queued veto is stable even with arbitrarily interleaved scope
-- samples. A first send would require pre-state foreground permission.
@[coder_level 3] theorem veto {c d : Cursor} {es : List Action}
    (here : Reachable (machine p q a screen) c)
    (off : (WriterGate.result p q (inputs screen c.writer.edits)).2 ≠ .delivered)
    (run : Trace p q a screen c es d) :
    d.writer.edits = c.writer.edits ∧ ∀ v k, Action.send v k ∉ es := by
  unfold Trace at run
  induction run with
  | nil => exact ⟨rfl,by simp⟩
  | @cons c e u es d step _ ih =>
    have grant : Permit p q a screen c e := (RouteCursor.safe p q a screen).dispatch here step
    have more := ih (.next here step)
    change Move p q a screen c e u at step
    cases step with
    | sample | host =>
      obtain ⟨same,no⟩ := more off
      exact ⟨same,by simp [no]⟩
    | send =>
      have auth : Allowed p q a screen _ .send := grant.1
      exact (off (auth.2.2.2 rfl)).elim

@[coder_level 3] theorem afterTwo {cfg : Session.Config} {t : Session.State}
    (shape : Fits cfg t 0 x ((script cfg t 0).take 2)) (on : liveHost x ≠ none) :
    x = .delivered (idle 1 cfg.limit) (expected cfg.limit 0).obj.value := by
  cases x with
  | delivered => obtain ⟨_,rfl,rfl,_⟩ := shape; rfl
  | halt | sent => exact (on rfl).elim
  | _ => have bad := shape.1; simp [script] at bad

-- The two paths share the same writer and the same two successful marks.
-- The zero-mark abandonment can be taken at the very live cut that sends.
@[coder_level 3] theorem fork
    (reach : Reachable (system p q a screen) ⟨⟨(desk,.paid),obs,b⟩,live,edits⟩)
    (on : (next p q a screen ⟨⟨(desk,.paid),obs,b⟩,live,edits⟩ .send).isSome = true) :
    let s : State := ⟨⟨(desk,.paid),obs,b⟩,live,edits⟩
    let t := session p q screen edits
    let ms := (script p.cfg t 0).take 2
    let h := idle 1 p.cfg.limit
    let mid := Cursor.mk s (.delivered h (RouteWriter.frame p).obj.value) ms
    let halt := Cursor.mk s (.halt h .abandon) ms
    Private p q a screen (begin p s) mid ∧ Sent p q a screen mid ∧
    Move p q a screen mid (.host []) halt ∧ Private p q a screen (begin p s) halt := by
  intro s t ms h mid halt
  have root : Reachable (machine p q a screen) (begin p s) := startPaid p q a screen reach rfl
  obtain ⟨⟨fs,y,hit⟩,lost,_⟩ := abandoned p q a screen reach on
  have quiet : (.ask,.sent) ∉ ms.filterMap (emit p.cfg 0) := by simp [ms,script,emit]
  have abandonPath : Private p q a screen (begin p s) halt := prefixPath p q a screen root lost quiet
  have init : Run p.cfg t (.final (RouteWriter.frame p).host) [] (.final (RouteWriter.frame p).host) := .nil
  have full : fs = script p.cfg t 0 := (issued p q a screen reach init hit).1
  subst fs
  let tail := (script p.cfg t 0).drop 2
  have path : Run p.cfg t (.final (RouteWriter.frame p).host) (ms ++ tail) y := hit.1
  obtain ⟨z,left,right⟩ := HandlePath.cut path
  have ask : (.ask,.sent) ∈ tail.filterMap (emit p.cfg 0) := by simp [tail,script,emit]
  have active : liveHost z ≠ none := by
    intro closed
    have none := (HandlePath.terminal closed right).1
    rw [none] at ask; contradiction
  have valid : Fits p.cfg t 0 (.final (RouteWriter.frame p).host) [] := ⟨rfl,rfl⟩
  have shape : Fits p.cfg t 0 z ms := history (RouteChecks.paid_cut p q a screen reach).2.1 valid left
  have eq : z = .delivered h (RouteWriter.frame p).obj.value := afterTwo shape active
  subst z
  have pre : Private p q a screen (begin p s) mid := prefixPath p q a screen root left quiet
  have suffix : Issue p q a screen s ms mid.pc tail y := ⟨right,ask,hit.2.2⟩
  have abandonStep : Step p.cfg t mid.pc [] halt.pc := .abandon rfl
  exact ⟨pre,fromCut p q a screen pre.2.1 suffix,.host abandonStep (by simp),abandonPath⟩

-- A post-halt sample is accepted even when the preceding prefix is
-- already dead. It changes the observation history, not the control path.
@[coder_level 3] theorem sampleAfter {c : Cursor} (here : Reachable (machine p q a screen) c)
    (stop : liveHost c.pc = none) (v : Option PairAuthority.Scope) :
    let d := {c with writer := refresh c.writer v}
    Move p q a screen c (.sample v) d ∧ Reachable (machine p q a screen) d ∧
    d.writer.auth.observed = v :: c.writer.auth.observed ∧
    (∀ val k u, ¬ Move p q a screen d (.send val k) u) ∧
    ∀ es u, Trace p q a screen d es u → u.pc = c.pc ∧ u.marks = c.marks ∧
      ∀ val k, Action.send val k ∉ es := by
  intro d
  have sample : Move p q a screen c (.sample v) d := .sample v
  refine ⟨sample,.next here sample,rfl,(frozen p q a screen (c := d) stop .nil).2.2.2,?_⟩
  intro es u path
  obtain ⟨pc,marks,⟨vs,rfl⟩,_⟩ := frozen p q a screen (c := d) stop path
  exact ⟨pc,marks,by simp⟩

namespace Controls
open ScreenReplay

-- An enrolled, paid screen history with the line withdrawn. The private
-- sent node and real foreground successor share a single ticket.
@[coder_level 4] theorem positive :
    let p := profile true
    let a := PairAuthority.Controls.registered
    Sent p plan a true (begin p (paid true true)) := by
  intro p a
  obtain ⟨reach,on,_⟩ := witness true
  exact fromEntry p plan a true reach on

-- In the matched queued history there is an actual queue.skip path,
-- not just an absent send. The veto even excludes other interleavings.
@[coder_level 4] theorem queued :
    let p := profile true
    let a := PairAuthority.Controls.registered
    let s := paid true false
    let f := RouteWriter.frame p
    let result := WriterGate.result p plan (inputs true s.edits)
    let c := begin p s
    let d := Cursor.mk s (.halt result.1 (.queue .skip)) [.finish f.turn.value f.context.value]
    result.2 = .skip ∧ ¬ Allowed p plan a true s .send ∧
    Private p plan a true c d ∧
    (∀ v k, ¬ Permit p plan a true c (.send v k)) ∧
    ∀ es u, Trace p plan a true c es u → ∀ v k, Action.send v k ∉ es := by
  intro p a s f result c d
  obtain ⟨reach,_,off,_⟩ := witness false
  have here : Reachable (machine p plan a true) c := startPaid p plan a true reach rfl
  have skip : result.2 = .skip := rfl
  have eq : queue p.cfg (session p plan true s.edits) (Route.sealed f) f.obj.value =
      (result.1,.skip) := by rw [← skip]; rfl
  have done := (Handles.decision (RouteChecks.paid_cut p plan a true reach).2.1).1
  have path : Run p.cfg (session p plan true s.edits) c.pc d.marks d.pc :=
    .cons (.finish done) (.cons (.deny eq (by decide)) .nil)
  refine ⟨skip,off rfl,prefixPath p plan a true here path (by simp [emit]),?_,?_⟩
  · exact fun _ _ grant => off rfl grant.1
  · intro es u run
    have blocked : result.2 ≠ .delivered := by rw [skip]; decide
    exact (veto p plan a true here blocked run).2

-- Even a matching sample can leave the *writer alone* send-enabled.
-- Unlike a copied opening, the reachable halted cursor has no such move.
@[coder_level 4] theorem abandonedSample :
    let p := profile true
    let a := PairAuthority.Controls.registered
    let s := paid true true
    let t := session p plan true s.edits
    let ms := (script p.cfg t 0).take 2
    let h := idle 1 p.cfg.limit
    let mid := Cursor.mk s (.delivered h (RouteWriter.frame p).obj.value) ms
    let halt := Cursor.mk s (.halt h .abandon) ms
    let after := {halt with writer := refresh s (some a)}
    Private p plan a true (begin p s) mid ∧ Sent p plan a true mid ∧
    Move p plan a true mid (.host []) halt ∧ Private p plan a true (begin p s) halt ∧
    Move p plan a true halt (.sample (some a)) after ∧ Reachable (machine p plan a true) after ∧
    after.writer.auth.observed = some a :: s.auth.observed ∧
    (next p plan a true after.writer .send).isSome = true ∧
    (∀ v k u, ¬ Move p plan a true after (.send v k) u) ∧
    ∀ es d, Trace p plan a true after es d → d.pc = halt.pc ∧ d.marks = ms ∧
      ∀ v k, Action.send v k ∉ es := by
  intro p a s t ms h mid halt after
  obtain ⟨reach,on,_⟩ := witness true
  obtain ⟨front,go,drop,lost⟩ := fork p plan a true reach on
  obtain ⟨sample,here,log,no,stop⟩ := sampleAfter p plan a true lost.2.1 rfl (some a)
  exact ⟨front,go,drop,lost,sample,here,log,rfl,no,stop⟩

end Controls
end Coder.System.RouteLive
