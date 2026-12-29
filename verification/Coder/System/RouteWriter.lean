import Coder.System.RouteClaim
import Coder.System.RouteChecks

/-! One paid cut of the enrolled foreground writer. A successful logical
send is refined by a path from the *current* PC. No authority changes
inside the path. Absence of such a path is not a proof of a Rust error. -/
namespace Coder.System.RouteWriter
open Handles HandlePath ForegroundSpine

variable (p : Bridge.Profile) (q : SecondWriter.Plan) (a : PairAuthority.Scope) (screen : Bool)

@[coder_level 2] def reply (edits : List InputSource.Event) : Route.Reply :=
  let i := inputs screen edits
  ⟨i.latched,q.text,i.inbox,i.changes⟩

@[coder_level 1] def frame := expected p.cfg.limit 0

@[coder_level 3] def session (edits : List InputSource.Event) := WriterGate.observed p q (inputs screen edits)

-- Use the writer's assigned view identity, not the internal zero-based
-- prefix length. Keep the actual owner, call and other projected marks.
@[coder_level 1] def report (ms : List Mark) := (ms.filterMap (emit p.cfg 0)).map fun
  | (.finish n _,z) => (Delivery.Action.finish n a.view,z)
  | e => e

variable {d : Refresh.State} {obs : PairAuthority.Samples} {b : Bool} {live : Session.State}
  {edits : List InputSource.Event} {ms fs : List Mark} {x y : Node}

@[coder_level 3] theorem window
    (paid : Reachable (system p q a screen) ⟨⟨(d,.paid),obs,b⟩,live,edits⟩) :
    Route.Window p.cfg 0 (Session.initial p.cfg) (SecondWriter.waiting p q)
      (reply q screen edits) (frame p) := by
  have auth := ((safe p q a screen).reachable paid).1
  have launch : SecondWriter.Launch p q d := ((PairAuthority.safe p q a).reachable auth).2.1.1
  refine .first _ p.admissible ?_ (RouteChecks.paid_cut p q a screen paid).1
  simp [Session.step,launch.2.2,SecondWriter.waiting]

-- A prefix leaves the writer unchanged. A segment crossing the send
-- additionally needs a fresh, intact authority sample and the exact log.
@[coder_level 3] def Issue (s : State) (ms : List Mark) (x : Node) (fs : List Mark) (y : Node) :=
  Run p.cfg (session p q screen s.edits) x fs y ∧
  (.ask,.sent) ∈ fs.filterMap (emit p.cfg 0) ∧
  s.auth.sampled = true ∧ (∀ v ∈ s.auth.observed, v = some a) ∧
  q.turn.events = report p a (ms ++ fs)

@[coder_level 3] theorem issued
    (paid : Reachable (system p q a screen) ⟨⟨(d,.paid),obs,b⟩,live,edits⟩)
    (pre : Run p.cfg (session p q screen edits) (.final (frame p).host) ms x)
    (go : Issue p q a screen ⟨⟨(d,.paid),obs,b⟩,live,edits⟩ ms x fs y) :
    let s : State := ⟨⟨(d,.paid),obs,b⟩,live,edits⟩
    let t := session p q screen edits
    let k := Route.readGate p.cfg (Session.initial p.cfg) (reply q screen edits) (Route.sealed (frame p))
    ms ++ fs = script p.cfg t 0 ∧ q.turn.events = Delivery.success p.cfg ⟨SecondWriter.middle p q,a.view⟩ ∧
    ∃ l, SigilGoal.ask t.goal k t.tickets (RouteClaim.store p.cfg (ms ++ fs))
      (RouteClaim.request p.cfg 2) = some l ∧
      y = .sent (pending p.cfg.limit 1) (expected p.cfg.limit 1).ask.value (some (Session.dispatched t l)) ∧
      next p q a screen s .send = some ⟨⟨(d,.sent l),obs,false⟩,SecondWriter.pending p q l,edits⟩ ∧
      (∀ extra z, ¬Issue p q a screen s (ms ++ fs) y extra z) := by
  intro s t k
  obtain ⟨path,ask,fresh,all,events⟩ := go
  have full := splice pre path
  have w := window p q a screen paid
  have hit : (.ask,.sent) ∈ (ms ++ fs).filterMap (emit p.cfg 0) := by
    rw [List.filterMap_append]; exact List.mem_append_right _ ask
  obtain ⟨exactLog,_,_,_,_,l,claim,_,_,_,last,stop,_⟩ :=
    (RouteClaim.authorized w full).2.2.2.2 hit
  have logged : q.turn.events = Delivery.success p.cfg ⟨SecondWriter.middle p q,a.view⟩ := by
    rw [events,exactLog]; rfl
  refine ⟨exactLog,logged,l,claim,last,?_,?_⟩
  · apply (RouteChecks.paid_cut p q a screen paid).2.2 l |>.mpr
    rw [exactLog,last] at full
    exact ⟨full,fresh,all,logged⟩
  · rintro extra z ⟨tail,another,_⟩
    rw [(stop extra z tail).1] at another; contradiction

-- Completeness is only from entry, never from a discarded intermediate PC.
@[coder_level 3] theorem entry
    (paid : Reachable (system p q a screen) ⟨⟨(d,.paid),obs,b⟩,live,edits⟩) :
    let s : State := ⟨⟨(d,.paid),obs,b⟩,live,edits⟩
    (next p q a screen s .send).isSome = true ↔
      ∃ fs y, Issue p q a screen s [] (.final (frame p).host) fs y := by
  intro s
  have init : Run p.cfg (session p q screen edits) (.final (frame p).host) [] (.final (frame p).host) := .nil
  constructor
  · intro yes
    have enabled : ready p q a screen s = true := by
      apply Classical.byContradiction; intro off
      simp [next,s,show ready p q a screen ⟨⟨(d,.paid),obs,b⟩,live,edits⟩ ≠ true from off] at yes
    obtain ⟨auth,_,link⟩ := (safe p q a screen).reachable paid
    have atPaid : live = InputSource.posted p q (inputs screen edits) := link
    obtain ⟨l,go⟩ := (send_iff p q a screen auth atPaid).mp enabled
    obtain ⟨run,fresh,all,log⟩ := (RouteChecks.paid_cut p q a screen paid).2.2 l |>.mp
      (fire p q a screen auth atPaid go).1
    refine ⟨_,_,run,by simp [script,emit],fresh,all,?_⟩
    rw [log]; rfl
  · rintro ⟨_,_,hit⟩
    obtain ⟨_,_,l,_,_,fired,_⟩ := issued p q a screen paid init hit
    exact Option.isSome_iff_exists.mpr ⟨_,fired⟩

@[coder_level 3] theorem stopped (s : State) (ms : List Mark) (h : Host) (reason : Stop) :
    ∀ fs y, ¬Issue p q a screen s ms (.halt h reason) fs y := by
  rintro fs y ⟨run,hit,_⟩
  rw [(terminal rfl run).1] at hit; contradiction

-- The same paid writer allows a fresh path; spending two marks and
-- abandoning cannot be forgotten by projecting back to the writer.
@[coder_level 3] theorem abandoned
    (paid : Reachable (system p q a screen) ⟨⟨(d,.paid),obs,b⟩,live,edits⟩)
    (enabled : (next p q a screen ⟨⟨(d,.paid),obs,b⟩,live,edits⟩ .send).isSome = true) :
    let s : State := ⟨⟨(d,.paid),obs,b⟩,live,edits⟩
    let t := session p q screen edits
    let ms := (script p.cfg t 0).take 2
    let halt := Node.halt (idle 1 p.cfg.limit) .abandon
    (∃ fs y, Issue p q a screen s [] (.final (frame p).host) fs y) ∧
      Run p.cfg t (.final (frame p).host) ms halt ∧ ∀ fs y, ¬Issue p q a screen s ms halt fs y := by
  intro s t ms halt
  have can := (entry p q a screen paid).mp enabled
  obtain ⟨fs,y,path,ask,_⟩ := can
  have w := window p q a screen paid
  have aligned := (Route.align w).2.2.2
  obtain ⟨_,_,_,_,l,grant,_⟩ := (single aligned path).2.2.2 ask
  obtain ⟨finishHit,closed,_,_,test,_⟩ := Handles.decision aligned
  have go := test.mpr (Option.isSome_iff_exists.mpr ⟨l,grant⟩)
  have delivered := Option.some.inj (closed.symm.trans go)
  have cut : Run p.cfg t (.final (frame p).host) ms (.delivered (idle 1 p.cfg.limit) (frame p).obj.value) :=
    .cons (.finish finishHit) (.cons (.deliver delivered) .nil)
  exact ⟨(entry p q a screen paid).mp enabled,
    (abandon (h := idle 1 p.cfg.limit) cut rfl).1,stopped p q a screen s ms _ _⟩

end Coder.System.RouteWriter
