import Coder.System.AnswerTrace

/-! Pre-state authorization for the one actual dispatch, not a hypothetical
completion from a fresh PC. Even at the same public callbacks, deleting
PrepareView would remove the second binding and invalidate this claim. -/
namespace Coder.System.CursorTrace
open ForegroundSpine Handles HandlePath RouteWriter RouteCursor RouteLive

variable (p : Bridge.Profile) (q : SecondWriter.Plan) (a : PairAuthority.Scope) (screen : Bool)
variable {z u d : Cursor} {v : Value} {id : Sigil.Visit} {es : List Action} {s : State}

@[coder_level 3] theorem origin (reach : Reachable (machine p q a screen) z)
    (go : Move p q a screen z (.send v id) u) :
    let t := session p q screen z.writer.edits
    let r := reply q screen z.writer.edits
    let k := Route.readGate p.cfg (Session.initial p.cfg) r (Route.sealed (RouteWriter.frame p))
    let a' := RouteClaim.request p.cfg 2
    let bad := z.marks.take 3
    let claim := fun ms => SigilGoal.ask t.goal k t.tickets (RouteClaim.store p.cfg ms) a'
    Permit p q a screen z (.send v id) ∧ next p q a screen z.writer .send = some u.writer ∧
    z.writer.auth.sampled = true ∧ (∀ b ∈ z.writer.auth.observed, b = some a) ∧
    z.marks = (script p.cfg t 0).take 4 ∧ u.marks = z.marks ++ [.ask v id] ∧
    id = a'.visit ∧ t.goal.status = .active ∧ 0 < (SecondWriter.waiting p q).tickets.left ∧
    r.signals = [] ∧ Route.inboxLines r = [] ∧ Spending.policy p.cfg.cap k.spent = .allow ∧
    bad.filterMap (emit p.cfg 0) = z.marks.filterMap (emit p.cfg 0) ∧ claim bad = none ∧
    ∃ l, claim z.marks = some l ∧ Session.ticket p.cfg t = some l := by
  have ok : Joined p q a screen z := (RouteCursor.safe p q a screen).reachable reach
  obtain ⟨permit,_,step⟩ := preserve p q a screen ok go
  have auth : Allowed p q a screen z.writer .send := permit.1
  have delivered := auth.2.2.2 rfl
  have key := (permit.2 v id rfl).1
  cases go with
  | @send s x ms y v id edge fresh all log =>
    have paid := (before p q a screen ok edge).2
    rcases s with ⟨⟨⟨desk,point⟩,obs,b⟩,live,edits⟩
    change point = .paid at paid
    subst point
    have w := window p q a screen ok.1
    have allow := (Route.source w).2.2.2.2.2.2.2.mp delivered
    obtain ⟨active,room,empty,lines,cost⟩ := allow
    have same := (RouteClaim.equivalent w q.first).1
    cases edge with
    | ask _ =>
      obtain ⟨word,_⟩ := preflight (Route.align w).2.2.2 ok.2.1
      obtain ⟨_,erase,no,_,l,paid,grant,_⟩ := RouteReady.preclaim w ok.2.1
      exact ⟨permit,step,fresh,all,word,rfl,key.trans same.symm,active,room,empty,lines,cost,
        by simpa only [List.append_nil] using erase [],no,l,paid,grant⟩

end Coder.System.CursorTrace

/- For any prefix, either no writer send occurred or this execution
contains the authorized transition. Subsequent observations may not match
the authority at that earlier send. They cannot enable another one. -/
namespace Coder.System.CursorTrace
open ForegroundSpine Handles HandlePath RouteWriter RouteCursor RouteLive

variable (p : Bridge.Profile) (q : SecondWriter.Plan) (a : PairAuthority.Scope) (screen : Bool)

@[coder_level 3] theorem dispatch {d : Cursor} {es : List Action} {s : State}
    (reach : Reachable (system p q a screen) s) (paid : s.auth.writer.2 = .paid)
    (run : Trace p q a screen (begin p s) es d) :
    let t := session p q screen s.edits
    let r := reply q screen s.edits
    let k := Route.readGate p.cfg (Session.initial p.cfg) r (Route.sealed (RouteWriter.frame p))
    let req := RouteClaim.request p.cfg 2
    let claim := fun ms => SigilGoal.ask t.goal k t.tickets (RouteClaim.store p.cfg ms) req
    (es.map sends).sum = 0 ∨
    ∃ pre z v u l, ∃ vs : List (Option PairAuthority.Scope),
      es = pre ++ Action.send v req.visit :: vs.map Action.sample ∧
      Trace p q a screen (begin p s) pre z ∧ Reachable (machine p q a screen) z ∧
      Permit p q a screen z (.send v req.visit) ∧ Move p q a screen z (.send v req.visit) u ∧
      next p q a screen z.writer .send = some u.writer ∧ Trace p q a screen u (vs.map Action.sample) d ∧
      z.writer.edits = s.edits ∧ z.writer.auth.sampled = true ∧
      (∀ b ∈ z.writer.auth.observed, b = some a) ∧
      t.goal.status = .active ∧ r.signals = [] ∧ Route.inboxLines r = [] ∧
      Spending.policy p.cfg.cap k.spent = .allow ∧ z.marks = (script p.cfg t 0).take 4 ∧
      claim (z.marks.take 3) = none ∧ claim z.marks = some l ∧ Session.ticket p.cfg t = some l ∧
      l.left + 1 = t.tickets.left ∧ l.used = req.visit :: t.tickets.used ∧
      d.writer.auth.writer.2 = .sent l ∧ d.writer.live = SecondWriter.pending p q l ∧
      (∀ g k' data, SigilGoal.ask g k' l data req = none) ∧
      ∀ more e, Trace p q a screen d more e → ∀ val id, Action.send val id ∉ more := by
  intro t r k req claim
  by_cases zero : (es.map sends).sum = 0
  · exact .inl zero
  right
  obtain ⟨_,_,_,_,_,_,_,_,_,hit⟩ := one_answer p q a screen reach paid run
  obtain ⟨_,_,_,l,enough,left,used,mark,live,off⟩ := hit zero
  obtain ⟨pre,z,v,id,u,vs,eq,path,go,tail,_,word,dead⟩ := locate p q a screen run zero
  obtain ⟨here,edits,_⟩ := project p q a screen (startPaid p q a screen reach paid) path
  change z.writer.edits = s.edits at edits
  have atEdge := origin p q a screen here go
  rw [edits] at atEdge
  obtain ⟨permit,step,fresh,all,ms,post,rfl,active,_,empty,lines,cost,_,bad,m,ok,grant⟩ := atEdge
  have store : RouteClaim.store p.cfg d.marks = RouteClaim.store p.cfg z.marks := by
    rw [word,post]; funext j; simp [RouteClaim.store,List.filterMap_cons,RouteClaim.binding]
  rw [store] at enough
  have same : m = l := Option.some.inj (ok.symm.trans enough)
  subst m
  refine ⟨pre,z,v,u,l,vs,eq,path,here,permit,go,step,tail,edits,fresh,all,active,empty,lines,cost,
    ms,bad,enough,grant,left,used,mark,live,off,?_⟩
  intro more e later
  obtain ⟨_,_,⟨_,rfl⟩,_⟩ := frozen p q a screen dead later
  simp

end Coder.System.CursorTrace
