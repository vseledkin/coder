import Coder.System.SecondWriter
import Coder.System.MixedJoin
import Coder.System.Decision

/-! Full graph only. Match a closed observation slice through reserve,
not a later success, to the uninterrupted writer. The wrapper key, normalized
receipts, writer origin and interpretation of the finalized view are inputs. -/
namespace Coder.System.WriterVisits
open Session SecondWriter
open VisitTrail (Visit)

@[coder_level 1] def slice := VisitSettlement.report.take 37
@[coder_level 0] abbrev Events := List VisitTrail.Event
@[coder_level 0] def visits (c : Config) := (slice.map (VisitLink.row c)).map VisitTrail.Row.visit
@[coder_level 0] def root (c : Config) (n : Nat) (name : String) : Visit :=
  ⟨VisitLink.owner c,"Coder",name,n,0⟩

-- Cut on Running (not on Returned). The pre-state contains exactly the
-- report prefix and all its exits, including the nested measurements.
@[coder_level 2] def Cut (c : Config) (xs : Events) (v : Visit) (pre : Events) : Prop :=
  (∃ tail, xs = pre ++ .running v :: tail) ∧
  (∃ s t, VisitTrail.run (VisitLink.owner c) {} pre = some s ∧
    VisitTrail.Valid (VisitLink.owner c) s ∧ s.stack = [] ∧
    VisitTrail.step (VisitLink.owner c) s (.running v) = some t) ∧
  pre.filterMap VisitTrail.Event.start = (visits c).take (v.id-1) ∧
  (∀ u ∈ pre.filterMap VisitTrail.Event.start, VisitTrail.Event.finish ⟨u,.returned⟩ ∈ pre) ∧
  (∀ u ∈ xs.filterMap VisitTrail.Event.start, u.id = v.id → u = v) ∧
  VisitTrail.Event.finish ⟨v,.returned⟩ ∈ xs

variable {c : Config} {xs : Events}

@[coder_level 2] theorem locate (checked : VisitLink.accepts c slice xs = true)
    {n name label} (occurs : VisitBridge.root n name label ∈ slice) :
    ∃ pre, Cut c xs (root c n name) pre := by
  let v := root c n name
  obtain ⟨t,run,pair⟩ := (VisitLink.accepts_iff ..).mp checked
  obtain ⟨valid,starts,_⟩ := VisitTrail.history (VisitTrail.initial _) run
  change t.started = xs.filterMap VisitTrail.Event.start at starts
  have all : ∀ e ∈ slice, e.outcome ≠ "failed" := by decide
  obtain ⟨seen,done,_⟩ := VisitLink.observed_return run pair occurs (all _ occurs)
  have event {z : VisitTrail.Close} {ys : Events} (h : z ∈ ys.filterMap VisitTrail.Event.stop) :
      VisitTrail.Event.finish z ∈ ys := by
    obtain ⟨e,he,eq⟩ := List.mem_filterMap.mp h
    cases e <;> simp [VisitTrail.Event.stop] at eq
    subst_vars; exact he
  have mem : VisitTrail.Event.running v ∈ xs := by
    obtain ⟨e,he,eq⟩ := List.mem_filterMap.mp seen
    cases e <;> simp [VisitTrail.Event.start] at eq
    subst_vars; exact he
  obtain ⟨pre,tail,eq⟩ := List.mem_iff_append.mp mem
  have split := run
  rw [eq] at split
  obtain ⟨s,before,ok,a,b,rest⟩ := VisitTrail.prefixes split
  obtain ⟨u,hit⟩ : ∃ u, VisitTrail.step (VisitLink.owner c) s (.running v) = some u := by
    cases h : VisitTrail.step (VisitLink.owner c) s (.running v) with
    | none => simp [VisitTrail.run,List.foldlM_cons,h] at rest
    | some u => exact ⟨u,rfl⟩
  obtain ⟨_,serial,_,shape,_⟩ := VisitTrail.enter_iff.mp hit
  have empty : s.stack = [] := by
    cases h : s.stack with
    | nil => rfl
    | cons x more => cases more <;> simp [h,VisitTrail.nested,v,root] at shape
  refine ⟨pre,⟨tail,eq⟩,⟨s,u,before,ok,empty,hit⟩,?_,?_,?_,event done⟩
  · change _ = (visits c).take (v.id-1)
    have heads : visits c = pre.filterMap VisitTrail.Event.start ++
        (.running v :: tail).filterMap VisitTrail.Event.start := (VisitTrail.report_prefix split pair).1
    rw [serial,Nat.add_sub_cancel,heads,← a,List.take_left]
  · intro w hw
    rw [← a] at hw
    obtain ⟨z,memZ,hz⟩ := ((VisitTrail.partition ok w).mp hw).resolve_left (by simp [empty])
    rw [b] at memZ
    have full : z ∈ t.finished := by
      rw [(VisitTrail.history (VisitTrail.initial _) run).2.2,eq,List.filterMap_append]
      exact List.mem_append_right _ (List.mem_append_left _ memZ)
    obtain ⟨r,hr,matchZ⟩ := (VisitTrail.pair_spec.mp pair).2.2 z full
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    have returned : z.phase = .returned := by
      cases h : z.phase with
      | returned => rfl
      | failed => exact False.elim (all e he ((VisitTrail.compatible_spec.mp matchZ).2.1 h))
    have ez : z = ⟨w,.returned⟩ := by cases z; simp_all only
    rw [← ez]; exact event memZ
  · intro w hw same
    rw [← starts] at hw seen
    exact VisitTrail.by_id (VisitTrail.distinct valid).1 hw seen same

variable (p : Bridge.Profile) (q : Plan)

-- The ask@32 visit carries BOTH the last host event and the second send.
-- Never infer a second submission or an immediate tool settlement from it.
@[coder_level 1] def callback (v : Visit) : Option Delivery.Event :=
  if v.agent != "Coder" || v.frame != 0 then none else
  match v.id,v.site with
  | 19,"final" => some (.finish 1 q.turn.view,.sealed)
  | 20,"queue" => some (.deliver p.cfg.owner,.reminder)
  | 21,"turn" => some (.beginTurn,.began)
  | 32,"ask" => some (.ask,.sent)
  | _,_ => none

@[coder_level 3] def action := VisitSettlement.participant p.cfg p.origin q.text q.turn.receipt
@[coder_level 0] def tagged {α : Type} (f : Visit → Option α) (vs : List Visit) :=
  vs.filterMap fun v => (f v).map (v,·)
@[coder_level 0] def submit : Lineage.Action := .run (.accept (.send (one p)))
@[coder_level 1] def window : Delivery.Window := ⟨middle p q,q.turn.view⟩

variable {d : Refresh.State} {l : Sigil.Ledger}

@[coder_level 3] theorem align (start : Launch p q d) :
    VisitBridge.first p.cfg q.text = middle p q ∧
    ∀ t, Selective.bind p.origin.supply (VisitBridge.first p.cfg q.text)
      (key p.cfg 2) q.turn.receipt = binding p q t := by
  have eq : VisitBridge.first p.cfg q.text = middle p q := by
    have h := first_replay p q start true
    unfold seedTrace at h
    rw [(enter p q start).2.2.2.2.1] at h
    exact congrArg Session.Trace.state h
  rw [eq]; exact ⟨rfl,fun _ => rfl⟩

@[coder_level 3] theorem producers (held : Reachable (SecondWriter.system p q) (d,.held l))
    (checked : VisitLink.accepts p.cfg slice xs = true) :
    let vs := xs.filterMap VisitTrail.Event.start
    let v := root p.cfg
    tagged (action p q) vs = [(v 13 "ask",submit p),(v 18 "finish",(answer p q).1),
      (v 32 "ask",(deliver p q).1),(v 37 "reserve",(reserve p q l).1)] ∧
    tagged (callback p q) vs = [(v 19 "final",(.finish 1 q.turn.view,.sealed)),
      (v 20 "queue",(.deliver p.cfg.owner,.reminder)),(v 21 "turn",(.beginTurn,.began)),
      (v 32 "ask",(.ask,.sent))] ∧
    vs.filterMap (action p q) = submit p :: (path p q l).map Prod.fst ∧
    vs.filterMap (callback p q) = q.turn.events := by
  intro vs v
  obtain ⟨s,run,pair⟩ := (VisitLink.accepts_iff ..).mp checked
  have order : vs = visits p.cfg := by
    have h : s.started = vs := (VisitTrail.history (VisitTrail.initial _) run).2.1
    exact h.symm.trans (VisitTrail.pair_spec.mp pair).2.1.symm
  have eq := (align p q ((SecondWriter.safe p q).reachable held).1).2 l
  rw [order,(bound p q held).ordered]
  let b := Selective.bind p.origin.supply (VisitBridge.first p.cfg q.text) (key p.cfg 2) q.turn.receipt
  have same : (reserve p q l).1 = Lineage.Action.run (.reserve Selective.singleton b) := by
    unfold b; rw [eq]; rfl
  unfold path
  rw [List.map_cons,List.map_cons,List.map_cons,same]
  exact ⟨rfl,rfl,rfl,rfl⟩

-- Both machines see only the events from the earlier, already closed
-- visits. Each dispatch is justified from ITS OWN pre-state.
@[coder_level 3] def At (xs : Events) (v : Visit) (s : Lineage.Node) (h : Delivery.Phase)
    (a : Option Lineage.Action) (e : Option Delivery.Event) : Prop :=
  ∃ pre, Cut p.cfg xs v pre ∧
    Lineage.Trace p.cfg p.origin (Bridge.start p)
      ((pre.filterMap VisitTrail.Event.start).filterMap (action p q)) s ∧
    Execution (Delivery.host p.cfg (window p q)) Delivery.records .pending
      ((pre.filterMap VisitTrail.Event.start).filterMap (callback p q)) h ∧
    action p q v = a ∧ callback p q v = e ∧
    (∀ x, a = some x → Lineage.Guard p.cfg p.origin s.2 s.1 x) ∧
    (∀ y, e = some y → Delivery.permission p.cfg (window p q) (Delivery.remaining h) y)

@[coder_level 3] theorem atRoot (start : Launch p q d) (text : q.text.update = .progress)
    (checked : VisitLink.accepts p.cfg slice xs = true)
    {n name label} (occurs : VisitBridge.root n name label ∈ slice)
    {s : Lineage.Node} {h : Delivery.Phase} {a e}
    (prior : Lineage.Trace p.cfg p.origin (Bridge.start p)
      (((visits p.cfg).take (n-1)).filterMap (action p q)) s)
    (host : Execution (Delivery.host p.cfg (window p q)) Delivery.records .pending
      (((visits p.cfg).take (n-1)).filterMap (callback p q)) h)
    (bill : action p q (root p.cfg n name) = a) (call : callback p q (root p.cfg n name) = e)
    (edge : ∀ x, a = some x → ∃ t, Lineage.Step p.cfg p.origin s x t)
    (next : ∀ y, e = some y → ∃ t, (Delivery.host p.cfg (window p q)).step h y t) :
    At p q xs (root p.cfg n name) s h a e := by
  obtain ⟨pre,cut⟩ := locate checked occurs
  have eq : pre.filterMap VisitTrail.Event.start = (visits p.cfg).take (n-1) := cut.2.2.1
  have init : Reachable (Lineage.system p.cfg p.origin) (Bridge.start p) :=
    .start ⟨⟨_,⟨rfl,p.admissible⟩,rfl⟩,rfl⟩
  refine ⟨pre,cut,by rw [eq]; exact prior,by rw [eq]; exact host,bill,call,?_,?_⟩
  · intro x hx
    obtain ⟨_,hit⟩ := edge x hx
    exact (Lineage.safe ..).dispatch (prior.reachable init) hit
  · intro y hy
    obtain ⟨_,hit⟩ := next y hy
    have ok := (SecondWriter.progress p q start text).2
    exact (Delivery.refines p.cfg (window p q) ok).dispatch (Delivery.protocol_safe _ _ ok)
      (host.reachable (.start rfl)) hit

-- A specification of this bounded history, not an assertion about every
-- writer point or all possible graph paths.
@[coder_level 4] structure Flow (xs : Events) (l : Sigil.Ledger) : Prop where
  submitted : At p q xs (root p.cfg 13 "ask") (Bridge.start p) .pending (some (submit p)) none
  paid : At p q xs (root p.cfg 18 "finish") (front p q .first) .pending (some (answer p q).1) none
  sealed : At p q xs (root p.cfg 19 "final") (front p q .paid) .pending none
    (some (.finish 1 q.turn.view,.sealed))
  saved : At p q xs (root p.cfg 20 "queue") (front p q .paid) .ready none
    (some (.deliver p.cfg.owner,.reminder))
  begun : At p q xs (root p.cfg 21 "turn") (front p q .paid) .delivered none
    (some (.beginTurn,.began))
  sent : At p q xs (root p.cfg 32 "ask") (front p q .paid) .begun (some (deliver p q).1)
    (some (.ask,.sent))
  classified : At p q xs (root p.cfg 36 "classify") (front p q (.sent l)) .stopped none none
  reserved : At p q xs (root p.cfg 37 "reserve") (front p q (.sent l)) .stopped
    (some (reserve p q l).1) none

@[coder_level 4] theorem flow (held : Reachable (SecondWriter.system p q) (d,.held l))
    (checked : VisitLink.accepts p.cfg slice xs = true) : Flow p q xs l := by
  obtain ⟨start,_,text,⟨host,grant⟩,tool⟩ := (SecondWriter.safe p q).reachable held
  have sent : Lineage.Step p.cfg p.origin (Bridge.start p) (submit p) (front p q .first) :=
    (Bridge.front p).simulate _ _ _ (enter p q start).1
  have paid := (simulate p q (Step.answer start.2.1 text)).2
  have again := (simulate p q (Step.deliver start.2.1 host grant)).2
  have lock := (simulate p q (Step.reserve (l := l) start.2.1 tool)).2
  have oneHit : Lineage.Trace p.cfg p.origin (Bridge.start p) [submit p] (front p q .first) :=
    .cons sent .nil
  have twoHit : Lineage.Trace p.cfg p.origin (Bridge.start p) [submit p,(answer p q).1]
      (front p q .paid) := .cons sent (.cons paid .nil)
  have threeHit : Lineage.Trace p.cfg p.origin (Bridge.start p)
      [submit p,(answer p q).1,(deliver p q).1] (front p q (.sent l)) :=
    .cons sent (.cons paid (.cons again .nil))
  let H := Delivery.host p.cfg (window p q)
  let a : Delivery.Event := (.finish 1 q.turn.view,.sealed)
  let b : Delivery.Event := (.deliver p.cfg.owner,.reminder)
  let g : Delivery.Event := (.beginTurn,.began)
  let z : Delivery.Event := (.ask,.sent)
  have A : H.step .pending a .ready := ⟨by decide,by simp [Delivery.applyAction,a,window,middle,posted,Accounting.record,waiting,dispatched,initial]⟩
  have B : H.step .ready b .delivered := by
    obtain ⟨_,_,_,_,active,room,idle,live,cap⟩ := (bound p q held).launch
    exact ⟨by decide, by simp [Delivery.applyAction,b,window,Nat.not_le_of_gt room,
      SigilGoal.allowed,gate,active,room,idle,live,cap]⟩
  have G : H.step .delivered g .begun := ⟨by decide,rfl⟩
  have Z : H.step .begun z .stopped := ⟨by decide,rfl⟩
  have h1 : Execution H Delivery.records .pending [a] .ready := .cons A .nil
  have h2 : Execution H Delivery.records .pending [a,b] .delivered := .cons A (.cons B .nil)
  have h3 : Execution H Delivery.records .pending [a,b,g] .begun := .cons A (.cons B (.cons G .nil))
  have h4 : Execution H Delivery.records .pending [a,b,g,z] .stopped :=
    .cons A (.cons B (.cons G (.cons Z .nil)))
  have res : action p q (root p.cfg 37 "reserve") = some (reserve p q l).1 := by
    change some (Lineage.Action.run (.reserve Selective.singleton
      (Selective.bind p.origin.supply (VisitBridge.first p.cfg q.text) (key p.cfg 2) q.turn.receipt))) = _
    rw [(align p q start).2 l]; rfl
  constructor
  · exact atRoot p q start text checked (label := "returned") (by decide) .nil .nil rfl rfl
      (by intro _ eq; cases eq; exact ⟨_,sent⟩) (by simp)
  · exact atRoot p q start text checked (label := "final") (by decide) oneHit .nil rfl rfl
      (by intro _ eq; cases eq; exact ⟨_,paid⟩) (by simp)
  · exact atRoot p q start text checked (label := "ready") (by decide) twoHit .nil rfl rfl
      (by simp) (by intro _ eq; cases eq; exact ⟨_,A⟩)
  · exact atRoot p q start text checked (label := "delivered") (by decide) twoHit h1 rfl rfl
      (by simp) (by intro _ eq; cases eq; exact ⟨_,B⟩)
  · exact atRoot p q start text checked (label := "ready") (by decide) twoHit h2 rfl rfl
      (by simp) (by intro _ eq; cases eq; exact ⟨_,G⟩)
  · exact atRoot p q start text checked (label := "returned") (by decide) twoHit h3 rfl rfl
      (by intro _ eq; cases eq; exact ⟨_,again⟩) (by intro _ eq; cases eq; exact ⟨_,Z⟩)
  · exact atRoot p q start text checked (label := "tools") (by decide) threeHit h4 rfl rfl
      (by simp) (by simp)
  · exact atRoot p q start text checked (label := "durable") (by decide) threeHit h4 res rfl
      (by intro _ eq; cases eq; exact ⟨_,lock⟩) (by simp)

-- Use a prefix of the private host program, not Completion.last (which
-- would already call Perform and use a future stopped goal). Ports carry
-- producer metadata; a private View's generation isn't q.turn.view.
@[coder_level 3] def stage (c : Config) (s : State) :
    Option (Handles.Port × Handles.Port × Handles.Port × Handles.Completion.Stage) := do
  let f ← Handles.start c.limit
  let (h,.delivered) ← Handles.close c s f | none
  let (begun,.ready t) := Handles.beginTurn h f.obj.value c.limit c.limit | none
  let (prepared,v) ← Handles.prepare begun t
  guard (Handles.viewOK prepared v)
  let (sent,a) ← Handles.send prepared t v true true
  guard (Handles.attemptOK sent t a)
  let grant := (Continuation.tools s).contains .update
  let (result,calls) ← Handles.Completion.acceptTools sent t v (.toolReply sent.turns) grant
  let held ← Handles.Completion.act sent t calls grant false .accepted
  let n := f.answer.visit + 3
  return (⟨n+11,a⟩,⟨n+15,result⟩,⟨n+15,calls⟩,held)

@[coder_level 3] theorem ports (held : Reachable (SecondWriter.system p q) (d,.held l)) :
    let s := middle p q
    let k := (binding p q l).id.serial
    Handles.start p.cfg.limit = some (Handles.expected p.cfg.limit 0) ∧
    stage p.cfg s = some (⟨32,.attempt k k⟩,⟨36,.toolResult k⟩,⟨36,.calls k⟩,.reserved) ∧
    Decision.choose p.cfg true s (.plain [] []) = .saved ∧
    ∀ inbox, Decision.choose p.cfg true s inbox = .saved ↔ Sample.contents inbox = [] := by
  intro s k
  obtain ⟨start,_,text,⟨host,grant⟩,_⟩ := (SecondWriter.safe p q).reachable held
  have ready := (SecondWriter.progress p q start text).2
  obtain ⟨_,_,_,_,active,room,idle,_,_⟩ := (bound p q held).launch
  have space : 1 < p.cfg.limit := room
  have first := Handles.opened p.cfg.limit (by omega)
  have route := (Delivery.available p.cfg ready.1 ready.2.1 ready.2.2).mp
    (Option.isSome_iff_exists.mpr ⟨l,grant⟩)
  have go : Handles.close p.cfg s (Handles.expected p.cfg.limit 0) =
      some (Handles.idle 1 p.cfg.limit,.delivered) :=
    (Handles.gate_iff (c := p.cfg) (s := s) (i := 0) ready rfl).mpr (by unfold s; rw [route]; rfl)
  have criterion (inbox : Sample.Inbox) : Decision.choose p.cfg true s inbox = .saved ↔
      Sample.contents inbox = [] := by
    constructor
    · intro eq
      exact (((Decision.sampled_cost p.cfg true s inbox).1).mp (by rw [eq]; rfl)).2.1
    · intro empty
      apply (Decision.exact_callback p.cfg true ready inbox (fun _ => idle)).mpr
      have clear : Sample.sampled inbox s = s := by simp [Sample.sampled,(Sample.stable inbox).2.1,empty]
      change ∃ ys u, Execution (Delivery.host p.cfg ⟨Sample.sampled inbox s,q.turn.view⟩)
        Delivery.records .pending ys u ∧ (.ask,.sent) ∈ ys
      rw [clear]; exact ⟨_,_,host⟩
  refine ⟨first,?_,(criterion _).mpr rfl,criterion⟩
  have active' : s.goal.status = .active := active
  have id : k = 2 := rfl
  unfold Handles.expected at go
  simp [stage,first,go,(Continuation.scope s active').1,id,Handles.idle,Handles.beginTurn,
    Nat.not_le_of_gt space,Handles.prepare,Handles.live,Handles.viewOK,Handles.send,Handles.attemptOK,
    Handles.Completion.acceptTools,Handles.Completion.act,guard,Handles.expected]

-- Before reservation fix only the normalized tool reply. From this
-- specific sent state the *whole* binding, not just its serial, is forced.
@[coder_level 3] theorem exclusive (held : Reachable (SecondWriter.system p q) (d,.held l))
    (x : Reservation.Binding) (same : x.receipt = q.turn.receipt) :
    let e : SecondWriter.Event := (.run (.reserve Selective.singleton x),[])
    (Allowed p q (d,.sent l) e ↔ x = binding p q l) ∧
    ((∃ t, Step p q (d,.sent l) e t) ↔ x = binding p q l) := by
  intro e
  obtain ⟨start,_,text,⟨host,grant⟩,tool⟩ := (SecondWriter.safe p q).reachable held
  have pre : Reachable (SecondWriter.system p q) (d,.sent l) :=
    .next (SecondWriter.progress p q start text).1 (Step.deliver start.2.1 host grant)
  have hit : Step p q (d,.sent l) (reserve p q l) (d,.held l) := .reserve start.2.1 tool
  have auth : Allowed p q (d,.sent l) (reserve p q l) := (SecondWriter.safe p q).dispatch pre hit
  have eq : Allowed p q (d,.sent l) e ↔ x = binding p q l := by
    refine ⟨fun h => ?_,?_⟩
    · exact (MixedJoin.exclusive (c := p.cfg) (o := p.origin) (xs := [SecondWriter.prior p q])
        (w := pending p q l) (b := binding p q l) auth.2.1 x same).mp h.2.1
    · intro hx; unfold e; rw [hx]; exact auth
  refine ⟨eq,fun ⟨_,h⟩ => eq.mp ((SecondWriter.safe p q).dispatch pre h),?_⟩
  intro hx; unfold e; rw [hx]; exact ⟨_,hit⟩

@[coder_level 3] def ledger (xs : Events) := (xs.filterMap VisitTrail.Event.start).filterMap (action p q)
@[coder_level 2] def callbacks (xs : Events) := (xs.filterMap VisitTrail.Event.start).filterMap (callback p q)

-- The same pre-reserve cut fixes the sent state, the earlier return of
-- Classify (the producer of BOTH outputs), and the exact next writer step.
@[coder_level 4] theorem booking (held : Reachable (SecondWriter.system p q) (d,.held l))
    (checked : VisitLink.accepts p.cfg slice xs = true)
    (matched : Flow p q xs l) :
    ∃ pre, Cut p.cfg xs (root p.cfg 37 "reserve") pre ∧
      VisitTrail.Event.finish ⟨root p.cfg 36 "classify",.returned⟩ ∈ pre ∧
      callbacks p q pre = q.turn.events ∧
      (∀ w, Lineage.Trace p.cfg p.origin (Bridge.start p) (ledger p q pre) w ↔
        w = front p q (.sent l)) ∧
      ledger p q xs = ledger p q pre ++ [(reserve p q l).1] ∧
      Allowed p q (d,.sent l) (reserve p q l) ∧
      Step p q (d,.sent l) (reserve p q l) (d,.held l) := by
  obtain ⟨pre,cut,history,_,act,_,_,_⟩ := matched.reserved
  have order : pre.filterMap VisitTrail.Event.start = (visits p.cfg).take 36 := cut.2.2.1
  obtain ⟨start,_,text,⟨host,grant⟩,tool⟩ := (SecondWriter.safe p q).reachable held
  have hit : Step p q (d,.sent l) (reserve p q l) (d,.held l) := .reserve start.2.1 tool
  have reach : Reachable (SecondWriter.system p q) (d,.sent l) :=
    .next (SecondWriter.progress p q start text).1 (Step.deliver start.2.1 host grant)
  refine ⟨pre,cut,cut.2.2.2.1 _ ?_,?_,?_,?_,(SecondWriter.safe p q).dispatch reach hit,hit⟩
  · rw [order]; exact List.mem_of_getElem? (i := 35) rfl
  · rw [callbacks,order,(bound p q held).ordered]; rfl
  · intro w
    exact ⟨fun other => MixedJoin.unique other history,fun h => h.symm ▸ history⟩
  · obtain ⟨tail,split⟩ := cut.1
    have size : (xs.filterMap VisitTrail.Event.start).length = 37 := by
      -- Count using the reserve cut and absence of later report IDs.
      obtain ⟨t,run,pair⟩ := (VisitLink.accepts_iff ..).mp checked
      have eq : t.started = xs.filterMap VisitTrail.Event.start :=
        (VisitTrail.history (VisitTrail.initial _) run).2.1
      rw [← eq,← (VisitTrail.pair_spec.mp pair).2.1]; rfl
    have last : tail.filterMap VisitTrail.Event.start = [] := by
      rw [split,List.filterMap_append,order,List.length_append,List.filterMap_cons] at size
      change 36 + ((tail.filterMap VisitTrail.Event.start).length + 1) = 37 at size
      exact List.length_eq_zero_iff.mp (by omega)
    rw [ledger,ledger,split,List.filterMap_append,List.filterMap_cons,VisitTrail.Event.start,last]
    simp [List.filterMap_append,act]

@[coder_level 4] structure Joined (d : Refresh.State) (l : Sigil.Ledger) (xs : Events) : Prop where
  graph : p.graph = true
  checked : VisitLink.accepts p.cfg slice xs = true
  held : Reachable (SecondWriter.system p q) (d,.held l)
  owned : Bound p q d l
  order : Flow p q xs l
  first : Handles.start p.cfg.limit = some (Handles.expected p.cfg.limit 0)
  privatePorts : stage p.cfg (middle p q) = some (⟨32,.attempt 2 2⟩,⟨36,.toolResult 2⟩,
    ⟨36,.calls (binding p q l).id.serial⟩,.reserved)
  decision : ∀ inbox, Decision.choose p.cfg true (middle p q) inbox = .saved ↔ Sample.contents inbox = []
  events : callbacks p q xs = q.turn.events
  execution : Execution (Delivery.host p.cfg (window p q)) Delivery.records .pending
    (callbacks p q xs) .stopped
  writer : SecondWriter.Trace p q (d,.first) (path p q l) (d,.held l)
  mapped : ledger p q xs = submit p :: (path p q l).map Prod.fst
  splice : ∃ pre, Bridge.Trace p (Bridge.initial p) pre (before p d) ∧
    Bridge.Step p (before p d) (.send q.key (one p)) (dispatchedNode p q d) ∧
    ∀ w, Lineage.Trace p.cfg p.origin (Bridge.start p)
      (pre.filterMap Bridge.frontEvent ++ ledger p q xs) w ↔ w = front p q (.held l)

@[coder_level 4] theorem joined (graph : p.graph = true)
    (held : Reachable (SecondWriter.system p q) (d,.held l))
    (checked : VisitLink.accepts p.cfg slice xs = true) : Joined p q d l xs := by
  obtain ⟨start,_,_,⟨host,_⟩,_⟩ := (SecondWriter.safe p q).reachable held
  obtain ⟨writer,_,pre,left,right⟩ := SecondWriter.common p q held
  obtain ⟨_,_,acts,calls⟩ := producers p q held checked
  obtain ⟨first,privatePorts,_,decision⟩ := ports p q held
  refine ⟨graph,checked,held,bound p q held,flow p q held checked,first,privatePorts,decision,
    calls,?_,writer,acts,pre,left,(enter p q start).1,?_⟩
  · rw [callbacks,calls]; exact host.1
  · intro w
    rw [ledger,acts]
    exact ⟨fun other => MixedJoin.unique other right,fun h => h.symm ▸ right⟩

-- No assumed writer endpoint in this direction. Report acceptance does
-- not dispense with the post-progress gate or the actual host schedule.
@[coder_level 4] theorem possible (start : Launch p q d) (graph : p.graph = true)
    (checked : VisitLink.accepts p.cfg slice xs = true) :
    (∃ l, Joined p q d l xs) ↔ q.text.update = .progress ∧
      SigilGoal.allowed (middle p q).goal (gate p.cfg (middle p q)) = true ∧
      q.turn.events = callbacks p q xs ∧ q.turn.receipt.update = .complete := by
  have order : callbacks p q xs = Delivery.success p.cfg (window p q) := by
    obtain ⟨t,run,pair⟩ := (VisitLink.accepts_iff ..).mp checked
    have eq : t.started = xs.filterMap VisitTrail.Event.start :=
      (VisitTrail.history (VisitTrail.initial _) run).2.1
    rw [callbacks,← eq,← (VisitTrail.pair_spec.mp pair).2.1]; rfl
  rw [order]
  exact Iff.trans (b := ∃ l, Reachable (SecondWriter.system p q) (d,.held l))
    ⟨fun ⟨l,h⟩ => ⟨l,h.held⟩,fun ⟨l,h⟩ => ⟨l,joined p q graph h checked⟩⟩
    (SecondWriter.criterion p q start)

namespace Controls
open SecondWriter.Example (profile)

@[coder_level 1] def plan (view : Nat) (u : Receipt) : Plan :=
  ⟨⟨7,1⟩,⟨2,[Mixed.first]⟩,Mixed.text,
    ⟨view,Delivery.success Mixed.cfg ⟨Mixed.progress,view⟩,u⟩⟩
@[coder_level 0] def second : Sigil.Ledger := ⟨1,[Mixed.second,Mixed.first]⟩
@[coder_level 1] def trace := VisitLink.notifications Mixed.cfg slice

-- Same acquired desk, arbitrary finalized view label and normalized tool
-- reply. No receipts from another execution are used in the construction.
@[coder_level 4] theorem actual :
    ∃ desk, ∀ view (u : Receipt), u.update = Goal.Update.complete →
      Joined (profile true) (plan view u) desk second trace := by
  obtain ⟨desk,start⟩ := acquire (profile true) (plan 0 MixedJoin.tool) rfl rfl
  refine ⟨desk,?_⟩
  intro view u complete
  let q := plan view u
  have launch : Launch (profile true) q desk := start
  have ok : VisitLink.accepts Mixed.cfg slice trace = true := by decide
  have host : Turns.Delivered Mixed.cfg Mixed.progress q.turn := Turns.enabled _ _ view u rfl
  have reach : Reachable (SecondWriter.system (profile true) q) (desk,.held second) :=
    .next (.next (SecondWriter.progress _ _ launch rfl).1
      (Step.deliver launch.2.1 host (show ticket Mixed.cfg Mixed.progress = some second from rfl)))
      (Step.reserve launch.2.1 complete)
  exact joined _ _ rfl reach ok

-- MixedJoin's schedule has output 7, whereas SecondWriter.Example uses 8.
-- Join the measured variant to its *entire* held image, not just serial 2.
set_option maxRecDepth 4096 in
@[coder_level 4] theorem witness :
    let p := profile true
    let q := plan 17 MixedJoin.tool
    let b := binding p q second
    ∃ desk, Joined p q desk second trace ∧
      trace = MixedJoin.events.take 74 ∧
      (∀ future, MixedJoin.read (MixedJoin.beforeReserve true ++ future) = some ⟨2,1,2⟩) ∧
      b = (MixedJoin.Anchor.mk 2 1 2).bind p.cfg p.origin q.turn.receipt ∧
      (∀ w, Lineage.Trace p.cfg p.origin (Bridge.start p) (MixedJoin.actions p.origin 37) w ↔
        w = front p q (.held second)) ∧
      Permit p.cfg (pending p q second) (MixedJoin.stale b).post ∧
      ¬ Allowed p q (desk,.sent second) (.run (.reserve Selective.singleton (MixedJoin.stale b)),[]) ∧
      ¬ ∃ t, Step p q (desk,.sent second) (.run (.reserve Selective.singleton (MixedJoin.stale b)),[]) t := by
  intro p q b
  obtain ⟨desk,all⟩ := actual
  have hit := all 17 MixedJoin.tool rfl
  obtain ⟨pre,cut,_,_,unique,_,_,step⟩ := booking p q hit.held hit.checked hit.order
  have head := (unique _).mpr rfl
  have ending : Lineage.Trace p.cfg p.origin (Bridge.start p) (MixedJoin.actions p.origin 37)
      (front p q (.held second)) := by
    have eq : MixedJoin.actions p.origin 37 = ledger p q pre ++ [(reserve p q second).1] := by
      have fixed : ledger p q pre = [submit p,(answer p q).1,(deliver p q).1] := by
        rw [ledger,cut.2.2.1]; rfl
      rw [fixed]; rfl
    rw [eq]; exact SecondWriter.append p head (.cons (simulate p q step).2 .nil)
  have bad : MixedJoin.stale b ≠ b := by
    intro h
    have impossible : 10 = (11 : Nat) := congrArg (fun z => z.base.generation) h
    contradiction
  obtain ⟨guarded,allowed⟩ := exclusive p q hit.held (MixedJoin.stale b) rfl
  exact ⟨desk,hit,rfl,MixedJoin.observed true,rfl,fun w =>
    ⟨fun other => MixedJoin.unique other ending,fun h => h.symm ▸ ending⟩,
    hit.owned.permit,fun ok => bad (guarded.mp ok),fun ok => bad (allowed.mp ok)⟩

-- Even full typed callbacks plus retained writer desk and ticket cannot
-- identify the receipt or finalized view. These are different inputs,
-- NOT two outcomes of one fixed writer plan.
@[coder_level 4] theorem blind :
    let p := profile true
    let q := plan 17 MixedJoin.tool
    let q' := SecondWriter.Example.plan
    let q'' := plan 99 MixedJoin.tool
    ∃ desk, Joined p q desk second trace ∧ Joined p q' desk second trace ∧
      Joined p q'' desk second trace ∧
      front p q' (.held second) = Mixed.ready ∧
      callbacks p q trace = callbacks p q' trace ∧
      callbacks p q trace ≠ callbacks p q'' trace ∧
      binding p q second = binding p q'' second ∧
      ∀ decode : Events → Reservation.Binding,
        ¬ (decode trace = binding p q second ∧ decode trace = binding p q' second) := by
  intro p q q' q''
  obtain ⟨desk,all⟩ := actual
  refine ⟨desk,all 17 MixedJoin.tool rfl,all 17 Mixed.finalReply rfl,
    all 99 MixedJoin.tool rfl,rfl,rfl,by decide +kernel,rfl,?_⟩
  rintro decode ⟨h,h'⟩
  have impossible : some 7 = (some 8 : Option Nat) :=
    congrArg (fun z => z.receipt.output) (h.symm.trans h')
  contradiction

-- An early reserve start (before classify returns) has the same start
-- projection. Changing the wrapper key does not even change the wire codes.
@[coder_level 4] theorem negative :
    let early := trace.take 71 ++ (trace.drop 72).take 1 ++ (trace.drop 71).take 1 ++ trace.drop 73
    let foreign := {Mixed.cfg with owner := 23,run := 67}
    let other := VisitLink.notifications foreign slice
    early.filterMap VisitTrail.Event.start = trace.filterMap VisitTrail.Event.start ∧
    VisitLink.accepts Mixed.cfg slice early = false ∧
    VisitLink.accepts Mixed.cfg slice (trace.take 73) = false ∧
    VisitLink.accepts foreign slice other = true ∧
    VisitLink.accepts Mixed.cfg slice other = false ∧
    other.map VisitSettlement.encode = trace.map VisitSettlement.encode ∧
    VisitLink.owner foreign ≠ VisitLink.owner Mixed.cfg := by decide +kernel

-- A successful stack check does not validate a primitive's outcome label.
-- A saved decision cannot authorize BeginTurn before the reminder.
@[coder_level 4] theorem swapped :
    let p := profile true
    let q := plan 17 MixedJoin.tool
    let wrong := {q with turn := {q.turn with events := [(.finish 1 17,.sealed),
      (.beginTurn,.began),(.deliver p.cfg.owner,.reminder),(.ask,.sent)]}}
    let relabeled := slice.take 36 ++ [VisitBridge.root 37 "reserve" "skipped"]
    VisitLink.accepts p.cfg relabeled trace = true ∧ relabeled ≠ slice ∧
    ∃ desk, Joined p q desk second trace ∧ Launch p wrong desk ∧
      Decision.choose p.cfg true (middle p wrong) (.plain [] []) = .saved ∧
      ¬ ∃ l, Joined p wrong desk l trace := by
  intro p q wrong relabeled
  obtain ⟨desk,all⟩ := actual
  have hit := all 17 MixedJoin.tool rfl
  have launch : Launch p wrong desk := ((SecondWriter.safe _ _).reachable hit.held).1
  refine ⟨by decide +kernel,by decide +kernel,desk,hit,launch,rfl,?_⟩
  intro bad
  have eq := ((possible p wrong launch rfl hit.checked).mp bad).2.2.1
  exact (by decide +kernel : wrong.turn.events ≠ callbacks p wrong trace) eq

end Controls
end Coder.System.WriterVisits
