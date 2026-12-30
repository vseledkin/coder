import Coder.System.PairAuthority
import Coder.System.RetryPair
import Coder.System.Admission
import Coder.Retry

/-! Serialized Full Responses; retry only an explicit, receipt-free server
rejection in the request layer. The per-attempt scope probe and return tag
are proposed parent obligations, not properties of the transport observer. -/
namespace Coder.System.AttemptScope
open SecondWriter
open PairAuthority (Scope Samples intact)

-- Proof metadata, not an on-wire header. In particular stamp is the
-- logical allocation coordinate, not a claim of early UUID creation.
@[coder_level 0] structure Request where
  scope : Scope
  logical : Sigil.Visit
  pursuit : Lifecycle.Key
  stamp : Nat
  deriving DecidableEq

@[coder_level 0] structure Tag where
  request : Request
  wire : Nat
  deriving DecidableEq

-- No probe before the rejection can arm the next attempt. Late observations
-- can invalidate future work but cannot turn a return into a rejection.
@[coder_level 1] inductive Phase where
  | waiting | armed | flying | returned (receipt : Session.Receipt)

@[coder_level 1] structure Cursor where
  auth : PairAuthority.State
  n : Nat
  phase : Phase := .waiting

@[coder_level 1] inductive Event where
  | probe (x : Option Scope)
  | send (k : Tag) (transport : Bool)
  | rejected (k : Tag)
  | receive (k : Tag) (receipt : Session.Receipt)

@[coder_level 1] def observe (s : Cursor) (x : Option Scope) : Cursor :=
  {s with
    auth := {s.auth with observed := x :: s.auth.observed, sampled := true}
    phase := match s.phase with | .waiting => .armed | other => other}

-- transport includes successful control, delay and credential checks.
-- n counts all POSTs in this pair; base is fixed at logical dispatch.
@[coder_level 1] def room (base budget n : Nat) : Prop :=
  n = base ∨ base < n ∧ Retry.next .server (decide (n - base ≤ budget)) false false false false = .request

@[coder_level 1] theorem room_iff (base budget n : Nat) :
    room base budget n ↔ base ≤ n ∧ n ≤ base + budget := by
  unfold room
  by_cases h : n - base ≤ budget
  · rw [decide_eq_true h]
    have yes : Retry.next .server true false false false false = .request := rfl
    simp [yes]; omega
  · rw [decide_eq_false h]
    have no : Retry.next .server false false false false false ≠ .request := by decide
    simp [no]; omega

variable (r : Request) (base budget : Nat)

@[coder_level 1] inductive Step : Cursor → Event → Cursor → Prop where
  | probe (s x) : Step s (.probe x) (observe s x)
  | send {s} : s.phase = .armed → intact r.scope s.auth.observed = true → room base budget s.n →
      Step s (.send ⟨r,s.n+1⟩ true) {s with n := s.n+1, phase := .flying}
  | miss {s} : s.phase = .flying → Step s (.rejected ⟨r,s.n⟩) {s with phase := .waiting}
  | got {s} (u) : s.phase = .flying → Step s (.receive ⟨r,s.n⟩ u) {s with phase := .returned u}

@[coder_level 2] inductive Run : Cursor → List Event → Cursor → Prop where
  | nil {s} : Run s [] s
  | cons {s e t es u} : Step r base budget s e t → Run t es u → Run s (e :: es) u

@[coder_level 0] def sent : Event → Option Tag
  | .send k _ => some k
  | _ => none

@[coder_level 0] def sample : Event → Option PairAuthority.Event
  | .probe x => some (.sample x)
  | _ => none

variable {r base budget} {s t : Cursor} {es : List Event}

@[coder_level 1] theorem eligible (k : Tag) (ok : Bool) :
    (∃ u, Step r base budget s (.send k ok) u) ↔
    s.phase = .armed ∧ intact r.scope s.auth.observed = true ∧ room base budget s.n ∧
      k = ⟨r,s.n+1⟩ ∧ ok = true := by
  constructor
  · rintro ⟨_,h⟩; cases h with | send a b c => exact ⟨a,b,c,rfl,rfl⟩
  · rintro ⟨a,b,c,rfl,rfl⟩; exact ⟨_,.send a b c⟩

-- The actual launches, not successes or stamps, determine wire order.
@[coder_level 2] theorem order (h : Run r base budget s es t) :
    let ks := es.filterMap sent
    ks = (List.range' (s.n+1) ks.length).map (Tag.mk r) ∧ s.n + ks.length = t.n := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | @cons s e u es t hit _ ih =>
    obtain ⟨eq,count⟩ := ih
    cases hit with
    | send =>
      simp only [List.filterMap_cons,sent,List.length_cons,List.range'_succ,List.map_cons]
      exact ⟨congrArg _ eq,by simp only at count; omega⟩
    | probe | miss | got => exact ⟨eq,count⟩

variable (p : Bridge.Profile) (q : Plan)

@[coder_level 3] theorem project (h : Run r base budget s es t) :
    PairAuthority.Trace p q r.scope s.auth (es.filterMap sample) t.auth ∧
    t.auth.writer = s.auth.writer := by
  induction h with
  | nil => exact ⟨.nil,rfl⟩
  | cons hit _ ih =>
    cases hit with
    | probe => exact ⟨.cons (PairAuthority.Step.sample _ _) ih.1,ih.2⟩
    | send | miss | got => exact ih

-- Once a stale sample is recorded even a restored scope cannot retry.
include p q in
@[coder_level 3] theorem invalid (h : Run r base budget s es t) {x}
    (mem : x ∈ s.auth.observed) (bad : x ≠ some r.scope) :
    ∀ k ok u, ¬ Step r base budget t (.send k ok) u := by
  have seen := (PairAuthority.retained p q r.scope (project p q h).1).2 x mem
  intro k ok u hit
  exact bad ((PairAuthority.intact_iff ..).mp ((eligible ..).mp ⟨u,hit⟩).2.1 x seen)

-- Matching is required even for a late receipt. Arbitrarily many subsequent
-- observations cannot erase, replace or silently replay it.
@[coder_level 2] theorem retained (h : Run r base budget s es t) {u}
    (got : s.phase = .returned u) :
    t.phase = .returned u ∧ t.n = s.n ∧ es.filterMap sent = [] ∧
    ∀ e ∈ es, ∃ x, e = .probe x := by
  induction h with
  | nil => exact ⟨got,rfl,rfl,by simp⟩
  | cons hit _ ih =>
    cases hit with
    | probe =>
      obtain ⟨keep,n,none,tail⟩ := ih (by simp [observe,got])
      refine ⟨keep,n,none,?_⟩
      intro e he; rcases List.mem_cons.mp he with rfl|m
      · exact ⟨_,rfl⟩
      · exact tail e m
    | send a | miss a | got _ a => rw [got] at a; cases a

@[coder_level 0] def receipt : Event → Option (Tag × Session.Receipt)
  | .receive k u => some (k,u)
  | _ => none

@[coder_level 1] def debt (r : Request) (s : Cursor) : List (Tag × Session.Receipt) :=
  match s.phase with | .returned u => [(⟨r,s.n⟩,u)] | _ => []

@[coder_level 2] theorem conserve (h : Run r base budget s es t) :
    debt r s ++ es.filterMap receipt = debt r t := by
  induction h with
  | nil => simp
  | @cons s _ _ _ _ hit _ ih =>
    rw [← ih,List.filterMap_cons]
    cases hit with
    | probe x => cases ph : s.phase <;> simp [observe,ph,debt,receipt]
    | send a | miss a | got _ a => simp [debt,a,receipt]

-- Provenance at every physical send, including sends inside a retry loop.
-- The probe MUST be newer than the last rejection, even with identical data.
@[coder_level 2] theorem armed (h : Run r base budget s es t) (fresh : t.phase = .armed)
    (clean : intact r.scope t.auth.observed = true) :
    (es = [] ∧ s.phase = .armed) ∨ ∃ xs, es = xs ++ [.probe (some r.scope)] := by
  induction h with
  | nil => exact .inl ⟨rfl,fresh⟩
  | @cons s e v es t hit tail ih =>
    rcases ih fresh clean with ⟨rfl,arm⟩ | ⟨xs,rfl⟩
    · cases hit with
      | probe x =>
        -- The empty suffix ends at the state immediately after this probe.
        cases tail
        have same : x = some r.scope := (PairAuthority.intact_iff ..).mp clean x (by simp [observe])
        exact .inr ⟨[],by rw [same]; rfl⟩
      | send | miss | got => cases arm
    · exact .inr ⟨e :: xs,rfl⟩

@[coder_level 3] theorem authority {pre post k ok}
    (start : Reachable (PairAuthority.system p q r.scope) s.auth)
    (idle : s.phase = .waiting)
    (h : Run r base budget s (pre ++ .send k ok :: post) t) :
    (∃ xs, pre = xs ++ [.probe (some r.scope)]) ∧
    ∃ u, Run r base budget s pre u ∧ Reachable (PairAuthority.system p q r.scope) u.auth ∧
      u.n = s.n + (pre.filterMap sent).length ∧ u.auth.writer = s.auth.writer ∧
      PairAuthority.Enrolled p q r.scope ∧ Bridge.Owns p u.auth.writer.1 r.scope.lease ∧
      u.auth.writer.1.lock.evidence = some (r.scope.lease,r.scope.descriptor) ∧
      (∀ x ∈ u.auth.observed, x = some r.scope) ∧ room base budget u.n ∧
      k = ⟨r,u.n+1⟩ ∧ ok = true := by
  have cut : ∃ u v, Run r base budget s pre u ∧ Step r base budget u (.send k ok) v := by
    clear idle start
    induction pre generalizing s with
    | nil => cases h with | cons step _ => exact ⟨_,_,.nil,step⟩
    | cons e es ih =>
      cases h with
      | cons step rest =>
        obtain ⟨_,_,path,next⟩ := ih rest
        exact ⟨_,_,.cons step path,next⟩
  obtain ⟨u,v,path,step⟩ := cut
  obtain ⟨phase,clean,allowed⟩ := (eligible ..).mp ⟨v,step⟩
  obtain ⟨trace,writer⟩ := project p q path
  have valid := (PairAuthority.safe p q r.scope).reachable (trace.reachable start)
  have enrolled := valid.1
  have owns := (enter p q valid.2.1.1).2.2.1
  refine ⟨(armed path phase clean).resolve_left (by simp [idle]),u,path,trace.reachable start,
    (order path).2.symm,writer,enrolled,
    ?_,?_,(PairAuthority.intact_iff ..).mp clean,allowed⟩
  · rw [enrolled.2.1]; exact owns
  · rw [enrolled.2.1,enrolled.2.2.1]; exact owns.2.1

variable (a : Scope)

@[coder_level 1] def first : Request :=
  ⟨a,one p,Lifecycle.key (PairAuthority.life p q a .first),(prior p q).stamp⟩
@[coder_level 1] def second (l : Sigil.Ledger) : Request :=
  ⟨a,two p q,Lifecycle.key (PairAuthority.life p q a (.sent l)),(binding p q l).stamp⟩

-- The first winner is POST m+1. Its final sample list is threaded through
-- answer and delivery into the second flight; there is no clean reset.
@[coder_level 3] structure Pair (d : Refresh.State) (l : Sigil.Ledger) (budget m n : Nat)
    (us vs : Samples) (xs ys : List Event) : Prop where
  enrolled : PairAuthority.Enrolled p q a
  launch : Launch p q d
  left : Run (first p q a) 0 budget ⟨⟨(d,.first),[some a],false⟩,0,.waiting⟩ xs
    ⟨⟨(d,.first),us,true⟩,m+1,.returned q.text⟩
  progress : q.text.update = .progress
  delivery : PairAuthority.Step p q a ⟨(d,.paid),some a :: us,true⟩ (.act (deliver p q))
    ⟨(d,.sent l),some a :: us,false⟩
  right : Run (second p q a l) (m+1) budget ⟨⟨(d,.sent l),some a :: us,false⟩,m+1,.waiting⟩ ys
    ⟨⟨(d,.sent l),vs,true⟩,m+1+n+1,.returned q.turn.receipt⟩
  reserve : PairAuthority.Step p q a ⟨(d,.sent l),some a :: vs,true⟩ (.act (SecondWriter.reserve p q l))
    ⟨(d,.held l),some a :: vs,false⟩

variable {d : Refresh.State} {l : Sigil.Ledger} {m n : Nat} {us vs : Samples} {xs ys : List Event}

@[coder_level 2] theorem append {s t u xs ys} (h : PairAuthority.Trace p q a s xs t)
    (k : PairAuthority.Trace p q a t ys u) : PairAuthority.Trace p q a s (xs ++ ys) u := by
  induction h with
  | nil => exact k
  | cons e _ ih => exact .cons e (ih k)

@[coder_level 3] theorem joined (h : Pair p q a d l budget m n us vs xs ys) (peers : List Nat) :
    let start : PairAuthority.State := ⟨(d,.first),[some a],false⟩
    let held : PairAuthority.State := ⟨(d,.held l),some a :: vs,false⟩
    let acts := [.act (answer p q),.sample (some a),.act (deliver p q)]
    PairAuthority.Trace p q a start (xs.filterMap sample ++ acts ++ ys.filterMap sample ++
      [.sample (some a),.act (reserve p q l)]) held ∧
    Reachable (PairAuthority.system p q a) start ∧
    Reachable (PairAuthority.system p q a) ⟨(d,.sent l),some a :: us,false⟩ ∧
    Reachable (PairAuthority.system p q a) held ∧
    PairAuthority.Access p q a d (some a :: us) ∧ PairAuthority.Access p q a d (some a :: vs) ∧
    Bound p q d l ∧ (∀ u, Refresh.Trace p.fd p.cfg (Bridge.seed p) d (peers.map WriterStop.busy) u ↔ u = d) ∧
    (pending p q l).bill.calls = 1 ∧ (pending p q l).tickets.used.length = 2 := by
  intro start held acts
  have initial : Reachable (PairAuthority.system p q a) start :=
    .start ⟨h.enrolled,⟨h.launch,rfl⟩,rfl,rfl⟩
  have pay : PairAuthority.Step p q a ⟨(d,.first),us,true⟩ (.act (answer p q))
      ⟨(d,.paid),us,false⟩ := .act (.answer h.launch.2.1 h.progress)
        (by simp [PairAuthority.needs]) (by simp [PairAuthority.needs])
  have left := (project p q h.left).1
  have right := (project p q h.right).1
  have paid := Reachable.next (.next (left.reachable initial) pay) (PairAuthority.Step.sample _ (some a))
  have sentAt := Reachable.next paid h.delivery
  have returned := Reachable.next (right.reachable sentAt) (PairAuthority.Step.sample _ (some a))
  have endAt := Reachable.next returned h.reserve
  have one := (PairAuthority.safe p q a).dispatch paid h.delivery
  have two := (PairAuthority.safe p q a).dispatch returned h.reserve
  have writer := (PairAuthority.project p q a).reachable endAt
  obtain ⟨_,busy,_,calls,tickets,_⟩ := RetryPair.contend p q writer peers
  refine ⟨?_,initial,sentAt,endAt,one.2.1.2.1,two.2.1.2.1,bound p q writer,busy,calls,tickets⟩
  rw [List.append_assoc,List.append_assoc]
  exact append p q a left (.cons pay (.cons (PairAuthority.Step.sample _ _) (.cons h.delivery
    (append p q a right (.cons (PairAuthority.Step.sample _ _) (.cons h.reserve .nil))))))

@[coder_level 3] theorem identities (h : Pair p q a d l budget m n us vs xs ys) :
    let f := first p q a
    let g := second p q a l
    let k := m+1
    f.logical ≠ g.logical ∧ f.pursuit ≠ g.pursuit ∧ f.stamp ≠ g.stamp ∧
    (f.scope = g.scope ∧ f.scope.lease = q.key ∧
      f.logical = ⟨a.run,a.owner,0,1⟩ ∧ g.logical = ⟨a.run,a.owner,0,2⟩ ∧
      f.pursuit = ⟨a.owner,a.version,a.priorRun+1,1⟩ ∧
      g.pursuit = ⟨a.owner,a.version,a.priorRun+1,2⟩) ∧
    xs.filterMap sent = (List.range' 1 k).map (Tag.mk f) ∧
    ys.filterMap sent = (List.range' (k+1) (n+1)).map (Tag.mk g) ∧
    ((xs ++ ys).filterMap sent |>.map Tag.wire).Nodup ∧
    (xs ++ ys).filterMap receipt = [(⟨f,k⟩,q.text),(⟨g,k+n+1⟩,q.turn.receipt)] := by
  intro f g k
  obtain ⟨_,_,_,_,_,_,b,_⟩ := joined p q a h []
  obtain ⟨x,c⟩ := order h.left
  obtain ⟨y,e⟩ := order h.right
  have cx : (xs.filterMap sent).length = k := by simpa [k] using c
  have cy : (ys.filterMap sent).length = n+1 := by
    change m+1 + (ys.filterMap sent).length = m+1+n+1 at e; omega
  rw [cx] at x
  rw [cy] at y
  obtain ⟨_,lease,_,_,owner,run,_⟩ := h.enrolled
  refine ⟨b.distinct,fun eq => ?_,Ne.symm b.fresh,⟨rfl,lease,?_,?_,rfl,rfl⟩,x,y,?_,?_⟩
  · have bad : 1 = (2 : Nat) := congrArg Lifecycle.Key.turn eq
    contradiction
  · rw [run,owner]; rfl
  · rw [run,owner]; rfl
  · have wire : ((xs ++ ys).filterMap sent |>.map Tag.wire) = List.range' 1 (k + (n+1)) := by
      rw [List.filterMap_append,x,y,List.map_append,List.map_map,List.map_map]
      simp [Function.comp_def,k]
      rw [Nat.add_comm (m+1) 1,List.range'_append_1]
    rw [wire]; exact List.nodup_range'
  · have one : xs.filterMap receipt = [(⟨f,k⟩,q.text)] := conserve h.left
    have two : ys.filterMap receipt = [(⟨g,k+n+1⟩,q.turn.receipt)] := conserve h.right
    rw [List.filterMap_append,one,two]; rfl

-- Identify the successful physical producers of the debits, even when the
-- scope goes missing after the reservation. No inference of zero provider
-- spend for the rejected sends and no tool execution licensed by this step.
@[coder_level 3] theorem posting (h : Pair p q a d l budget m n us vs xs ys) :
    let begin : VisitReplay.Sample := {state := Session.initial p.cfg}
    let paid := Admission.settle p.cfg true begin m false q.text
    let done := Admission.settle p.cfg true (Admission.reminder paid) n true q.turn.receipt
    let stale : PairAuthority.State := ⟨(d,.held l),none :: some a :: vs,true⟩
    Reachable (PairAuthority.system p q a) stale ∧
    PairAuthority.Step p q a stale (.act (settle p q l)) ⟨(d,.done l),stale.observed,false⟩ ∧
    Posted p q d l ∧ paid.state = middle p q ∧ done.state = final p q l ∧
    Admission.Synced p.cfg done ∧
    ((xs ++ ys).filterMap receipt).map (fun v => v.1.wire) = [paid.billed,done.billed] ∧
    ((xs ++ ys).filterMap receipt).map (fun v => v.1.request.stamp) =
      (front p q (.done l)).2.map Lineage.Entry.stamp := by
  intro begin paid done stale
  have held := (joined p q a h []).2.2.2.1
  have loss : Reachable (PairAuthority.system p q a) stale := .next held (.sample _ none)
  obtain ⟨hit,posted,_⟩ := PairAuthority.debt p q a loss
  have mid : paid.state = middle p q := by
    have eq := first_replay p q h.launch true
    unfold seedTrace at eq
    rw [(enter p q h.launch).2.2.2.2.1] at eq
    exact congrArg Session.Trace.state eq
  have grant : Session.ticket p.cfg (middle p q) = some l :=
    ((PairAuthority.safe p q a).reachable held).2.1.2.2.2.1.2
  have sync : Admission.Synced p.cfg paid := (Admission.preserve (graph := true)
    (Admission.start _ p.admissible) h.launch.2.2 m false q.text).1
  have go : Admission.grant p.cfg true (Admission.reminder paid).state = some l := by
    rw [(Admission.saved sync).2,mid]; exact grant
  obtain ⟨_,_,_,_,_,_,_,win⟩ := identities p q a h
  refine ⟨loss,hit,posted,mid,?_,(Admission.preserve (Admission.saved sync).1 go n true _).1,?_,?_⟩
  · change (Session.advance p.cfg true {state := paid.state} q.turn.receipt).state = _
    rw [mid]; simp [Session.advance,grant,Session.step,Session.dispatched,Session.fresh,final,pending]
  · rw [win]; simp [done,paid,begin,Admission.settle,Admission.sent,Admission.reminder]
  · rw [win]; rfl

-- Alternatives at the same in-flight POST. A miss allows a new probe,
-- never reuse of the old one. A late success remains an unreserved debt.
@[coder_level 3] theorem boundary (x : Option Scope) (bad : x ≠ some a)
    (start : Reachable (PairAuthority.system p q a) ⟨(d,.sent l),us,false⟩)
    (clean : intact a us = true) (u : Session.Receipt) :
    let r := second p q a l
    let s : Cursor := ⟨⟨(d,.sent l),us,false⟩,base,.waiting⟩
    let fly := {observe s (some a) with n := base+1, phase := .flying}
    let miss := {fly with phase := .waiting}
    let restored := observe (observe miss x) (some a)
    let late := observe fly x
    let k := Tag.mk r (base+1)
    Run r base 1 s [.probe (some a),.send k true] fly ∧
    Step r base 1 fly (.rejected k) miss ∧
    (∀ j b t, ¬ Step r base 1 miss (.send j b) t) ∧
    (∃ t, Step r base 1 (observe miss (some a)) (.send ⟨r,base+2⟩ true) t) ∧
    Run r base 1 miss [.probe x,.probe (some a)] restored ∧
    Reachable (PairAuthority.system p q a) restored.auth ∧
    (∀ es t, Run r base 1 restored es t → ∀ j b w, ¬ Step r base 1 t (.send j b) w) ∧
    Run r base 1 fly [.probe x,.receive k u] {late with phase := .returned u} ∧
    Reachable (PairAuthority.system p q a) late.auth ∧
    (∀ j, (∃ t, Step r base 1 late (.receive j u) t) ↔ j = k) ∧
    (∀ es t, PairAuthority.Trace p q a late.auth es t → PairAuthority.needs t.writer.2 = true →
      ∀ e w, ¬ PairAuthority.Step p q a t (.act e) w) := by
  intro r s fly miss restored late k
  have yes : intact a (some a :: us) = true := by simp [intact] at clean ⊢; exact clean
  have observed : Reachable (PairAuthority.system p q a) late.auth :=
    .next (.next start (.sample _ (some a))) (.sample _ x)
  refine ⟨.cons (.probe _ _) (.cons (.send rfl yes (.inl rfl)) .nil),.miss rfl,?_,?_,
    .cons (.probe _ _) (.cons (.probe _ _) .nil),.next observed (.sample _ (some a)),?_,
    .cons (.probe _ _) (.cons (.got _ rfl) .nil),observed,?_,?_⟩
  · intro j b t hit; cases ((eligible ..).mp ⟨t,hit⟩).1
  · have again : intact a (some a :: some a :: us) = true := by simp [intact] at clean ⊢; exact clean
    have fuel : room base 1 (base+1) := (room_iff ..).mpr (by omega)
    exact ⟨_,.send rfl again fuel⟩
  · intro es t run
    exact invalid p q run (x := x) (by simp [restored,observe]) bad
  · intro j; constructor
    · rintro ⟨t,hit⟩; cases hit; rfl
    · rintro rfl; exact ⟨_,.got _ rfl⟩
  · intro es t run newWork e
    exact (PairAuthority.invalidated p q a run (by simp [late,observe]) bad newWork e).2

-- Productive control: a rejected POST followed by a success on EACH
-- logical request. Both budgets reset; the global ordinal does not.
@[coder_level 2] theorem twice (r : Request) (b : Nat) (w : SecondWriter.Node)
    (u : Session.Receipt) (ok : intact r.scope us = true) :
    ∃ es, Run r b 1 ⟨⟨w,us,false⟩,b,.waiting⟩ es
      ⟨⟨w,some r.scope :: some r.scope :: us,true⟩,b+2,.returned u⟩ := by
  have a : intact r.scope (some r.scope :: us) = true := by simp [intact] at ok ⊢; exact ok
  have c : intact r.scope (some r.scope :: some r.scope :: us) = true := by
    simp [intact] at ok ⊢; exact ok
  have fuel : room b 1 (b+1) := (room_iff ..).mpr (by omega)
  exact ⟨_,.cons (.probe _ _) (.cons (.send rfl a (.inl rfl)) (.cons (.miss rfl)
    (.cons (.probe _ _) (.cons (.send rfl c fuel) (.cons (.got u rfl) .nil)))))⟩

open PairAuthority.Controls (profile plan registered) in
@[coder_level 4] theorem witness :
    let l : Sigil.Ledger := ⟨1,[Mixed.second,Mixed.first]⟩
    ∃ d us vs xs ys, Pair profile plan registered d l 1 1 1 us vs xs ys ∧
      ((xs ++ ys).filterMap receipt).map (fun v => (v.1.wire,v.1.request.stamp)) = [(2,70),(4,71)] ∧
      Posted profile plan d l := by
  intro l
  obtain ⟨d,start⟩ := acquire profile plan rfl rfl
  let a := registered
  let left := [some a,some a,some a]
  let right := some a :: some a :: some a :: left
  obtain ⟨xs,x⟩ := twice (first profile plan a) 0 (d,.first) plan.text (us := [some a]) (by decide)
  obtain ⟨ys,y⟩ := twice (second profile plan a l) 2 (d,.sent l) plan.turn.receipt
    (us := some a :: left) (by decide)
  have host : Turns.Delivered profile.cfg (middle profile plan) plan.turn :=
    Turns.enabled Mixed.cfg Mixed.progress 173 Mixed.finalReply rfl
  have h : Pair profile plan a d l 1 1 1 left right xs ys :=
    ⟨PairAuthority.Controls.eligible,start,x,rfl,.act (.deliver start.2.1 host rfl)
      (fun _ => by decide) (fun _ => rfl),y,.act (.reserve start.2.1 rfl) (fun _ => by decide) (fun _ => rfl)⟩
  refine ⟨d,left,right,xs,ys,h,?_,(posting _ _ _ h).2.2.1⟩
  obtain ⟨_,_,_,_,_,_,_,win⟩ := identities _ _ _ h
  rw [win]; rfl

end Coder.System.AttemptScope
