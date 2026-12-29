import Coder.System.Reentry

/-! One final text Answer of the reviewed borrowed Full graph, through
at most its next successful SendAttempt. No retry, repair, tail or tool
branch. The posted sample is frozen. PC order belongs to this graph;
raw handles alone do not enforce it. Errors halt, never rewind. -/
namespace Coder.System.HandlePath
open Session Handles

-- Only successful milestones in the list. A terminal reason and actual
-- post-host live in the endpoint, not in a synthetic successful callback.
@[coder_level 0] inductive Mark where
  | finish (turn view : Value)
  | reminder (obj : Value)
  | beginTurn (turn : Value)
  | prepared (view : Value)
  | ask (attempt : Value) (id : Sigil.Visit)
  deriving DecidableEq

@[coder_level 0] inductive Stop where
  | abandon | badView | queue (why : Result) | beginFailed | noSend
  deriving DecidableEq

@[coder_level 1] inductive Node where
  | final (h : Host)
  | sealed (h : Host)
  | delivered (h : Host) (obj : Value)
  | begun (h : Host) (t : Value)
  | prepared (h : Host) (t v : Value)
  | sent (h : Host) (attempt : Value) (session : Option State)
  | halt (h : Host) (why : Stop)

@[coder_level 0] def liveHost : Node → Option Host
  | .final h | .sealed h | .delivered h _ | .begun h _ | .prepared h _ _ => some h
  | _ => none

variable (c : Config) (s : State)

-- Fixed graph inputs for begin/prepare/ask flow from the previous result.
-- Wrong seal/queue arguments are allowed as challenges, not injected graph ports.
@[coder_level 3] inductive Step : Node → List Mark → Node → Prop where
  | finish {h t v u} : finishView h t v = some u →
      Step (.final h) [.finish t v] (.sealed u)
  | badView {h t v} : finishView h t v = none → Step (.final h) [] (.halt h .badView)
  | deliver {h o u} : queue c s h o = (u,.delivered) →
      Step (.sealed h) [.reminder o] (.delivered u o)
  | deny {h o u z} : queue c s h o = (u,z) → z ≠ .delivered →
      Step (.sealed h) [] (.halt u (.queue z))
  | beginTurn {h o u t} : Handles.beginTurn h o c.limit c.limit = (u,.ready t) →
      Step (.delivered h o) [.beginTurn t] (.begun u t)
  | failed {h o u z} : Handles.beginTurn h o c.limit c.limit = (u,z) →
      (∀ t, z ≠ .ready t) → Step (.delivered h o) [] (.halt u .beginFailed)
  | prepare {h t u v} : Handles.prepare h t = some (u,v) →
      Step (.begun h t) [.prepared v] (.prepared u t v)
  -- No successful ticket test as a premise. Keep a failed logical join
  -- representable here, then exclude it by induction from the producer.
  | ask {h t v u a} : send h t v true true = some (u,a) →
      Step (.prepared h t v) [.ask a (fresh c s)] (.sent u a (step c s (.send (fresh c s))))
  | refused {h t v m g} : send h t v m g = none → Step (.prepared h t v) [] (.halt h .noSend)
  | abandon {x h} : liveHost x = some h → Step x [] (.halt h .abandon)

@[coder_level 2] inductive Run : Node → List Mark → Node → Prop where
  | nil {x} : Run x [] x
  | cons {x es y fs z} : Step c s x es y → Run y fs z → Run x (es ++ fs) z

variable {c s} {i : Nat} {x y z : Node} {es fs : List Mark}

@[coder_level 2] theorem terminal (closed : liveHost x = none) (path : Run c s x es y) :
    es = [] ∧ y = x := by
  cases path with
  | nil => exact ⟨rfl,rfl⟩
  | cons hit _ => cases hit <;> simp_all [liveHost]

@[coder_level 2] theorem splice (a : Run c s x es y) (b : Run c s y fs z) :
    Run c s x (es ++ fs) z := by
  induction a with
  | nil => exact b
  | cons hit _ ih => rw [List.append_assoc]; exact .cons hit (ih b)

-- A cut in any admitted history leaves exactly the state used by its suffix.
-- A zero-mark terminal operation can lie in the suffix of the final cut.
@[coder_level 2] theorem cut (path : Run c s x (es ++ fs) z) :
    ∃ y, Run c s x es y ∧ Run c s y fs z := by
  generalize eq : es ++ fs = log at path
  induction path generalizing es with
  | nil => simp at eq; obtain ⟨rfl,rfl⟩ := eq; exact ⟨_,.nil,.nil⟩
  | @cons a ms b ns u hit tail ih =>
    have size : ms = [] ∨ ∃ e, ms = [e] := by cases hit <;> simp
    rcases size with rfl | ⟨e,rfl⟩
    · obtain ⟨_,l,r⟩ := ih eq
      exact ⟨_,.cons hit l,r⟩
    cases es with
    | nil => simp only [List.nil_append] at eq; subst fs; exact ⟨_,.nil,.cons hit tail⟩
    | cons m es =>
      simp only [List.cons_append,List.nil_append,List.cons.injEq] at eq
      obtain ⟨rfl,rest⟩ := eq
      obtain ⟨_,l,r⟩ := ih rest
      exact ⟨_,.cons hit l,r⟩

@[coder_level 1] def script (c : Config) (s : State) (i : Nat) : List Mark :=
  let f := expected c.limit i
  let g := expected c.limit (i+1)
  [.finish f.turn.value f.context.value,.reminder f.obj.value,.beginTurn g.turn.value,
   .prepared g.context.value,.ask g.ask.value (fresh c s)]

@[coder_level 0] def beforeSend (limit j : Nat) := {pending limit j with calls := j}

-- Indexed by the actual cut, not by a newly initialized host. The halt
-- disjunct drops shape but does not replace the post-host of the step.
@[coder_invariant, coder_level 3] def Fits (c : Config) (s : State) (i : Nat) (x : Node) (es : List Mark) :=
  let f := expected c.limit i
  let g := expected c.limit (i+1)
  let all := script c s i
  let room := i+1 < c.limit ∧ (ticket c s).isSome = true
  match x with
  | .final h => es = [] ∧ h = f.host
  | .sealed h => es = all.take 1 ∧ h = {f.host with pendingView := none}
  | .delivered h o => es = all.take 2 ∧ h = idle (i+1) c.limit ∧ o = f.obj.value ∧ room ∧
      SigilGoal.allowed s.goal (gate c s) = true
  | .begun h t => es = all.take 3 ∧ h = {beforeSend c.limit (i+1) with views := i+1} ∧
      t = g.turn.value ∧ room
  | .prepared h t v => es = all.take 4 ∧ h = beforeSend c.limit (i+1) ∧
      t = g.turn.value ∧ v = g.context.value ∧ room
  | .sent h a u => es = all ∧ h = pending c.limit (i+1) ∧ a = g.ask.value ∧
      ∃ l, ticket c s = some l ∧ u = some (dispatched s l)
  | .halt .. => ∃ n, n < 5 ∧ es = all.take n

@[coder_level 3] theorem partial_cut (ok : Fits c s i x es) (live : liveHost x ≠ none) :
    ∃ n, n < 5 ∧ es = (script c s i).take n := by
  cases x with
  | final => exact ⟨0,by decide,ok.1⟩
  | sealed => exact ⟨1,by decide,ok.1⟩
  | delivered => exact ⟨2,by decide,ok.1⟩
  | begun => exact ⟨3,by decide,ok.1⟩
  | prepared => exact ⟨4,by decide,ok.1⟩
  | sent | halt => exact False.elim (live rfl)

@[coder_level 3] theorem preserve (aligned : Aligned c s i (expected c.limit i))
    (ok : Fits c s i x es) (hit : Step c s x fs y) : Fits c s i y (es ++ fs) := by
  cases hit with
  | @finish h t v u eq =>
    obtain ⟨rfl,rfl⟩ := ok
    obtain ⟨rfl,rfl⟩ := (seal_iff c.limit i t v).mp (by rw [eq]; rfl)
    exact ⟨rfl,Option.some.inj (eq.symm.trans (decision aligned).1)⟩
  | @deliver h o u eq =>
    obtain ⟨rfl,rfl⟩ := ok
    have obj : o = .session 0 := by
      cases o with
      | session k =>
        by_cases h : k = 0
        · rw [h]
        · rw [(wrong_object c s i k h).1] at eq; cases eq
      | _ => cases eq
    subst o
    have closeEq := (decision aligned).2.1
    rw [show (expected c.limit i).obj.value = .session 0 from rfl,eq] at closeEq
    have go := (decision aligned).2.2.2.2.2.2.2.1.mp (congrArg Prod.snd eq)
    obtain ⟨_,_,_,_,active,room,idle,free,cost⟩ := (decision aligned).2.2.2.2.2.2.1.mp go
    have yes : SigilGoal.allowed s.goal (gate c s) = true := by
      simp [SigilGoal.allowed,gate,active,room,idle,free,cost]
    rw [aligned.calls] at room
    exact ⟨rfl,(Prod.mk.inj (Option.some.inj (closeEq.symm.trans go))).1,rfl,⟨room,(decision aligned).2.2.2.2.1.mp go⟩,yes⟩
  | beginTurn eq =>
    obtain ⟨rfl,rfl,rfl,room,_⟩ := ok
    obtain ⟨rfl,t⟩ := Prod.mk.inj (eq.symm.trans (ports _ _ _ room.1).1)
    cases Begin.ready.inj t; exact ⟨rfl,rfl,rfl,room⟩
  | prepare eq =>
    obtain ⟨rfl,rfl,rfl,room⟩ := ok
    obtain ⟨h,v⟩ := Prod.mk.inj (Option.some.inj (eq.symm.trans (ports _ _ c.limit room.1).2.1))
    cases v; exact ⟨rfl,h,rfl,rfl,room⟩
  | ask eq =>
    obtain ⟨rfl,rfl,rfl,rfl,room⟩ := ok
    obtain ⟨h,a⟩ := Prod.mk.inj (Option.some.inj (eq.symm.trans (ports _ _ c.limit room.1).2.2.1))
    obtain ⟨l,grant⟩ := Option.isSome_iff_exists.mp room.2
    cases a; exact ⟨rfl,h,rfl,l,grant,by simp [step,grant]⟩
  | badView | deny | failed | refused => rw [List.append_nil]; exact partial_cut ok (by simp [liveHost])
  | abandon h => rw [List.append_nil]; exact partial_cut ok (by rw [h]; simp)

@[coder_level 3] theorem history (aligned : Aligned c s i (expected c.limit i))
    (ok : Fits c s i x es) (path : Run c s x fs y) : Fits c s i y (es ++ fs) := by
  induction path generalizing es with
  | nil => simpa
  | cons hit _ ih => rw [← List.append_assoc]; exact ih (preserve aligned ok hit)

@[coder_level 0] def phase : Node → Delivery.Phase
  | .final _ => .pending
  | .sealed _ => .ready
  | .delivered .. => .delivered
  | .begun .. | .prepared .. => .begun
  | _ => .stopped

-- The logical view label is the prefix length, not the private generation.
-- Only the successful milestone projection; denials stay explicit in Node.
@[coder_level 0] def emit (c : Config) (i : Nat) : Mark → Option Delivery.Event
  | .finish .. => some (.finish (i+1) i,.sealed)
  | .reminder _ => some (.deliver c.owner,.reminder)
  | .beginTurn _ => some (.beginTurn,.began)
  | .prepared _ => none
  | .ask .. => some (.ask,.sent)

@[coder_level 3] theorem project (aligned : Aligned c s i (expected c.limit i))
    (ok : Fits c s i x es) (path : Run c s x fs y) :
    ∃ u, Execution (Delivery.host c ⟨s,i⟩) Delivery.records (phase x) (fs.filterMap (emit c i)) u := by
  induction path generalizing es with
  | nil => exact ⟨_,.nil⟩
  | @cons x ms y ns z hit tail ih =>
    have next := preserve aligned ok hit
    obtain ⟨u,rest⟩ := ih next
    rw [List.filterMap_append]
    cases hit with
    | finish => exact ⟨u,Execution.cons (m := Delivery.host c ⟨s,i⟩) (observe := Delivery.records) (e := (.finish (i+1) i,.sealed))
        ⟨by simp [phase],by simp [Delivery.applyAction,phase,aligned.calls]⟩ rest⟩
    | deliver =>
      obtain ⟨_,_,_,room,go⟩ := next
      have room := room.1
      rw [← aligned.calls] at room
      exact ⟨u,Execution.cons (m := Delivery.host c ⟨s,i⟩) (observe := Delivery.records) (e := (.deliver c.owner,.reminder))
        ⟨by simp [phase],by simp [Delivery.applyAction,phase,go,Nat.not_le_of_gt room]⟩ rest⟩
    | beginTurn => exact ⟨u,Execution.cons (m := Delivery.host c ⟨s,i⟩) (observe := Delivery.records) (e := (.beginTurn,.began)) ⟨by simp [phase],rfl⟩ rest⟩
    | prepare => exact ⟨u,rest⟩
    | ask => exact ⟨u,Execution.cons (m := Delivery.host c ⟨s,i⟩) (observe := Delivery.records) (e := (.ask,.sent)) ⟨by simp [phase],rfl⟩ rest⟩
    | badView | deny | failed | refused | abandon =>
      rw [(terminal rfl tail).1]; exact ⟨_,.nil⟩

@[coder_level 3] theorem cases_cut (ok : Fits c s i x es) :
    (∃ n, n < 5 ∧ es = (script c s i).take n) ∨
    (es = script c s i ∧ ∃ l, ticket c s = some l ∧
      x = .sent (pending c.limit (i+1)) (expected c.limit (i+1)).ask.value (some (dispatched s l))) := by
  cases x with
  | halt => exact .inl ok
  | sent => obtain ⟨rfl,rfl,rfl,l,grant,rfl⟩ := ok; exact .inr ⟨rfl,l,grant,rfl⟩
  | _ => exact .inl (partial_cut ok (by simp [liveHost]))

-- All prefixes, not just a trace assumed to reach the next ask. A private
-- send carries the actual pending successor; the receipt is not assumed.
@[coder_level 3] theorem single {f : Frame} (aligned : Aligned c s i f)
    (path : Run c s (.final f.host) es x) :
    let xs := es.filterMap (emit c i)
    let k := fresh c s
    es <+: script c s i ∧
    (xs.map Prod.snd).count .reminder ≤ 1 ∧ xs.count (.ask,.sent) ≤ 1 ∧
    ((.ask,.sent) ∈ xs → es = script c s i ∧ xs = Delivery.success c ⟨s,i⟩ ∧
      Permit c s (.send k) ∧ k ∉ s.tickets.used ∧
      ∃ l, ticket c s = some l ∧ l.left + 1 = s.tickets.left ∧ l.used = k :: s.tickets.used ∧
        step c s (.send k) = some (dispatched s l) ∧
        x = .sent (pending c.limit (i+1)) (expected c.limit (i+1)).ask.value (some (dispatched s l)) ∧
        publish (pending c.limit (i+1)) f.answer.value = false ∧
        (∀ j, step c (dispatched s l) (.send j) = none) ∧
        ∀ r, step c (dispatched s l) (.post k r) = some (posted c (dispatched s l) r)) := by
  intro xs k
  obtain ⟨ready,align,rfl⟩ := aligned
  have a : Aligned c s i (expected c.limit i) := ⟨ready,align,rfl⟩
  have init : Fits c s i (.final (expected c.limit i).host) [] := ⟨rfl,rfl⟩
  have exactCut := cases_cut (history a init path)
  obtain ⟨u,run⟩ := project a init path
  have once := (Delivery.ordered c _ ready run).2.1
  have pre : es <+: script c s i := by
    rcases exactCut with ⟨n,_,eq⟩|⟨eq,_⟩
    · rw [show es = _ from eq]; exact List.take_prefix ..
    · rw [show es = _ from eq]; exact List.prefix_refl _
  refine ⟨pre,once,?_,?_⟩
  · by_cases send : (.ask,.sent) ∈ xs
    · have order : xs = Delivery.success c ⟨s,i⟩ := Delivery.ordered_send c _ ready run send
      rw [order]; exact Nat.le_refl 1
    · simp [List.count_eq_zero_of_not_mem send]
  · intro send
    have order : xs = Delivery.success c ⟨s,i⟩ := Delivery.ordered_send c _ ready run send
    rcases exactCut with ⟨n,lt,eq⟩|⟨eq,l,grant,endpoint⟩
    · have small : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
      change es = _ at eq
      unfold xs at send; rw [eq] at send
      rcases small with rfl|rfl|rfl|rfl|rfl <;> simp [script,emit] at send
    · obtain ⟨permit,fresh,used,keys⟩ := ticket_spec c s l grant
      refine ⟨eq,order,permit,fresh,l,grant,used,keys,?_,endpoint,?_,?_,?_⟩
      · simp [step,k,grant]
      · simp [publish,pending,expected]
      · intro j; simp [step,ticket,dispatched]
      · intro r
        have bound := (Delivery.ordered c _ ready run).1
        change xs.length + Delivery.remaining u ≤ 4 at bound
        rw [order] at bound
        have stopped : u = .stopped := by cases u <;> simp [Delivery.success,Delivery.remaining] at bound ⊢
        subst u
        have delivered : Turns.Delivered c s ⟨i,xs,r⟩ := ⟨run,send⟩
        obtain ⟨_,_,b,other,_,_,post,_⟩ := Turns.admitted c s _ ready delivered
        cases Option.some.inj (other.symm.trans grant); exact post

-- At the actual cut BEFORE send, the gate, ticket and grant-positive
-- private successor already exist. No future receipt or send is required.
@[coder_level 3] theorem preflight {f : Frame} {h t v} (a : Aligned c s i f)
    (path : Run c s (.final f.host) es (.prepared h t v)) :
    es = (script c s i).take 4 ∧ h = beforeSend c.limit (i+1) ∧
    t = (expected c.limit (i+1)).turn.value ∧ v = (expected c.limit (i+1)).context.value ∧
    Permit c s (.send (fresh c s)) ∧
    ∃ l, ticket c s = some l ∧ Step c s (.prepared h t v)
      [.ask (expected c.limit (i+1)).ask.value (fresh c s)]
      (.sent (pending c.limit (i+1)) (expected c.limit (i+1)).ask.value (some (dispatched s l))) := by
  have init : Fits c s i (.final f.host) [] := ⟨rfl,by rw [a.frame]⟩
  have ok := history (show Aligned c s i (expected c.limit i) from ⟨a.settled,a.calls,rfl⟩) init path
  obtain ⟨eq,rfl,rfl,rfl,room,go⟩ := ok
  obtain ⟨l,grant⟩ := Option.isSome_iff_exists.mp go
  have next : step c s (.send (fresh c s)) = some (dispatched s l) := by simp [step,grant]
  refine ⟨eq,rfl,rfl,rfl,(ticket_spec c s l grant).1,l,grant,?_⟩
  rw [← next]; exact .ask (ports c.limit (i+1) c.limit room).2.2.1

-- Construct the actual private path, not a query on a fresh Delivery window.
@[coder_level 3] theorem possible {f : Frame} (aligned : Aligned c s i f) (l : Sigil.Ledger) :
    Run c s (.final f.host) (script c s i)
      (.sent (pending c.limit (i+1)) (expected c.limit (i+1)).ask.value (some (dispatched s l))) ↔
      ticket c s = some l := by
  obtain ⟨ready,calls,rfl⟩ := aligned
  have a : Aligned c s i (expected c.limit i) := ⟨ready,calls,rfl⟩
  constructor
  · intro run
    obtain ⟨_,_,_,k,grant,eq⟩ := history a (x := .final (expected c.limit i).host) (es := []) ⟨rfl,rfl⟩ run
    have same : l = k := congrArg State.tickets (Option.some.inj eq)
    rw [same]; exact grant
  · intro grant
    have room := (ticket_spec c s _ grant).1.2.2.2.2.2.1
    rw [calls] at room
    obtain ⟨sealHit,closeHit,_,_,test,_⟩ := decision a
    have raw := Option.some.inj (closeHit.symm.trans (test.mpr (Option.isSome_iff_exists.mpr ⟨l,grant⟩)))
    obtain ⟨beginHit,prepHit,sendHit,_⟩ := ports c.limit (i+1) c.limit room
    have next : step c s (.send (fresh c s)) = some (dispatched s l) := by simp [step,grant]
    rw [← next]
    exact .cons (.finish sealHit) (.cons (.deliver raw) (.cons (.beginTurn beginHit)
      (.cons (.prepare prepHit) (.cons (.ask sendHit) .nil))))

-- A normal denial or callback fault retains the real post-queue host.
-- Reentry.suffix is a separate raw-operation challenge, not a VM restart.
@[coder_level 3] theorem slot {f : Frame} (a : Aligned c s i f) (stress : List Reentry.Try) :
    let h := {f.host with pendingView := none}
    let q := queue c s h f.obj.value
    (∀ t v, finishView h t v = none) ∧ Reentry.Spent q.1 ∧
    stress.foldl (Reentry.attempt c) q.1 = q.1 ∧
    (∀ op, Reentry.apply c (stress.foldl (Reentry.attempt c) q.1) op = none) ∧
    (q.2 ≠ .delivered ↔ ticket c s = none) ∧
    (ticket c s = none → Run c s (.final f.host) [.finish f.turn.value f.context.value]
      (.halt q.1 (.queue q.2)) ∧ ∀ es y, Run c s (.halt q.1 (.queue q.2)) es y → es = []) := by
  intro h q
  obtain ⟨hit,_,_,_,test,_,_,go,_⟩ := decision a
  have spent : Reentry.Spent q.1 := by
    rw [show q = queue c s h (.session 0) by unfold q; rw [a.frame]; rfl]
    exact Reentry.consume c s (by simp [h,a.frame,expected]) rfl 0
  have off : q.2 ≠ .delivered ↔ ticket c s = none := by
    rw [ne_eq,go.trans test]; cases ticket c s <;> simp
  exact ⟨(once hit).2,spent,(Reentry.suffix c spent stress).1,(Reentry.suffix c spent stress).2,
    off,fun no => ⟨.cons (.finish hit) (.cons (.deny (o := f.obj.value) rfl (off.mpr no)) .nil),
      fun _ _ k => (terminal rfl k).1⟩⟩

@[coder_level 2] theorem abandon {h : Host} (path : Run c s x es y) (live : liveHost y = some h) :
    Run c s x es (.halt h .abandon) ∧
    (∀ fs z, Run c s (.halt h .abandon) fs z → fs = [] ∧ z = .halt h .abandon) := by
  have stop : Run c s y [] (.halt h .abandon) := .cons (.abandon live) .nil
  exact ⟨by simpa using splice path stop,fun _ _ => terminal rfl⟩

-- Even if an entire replay would succeed from a copied initial frame,
-- it cannot be appended to any nonempty milestone prefix of this answer.
@[coder_level 3] theorem no_reset {f : Frame} (a : Aligned c s i f)
    (path : Run c s (.final f.host) es x) (used : es ≠ []) :
    ∀ y, ¬ Run c s x (script c s i) y := by
  intro y reset
  have bound := (single a (splice path reset)).1.length_le
  rw [List.length_append] at bound
  have pos := List.length_pos_iff.mpr used
  omega

-- Specialize directly to a producer cut; the new inbox can inhibit the
-- next request, even where the clean producer path would continue.
@[coder_level 4] theorem produced {r : Receipt} {us ws : List Turns.Round} {log : List VisitBridge.Entry}
    (range : VisitFuel.Range c) (ok : Admissible c) (cap : ∀ m ∈ c.cap, 0 < m)
    (_plain : r.update = .progress)
    (path : VisitBridge.Path c (VisitBridge.first c r) 0 19 (us ++ ws) log) (q : Sample.Inbox) :
    let s := Sample.sampled q (us.foldl (Turns.next c) (VisitBridge.first c r))
    let i := us.length
    ∃ f, execute c r us = some f ∧ Aligned c s i f ∧
      (∀ es x, Run c s (.final f.host) es x → es <+: script c s i) ∧
      (∀ l, Run c s (.final f.host) (script c s i)
        (.sent (pending c.limit (i+1)) (expected c.limit (i+1)).ask.value (some (dispatched s l))) ↔
        ticket c s = some l) := by
  intro s i
  obtain ⟨hit,a⟩ := Handles.produced range ok cap path
  obtain ⟨ready,_,bill,_⟩ := Sample.settled c a.settled q
  have new : Aligned c s i (expected c.limit i) := ⟨ready,by unfold s; rw [bill]; exact a.calls,rfl⟩
  exact ⟨_,hit,new,fun _ _ run => (single new run).1,possible new⟩

namespace Controls
open Handles.Demo

-- Two independently valid invocations cannot be concatenated. The
-- abandoned prefix still has an eligible logical session, not a live PC.
@[coder_level 4] theorem reset :
    let f := expected 3 0
    let g := expected 3 1
    let start := Node.final f.host
    let saved := Node.delivered (idle 1 3) f.obj.value
    let halt := Node.halt (idle 1 3) .abandon
    let l : Sigil.Ledger := ⟨1,[key cfg 2,key cfg 1]⟩
    let whole := script cfg s1 0
    execute cfg reply [] = some f ∧ ticket cfg s1 = some l ∧
    Run cfg s1 start whole (.sent (pending 3 1) g.ask.value (some (dispatched s1 l))) ∧
    Run cfg s1 start (whole.take 2) saved ∧ Run cfg s1 start (whole.take 2) halt ∧
    (∀ z, ¬ Run cfg s1 saved whole z) ∧ (∀ z, ¬ Run cfg s1 halt (whole.drop 2) z) ∧
    (∀ z, ¬ Run cfg s1 start (whole ++ whole) z) ∧
    (∀ z, ¬ Run cfg s1 start (whole.take 4 ++ [.ask f.ask.value (key cfg 2)]) z) := by
  intro f g start saved halt l whole
  have a : Aligned cfg s1 0 f := ⟨positive.2.2.1,rfl,rfl⟩
  have done := (possible a l).mpr rfl
  have cut : Run cfg s1 start (whole.take 2) saved :=
    .cons (.finish (decision a).1) (.cons (Step.deliver (o := f.obj.value) rfl) .nil)
  obtain ⟨stop,no⟩ := abandon (h := idle 1 3) cut rfl
  refine ⟨positive.1,rfl,done,cut,stop,no_reset a cut (by decide),?_,?_,?_⟩
  · intro z k; have bad := (no _ _ k).1; contradiction
  · intro z k; have bad := (single a k).1.length_le; revert bad; decide
  · intro z k
    have pre := (single a k).1
    have eq := pre.eq_of_length (by rfl)
    exact (by decide : whole.take 4 ++ [.ask f.ask.value (key cfg 2)] ≠ whole) eq

-- Wrong variant retains the token, wrong index consumes it. Both halt.
-- A fault at DeliverNext is not a clean queue.done.
@[coder_level 4] theorem errors :
    let f := expected 3 0
    let h := {f.host with pendingView := none}
    let lost := {h with delivery := none}
    let a := Node.final f.host
    let marks := [Mark.finish f.turn.value f.context.value]
    Run cfg s1 a marks (.halt lost (.queue .invalid)) ∧
    Run cfg s1 a marks (.halt h (.queue .invalid)) ∧
    h.delivery ≠ lost.delivery ∧
    Run cfg {s1 with queued := true} a marks (.halt lost (.queue .skip)) ∧
    Run cfg {s1 with cancelled := true} a marks (.halt lost (.queue .fault)) ∧
    (queue cfg s1 h f.obj.value).2 = .delivered ∧
    ∀ es y, Run cfg s1 (.halt h (.queue .invalid)) es y → es = [] := by
  intro f h lost a marks
  have sealHit : finishView f.host f.turn.value f.context.value = some h := rfl
  exact ⟨.cons (.finish sealHit) (.cons (.deny (o := .session 17) rfl (by decide)) .nil),
    .cons (.finish sealHit) (.cons (.deny (o := .turn 1) rfl (by decide)) .nil),by decide,
    .cons (.finish sealHit) (.cons (.deny (o := f.obj.value) rfl (by decide)) .nil),
    .cons (.finish sealHit) (.cons (.deny (o := f.obj.value) rfl (by decide)) .nil),rfl,
    fun _ _ run => (terminal rfl run).1⟩

end Controls
end Coder.System.HandlePath
