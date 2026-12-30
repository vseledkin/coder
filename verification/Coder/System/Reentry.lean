import Coder.System.Handles
import Coder.System.Sample

/-! A callback consumes the finalized delivery slot. Challenge it with any
sequence of private handle operations *before another turn begins*. This
is stronger than the checked interpreter, which exits on an invalid call;
it does not assert arbitrary graphs can invoke the adapter. -/
namespace Coder.System.Reentry
open Session Handles Sample PendingInputs

@[coder_level 1] inductive Try where
  | finalize (turn view : Value)
  | deliver (s : State) (owner : Value)
  | ask (turn view : Value) (model grant : Bool)

@[coder_level 1] def apply (c : Config) (h : Host) : Try → Option Host
  | .finalize t v => finishView h t v
  | .deliver s a => let (u,result) := queue c s h a
                    if result = .invalid then none else some u
  | .ask t v m g => (send h t v m g).map Prod.fst

@[coder_invariant, coder_level 2] def Spent (h : Host) :=
  h.active = none ∧ h.pendingView = none ∧ h.delivery = none

@[coder_level 2] theorem dead (c : Config) {h} (spent : Spent h) (x : Try) :
    apply c h x = none := by
  obtain ⟨free,sealed,taken⟩ := spent
  cases x with
  | ask => simp [apply,send,live,free]
  | deliver s a => cases a <;> simp [apply,queue,sealed,taken]
  | finalize t v => cases t <;> cases v <;> simp [apply,finishView,sealed]

-- Use raw queue even on invalid attempts: e.g. bad index consumes a
-- token; bad variant does not. Never roll back the host to retry.
@[coder_level 1] def attempt (c : Config) (h : Host) : Try → Host
  | .deliver s a => (queue c s h a).1
  | x => (apply c h x).getD h

@[coder_level 2] theorem suffix (c : Config) {h} (spent : Spent h) (xs : List Try) :
    xs.foldl (attempt c) h = h ∧
    ∀ x, apply c (xs.foldl (attempt c) h) x = none := by
  have loop : ∀ x, attempt c h x = h := by
    intro x
    have no := dead c spent x
    obtain ⟨_,sealed,taken⟩ := spent
    cases x with
    | deliver s a =>
      cases a <;> simp [attempt,queue,sealed,taken]
      cases h; simp_all
    | _ => simp [attempt,no]
  have same : xs.foldl (attempt c) h = h := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons,loop,ih]
  rw [same]; exact ⟨rfl,dead c spent⟩

@[coder_level 2] theorem consume (c : Config) (s : State) {h : Host} (free : h.active = none)
    (sealed : h.pendingView = none) (index : Nat) :
    Spent (queue c s h (.session index)).1 := by
  simp only [queue,sealed,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
  split <;> try exact ⟨free,rfl,rfl⟩
  split <;> try exact ⟨free,rfl,rfl⟩
  cases callback c s <;> exact ⟨free,rfl,rfl⟩

@[coder_level 3] theorem single (c : Config) {s p : State} {id : Sigil.Visit}
    (live : Reachable (machine c) s) (sent : step c s (.send id) = some p)
    (signals : List Input) (r : Receipt) (inbox : Inbox) (es : List Change) :
    let i := s.bill.calls
    let f := expected c.limit i
    let u := posted c (latched p signals) r
    let t := sampled (es.foldl Sample.apply inbox) u
    let q := queue c t {f.host with pendingView := none} f.obj.value
    let bill := Accounting.record s.bill r.call
    let xs := es.foldl (update (visible inbox)) (contents inbox)
    let go := q.2 = .delivered
    close c t f = some q ∧ Spent q.1 ∧
    (go ↔ (Goal.settle p.goal r.amount r.update).status = .active ∧
      0 < p.tickets.left ∧ signals = [] ∧ xs = [] ∧
      Spending.policy c.cap (Accounting.publish bill.priced (bill.cost + bill.extra)) = .allow) ∧
    (go ↔ (nativeTicket c t).isSome = true) ∧
    (go → resume c t f = some (expected c.limit (i+1))) ∧
    (∀ events phase, Execution (Delivery.host c ⟨t,i⟩) Delivery.records .pending events phase →
      (.ask,.sent) ∈ events → go ∧ events = Delivery.success c ⟨t,i⟩ ∧
        events.count (.ask,.sent) = 1 ∧ ∃ l, ticket c t = some l ∧ fresh c t ∉ t.tickets.used ∧
          l.left + 1 = t.tickets.left ∧ (dispatched t l).view = none ∧
          ∀ other, step c (dispatched t l) (.send other) = none) := by
  intro i f u t q bill xs go
  let a := es.foldl Sample.apply inbox
  obtain ⟨_,out,_,ledger,native,enable⟩ := after_reply c live sent signals r inbox es i
  have ready : Delivery.Settled c ⟨t,i⟩ := (settled c (out.settled i) a).1
  have align : t.bill.calls = i + 1 := by rw [ledger]; rfl
  obtain ⟨_,closed,_,sig,test,_,_,result,_⟩ := Handles.decision (f := f) ⟨ready,align,rfl⟩
  have yes : go ↔ (ticket c t).isSome = true := result.trans test
  have cb := Sample.callback c (out.settled i) a
  refine ⟨closed,consume c t (h := {f.host with pendingView := none}) rfl rfl 0,
    yes.trans (cb.1.symm.trans enable),by rw [← native]; exact yes,?_,?_⟩
  · intro ok
    have hit := sig.mp (result.mp ok)
    exact next_frame ready align (by rw [hit]; rfl)
  · intro events phase path ask
    obtain ⟨order,rest⟩ := cb.2 events phase path ask
    exact ⟨yes.mpr (cb.1.mp ⟨events,phase,path,ask⟩),order,rest⟩

-- Stress the private operations even though a VM error exits the run.
-- The first frame has both a legal continuation and enough room for it.
open Handles.Demo in
@[coder_level 4] theorem challenges (xs : List Try) :
    let f := expected 3 0
    let h := {f.host with pendingView := none}
    let wrong := attempt cfg h (.deliver s1 (.session 17))
    let badTag := attempt cfg h (.deliver s1 (.turn 1))
    let good := attempt cfg h (.deliver s1 (.session 0))
    let denied := attempt cfg h (.deliver {s1 with cancelled := true} (.session 0))
    execute cfg reply [] = some f ∧ Delivery.Settled cfg ⟨s1,0⟩ ∧
    finishView f.host f.turn.value f.context.value = some h ∧
    apply cfg h (.ask f.turn.value f.context.value true true) = none ∧
    apply cfg badTag (.deliver s1 (.session 0)) = some good ∧
    resume cfg s1 f = some (expected 3 1) ∧
    (queue cfg {s1 with cancelled := true} h (.session 0)).2 = .fault ∧
    ∀ u ∈ [wrong,good,denied], ∀ x, apply cfg (xs.foldl (attempt cfg) u) x = none := by
  intro f h wrong badTag good denied
  refine ⟨positive.1,positive.2.2.1,rfl,rfl,rfl,checks.2.1,rfl,?_⟩
  intro u mem
  apply (suffix cfg _ xs).2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩

end Coder.System.Reentry
