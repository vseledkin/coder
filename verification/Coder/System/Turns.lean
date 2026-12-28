import Coder.System.Delivery
import Coder.System.GoalMeter

/-! Composing repeated Full continuation windows. Input is sampled before
continuation; this makes no atomicity claim about a physical HTTP send. -/
namespace Coder.System.Turns
open Session
variable (c : Config)

@[coder_level 2] theorem callback (w : Delivery.Window) {p q xs}
    (start : Reachable (Delivery.host c w) p)
    (run : Execution (Delivery.host c w) Delivery.records p xs q)
    (send : (.ask,.sent) ∈ xs) :
    ∃ a b, Reachable (Delivery.host c w) a ∧ (Delivery.host c w).step a (.ask,.sent) b := by
  induction run with
  | nil => contradiction
  | @cons a e b ys z hit _ ih =>
    simp only [Delivery.records,List.singleton_append,List.mem_cons] at send
    rcases send with rfl | inside
    · exact ⟨_,_,start,hit⟩
    · exact ih (.next start hit) inside

@[coder_level 1] structure Round where
  view : Nat
  events : List Delivery.Event
  receipt : Receipt

@[coder_level 2] def Delivered (s : State) (r : Round) : Prop :=
  Execution (Delivery.host c ⟨s,r.view⟩) Delivery.records .pending r.events .stopped ∧
  (.ask,.sent) ∈ r.events

-- The only input is a host execution and its response. Derive, rather
-- than assume, the ticket and the two authorized session transitions.
theorem admitted (s : State) (r : Round) (settled : Delivery.Settled c ⟨s,r.view⟩)
    (host : Delivered c s r) :
    r.events = Delivery.success c ⟨s,r.view⟩ ∧ Permit c s (.send (fresh c s)) ∧
    ∃ l, ticket c s = some l ∧ (dispatched s l).bill = s.bill ∧
      step c s (.send (fresh c s)) = some (dispatched s l) ∧
      step c (dispatched s l) (.post (fresh c s) r.receipt) = some (posted c (dispatched s l) r.receipt) ∧
      Delivery.Settled c ⟨posted c (dispatched s l) r.receipt,r.view + 1⟩ := by
  obtain ⟨_,_,reach,hit⟩ := callback c _ (.start rfl) host.1 host.2
  obtain ⟨permit,next,send,live⟩ := Delivery.send_authorized c _ settled reach hit
  obtain ⟨_,l,grant,rfl⟩ := sent c send
  have post : step c (dispatched s l) (.post (fresh c s) r.receipt) =
      some (posted c (dispatched s l) r.receipt) := by simp [step,dispatched,fresh]
  exact ⟨Delivery.ordered_send c _ settled host.1 host.2,permit,l,grant,rfl,send,post,
    Delivery.from_post c live post _⟩

-- Thread the actual state and the next generation through every window.
-- The view generation advances independently of the run-local call count.
@[coder_level 2] def next (s : State) (r : Round) := (advance c true {state := s} r.receipt).state

@[coder_invariant] inductive Chain : State → Nat → List Round → Prop
  | nil {s v} : Chain s v []
  | cons {s v r rs} : r.view = v → Delivered c s r →
      Chain (next c s r) (v+1) rs → Chain s v (r :: rs)

theorem history (s : State) (v : Nat) (rs : List Round)
    (start : Delivery.Settled c ⟨s,v⟩) (run : Chain c s v rs) :
    let t := rs.foldl (next c) s
    Delivery.Settled c ⟨t,v + rs.length⟩ ∧ Balanced t ∧
    t.bill.calls = s.bill.calls + rs.length ∧ t.tickets.left + rs.length = s.tickets.left ∧
    t.bill = (rs.map fun r => r.receipt.call).foldl Accounting.record s.bill ∧
    t.goal.used = s.goal.used + (rs.map fun r => r.receipt.amount.getD 0).sum ∧
    rs.map Round.view = List.range' v rs.length := by
  induction run with
  | nil => simpa using And.intro start (balanced c start.1)
  | @cons s v r rs hv host _ ih =>
    subst v
    obtain ⟨_,permit,l,grant,_,_,post,ready⟩ := admitted c s r start host
    have eq : next c s r = posted c (dispatched s l) r.receipt := by
      simp [next,advance,grant,post]
    obtain ⟨_,fuel,_⟩ := (ticket_spec c s l grant).2
    have active : s.goal.status = .active := permit.2.2.2.2.1
    have debit : (next c s r).goal.used = s.goal.used + r.receipt.amount.getD 0 := by
      simp [eq,posted,Goal.settle,dispatched,active]
    have ledger : (next c s r).bill = Accounting.record s.bill r.receipt.call := by rw [eq]; rfl
    have count : (next c s r).bill.calls = s.bill.calls + 1 := by rw [ledger]; rfl
    have left : (next c s r).tickets.left + 1 = s.tickets.left := by rw [eq]; exact fuel
    obtain ⟨settled,tokens,calls,tickets,bill,used,views⟩ := ih (by rw [eq]; exact ready)
    simp only [List.foldl_cons,List.length_cons,List.map_cons,List.sum_cons,List.range'_succ]
    exact ⟨settled,tokens,by omega,by omega,by rw [bill,ledger],by omega,by rw [views]⟩

theorem denied (s : State) (v : Nat) (r : Round) (settled : Delivery.Settled c ⟨s,v⟩)
    (stop : s.goal.status ≠ .active ∨ s.cancelled = true ∨ s.queued = true ∨
      c.limit ≤ s.bill.calls ∨ Spending.policy c.cap (spent s) ≠ .allow) :
    ¬ Delivered c s r := by
  intro host
  obtain ⟨_,_,l,grant,_⟩ := admitted c s r settled host
  have none := blocked c s (by grind)
  simp [none] at grant

-- Every enabled window has an actual successful trace, not just a necessary condition.
@[coder_level 2] theorem enabled (s : State) (v : Nat) (r : Receipt)
    (ok : SigilGoal.allowed s.goal (gate c s) = true) :
    Delivered c s ⟨v,Delivery.success c ⟨s,v⟩,r⟩ := by
  have room : s.bill.calls < c.limit := by
    simp [SigilGoal.allowed,gate] at ok
    exact of_decide_eq_true ok.1.1.1.2
  let w : Delivery.Window := ⟨s,v⟩
  have cons {p t q : Delivery.Phase} {e : Delivery.Event} {xs : List Delivery.Event}
      (hit : (Delivery.host c w).step p e t)
      (tail : Execution (Delivery.host c w) Delivery.records t xs q) :
      Execution (Delivery.host c w) Delivery.records p (e :: xs) q := .cons hit tail
  refine ⟨?_,by simp [Delivery.success]⟩
  change Execution (Delivery.host c w) Delivery.records .pending
    [(.finish s.bill.calls v,.sealed),(.deliver c.owner,.reminder),(.beginTurn,.began),(.ask,.sent)] .stopped
  refine cons (t := .ready) ⟨by decide,by simp [w,Delivery.applyAction]⟩ ?_
  refine cons (t := .delivered) ⟨by decide,by simp [w,Delivery.applyAction,ok,Nat.not_le_of_gt room]⟩ ?_
  refine cons (t := .begun) ⟨by decide,rfl⟩ ?_
  exact cons (t := .stopped) ⟨by decide,rfl⟩ .nil

-- Relate the host chain to the replay used by both controllers. In the
-- no-shell profile every successful continuation appends only the reminder
-- and usage, never a second user submission or a larger tool surface.
theorem replay (t : Trace) (v : Nat) (rs : List Round)
    (start : Delivery.Settled c ⟨t.state,v⟩) (run : Chain c t.state v rs) (graph : Bool) :
    (rs.map Round.receipt).foldl (advance c graph) t =
      ⟨rs.foldl (next c) t.state, t.offers ++ rs.map (fun _ => 2),
        t.journal ++ rs.flatMap (fun _ => [30,20])⟩ := by
  suffices goal : (rs.map Round.receipt).foldl (advance c true) t =
      ⟨rs.foldl (next c) t.state, t.offers ++ rs.map (fun _ => 2),
        t.journal ++ rs.flatMap (fun _ => [30,20])⟩ by
    cases graph
    · rw [← engines_agree c _ _ start.1]; exact goal
    · exact goal
  obtain ⟨s,offers,journal⟩ := t
  change Chain c s v rs at run
  induction run generalizing offers journal with
  | nil => simp
  | @cons s v r rs hv host _ ih =>
    subst v
    obtain ⟨_,permit,l,grant,_,_,post,ready⟩ := admitted c s r start host
    have eq : next c s r = posted c (dispatched s l) r.receipt := by simp [next,advance,grant,post]
    have active : s.goal.status = .active := permit.2.2.2.2.1
    have prior : s.bill.calls ≠ 0 := Nat.ne_of_gt start.2.2
    have one : advance c true ⟨s,offers,journal⟩ r.receipt =
        ⟨next c s r,offers ++ [2],journal ++ [30,20]⟩ := by
      simp [advance,grant,post,eq,prior,active,SigilGoal.offer]
    simp only [List.map_cons,List.foldl_cons,one]
    rw [ih _ _ (by rw [eq]; exact ready)]
    simp

-- A delivered prefix is itself a chain. The suffix cannot reuse an earlier
-- window: both the required view generation and the call count advance.
@[coder_level 2] theorem split (s : State) (v : Nat) (xs ys : List Round) (run : Chain c s v (xs ++ ys)) :
    Chain c s v xs ∧ Chain c (xs.foldl (next c) s) (v + xs.length) ys := by
  induction xs generalizing s v with
  | nil => exact ⟨.nil,run⟩
  | cons x xs ih =>
    cases run with
    | cons view host tail =>
      obtain ⟨first,last⟩ := ih _ _ tail
      exact ⟨.cons view host first,by simpa [Nat.add_assoc,Nat.add_comm 1] using last⟩

theorem fresh_finish (s : State) (v : Nat) (xs : List Round) (r : Round) (ys : List Round)
    (start : Delivery.Settled c ⟨s,v⟩) (run : Chain c s v (xs ++ r :: ys)) :
    r.events = [(.finish (s.bill.calls + xs.length) (v + xs.length),.sealed),
      (.deliver c.owner,.reminder),(.beginTurn,.began),(.ask,.sent)] := by
  obtain ⟨first,last⟩ := split c s v xs (r :: ys) run
  obtain ⟨settled,_,calls,_⟩ := history c s v xs start first
  cases last with
  | cons view host _ =>
    have order := (admitted c _ r (by rw [view]; exact settled) host).1
    simpa [Delivery.success,view,calls] using order

set_option maxHeartbeats 800000 in
@[coder_level 4] theorem witnesses :
    let cfg := fixture 100
    let s := (advance cfg true {state := initial cfg} (measured .progress)).state
    let a := Round.mk 17 (Delivery.success cfg ⟨s,17⟩) (measured .progress)
    let b := Round.mk 18 (Delivery.success cfg ⟨next cfg s a,18⟩) (measured .complete)
    let t := next cfg (next cfg s a) b
    Delivery.Settled cfg ⟨s,17⟩ ∧ Chain cfg s 17 [a,b] ∧ t.goal.used = 81 ∧
    t.goal.status = .complete ∧ ∀ r, ¬ Delivered cfg t r := by
  intro cfg s a b t
  have init : Reachable (machine cfg) (initial cfg) :=
    .start ⟨rfl,by simp [cfg,fixture,Admissible,Option.mem_def]⟩
  have start : Delivery.Settled cfg ⟨s,17⟩ :=
    ⟨advance_reachable cfg true {state := initial cfg} (measured .progress) init,rfl,Nat.succ_pos _⟩
  have first : Delivered cfg s a := enabled cfg s 17 _ rfl
  have second : Delivered cfg (next cfg s a) b := enabled cfg _ 18 _ rfl
  have chain : Chain cfg s 17 [a,b] := .cons rfl first (.cons rfl second .nil)
  have done := (history cfg s 17 [a,b] start chain).1
  exact ⟨start,chain,rfl,rfl,fun r => denied cfg t 19 r done (.inl (show Goal.Status.complete ≠ .active by decide))⟩

end Coder.System.Turns
