import Coder.System.Proofs

/-! Executable projection of a submitted, tool-free goal. Native admission
uses the host predicate, not the graph edge. Their equivalence requires a
real producer guarantee: the previous receipt belongs to this session. -/
namespace Coder.System.Session
open Sigil

variable (c : Config)

def nativeTicket (s : State) : Option Ledger :=
  if s.pending then none else
  if SigilGoal.allowed s.goal (gate c s) then
    claim s.tickets ⟨[fresh c s], fun _ => none⟩ ⟨fresh c s, []⟩
  else none

theorem native_agrees {s : State} (reach : Reachable (machine c) s) :
    ticket c s = nativeTicket c s := by
  have joined := ((safe c).reachable reach).2.2
  by_cases idle : s.pending = true
  · simp [ticket,nativeTicket,idle]
  by_cases first : s.bill.calls = 0
  · simp [ticket,nativeTicket,idle,first]
  have owner : (gate c s).finalized = some (gate c s).owner := by
    simp [gate,joined.2.2.1,idle,first]
  have signal : SigilGoal.signal s.goal (gate c s) = SigilGoal.allowed s.goal (gate c s) := by
    simp [SigilGoal.signal,SigilQueue.delivery,owner]
  simp only [nativeTicket,ticket,idle,first,↓reduceIte,SigilGoal.ask,signal]
  cases SigilGoal.allowed s.goal (gate c s) with
  | true => rfl
  | false => cases h : s.tickets.left <;> simp [claim,h,ready]

theorem blocked (s : State) (h : s.pending = true ∨ s.queued = true ∨ s.cancelled = true ∨
    s.goal.status ≠ .active ∨ c.limit ≤ s.bill.calls ∨ Spending.policy c.cap (spent s) ≠ .allow) :
    ticket c s = none := by
  cases ht : ticket c s with
  | none => rfl
  | some l =>
    obtain ⟨_,_,idle,_,active,room,queue,cancel,allow⟩ := (ticket_spec c s l ht).1
    simp [idle,queue,cancel,active,room,allow,Nat.not_le_of_gt] at h

@[coder_level 2] theorem no_duplicate_post {s t : State} {id : Visit} {r : Receipt}
    (post : step c s (.post id r) = some t) (other : Visit) (extra : Receipt) :
    step c t (.post other extra) = none := by
  simp [step] at post
  simp [step,← post.2,posted]

theorem settle_after_cancel (s : State) (waiting : s.pending = true) (r : Receipt) :
    let stop := {s with cancelled := true}
    let done := posted c stop r
    step c stop (.post (fresh c s) r) = some done ∧
    done.bill.calls = s.bill.calls + 1 ∧ ticket c done = none := by
  exact ⟨by simp [step,waiting,fresh],rfl,blocked c _ (.inr (.inr (.inl rfl)))⟩

-- The tool count and journal codes are observable, not internal visit IDs.
-- 10 = user, 20 = usage, 30 = continuation, 40 = successful graph exit.
@[coder_level 1] structure Trace where
  state : State
  offers : List Nat := []
  journal : List Nat := [10]

def advance (graph : Bool) (trace : Trace) (r : Receipt) : Trace :=
  let s := trace.state
  let grant := if graph then ticket c s else nativeTicket c s
  match grant with
  | none => trace
  | some l =>
    let pending := dispatched s l
    match step c pending (.post (fresh c s) r) with
    | none => trace
    | some done =>
      let tools := SigilGoal.offer (s.goal.status == .active) false
      ⟨done,trace.offers ++ [tools.length],trace.journal ++
        (if s.bill.calls = 0 then [] else [30]) ++ [20]⟩

@[coder_level 2] theorem advance_reachable (graph : Bool) (t : Trace) (r : Receipt)
    (reach : Reachable (machine c) t.state) : Reachable (machine c) (advance c graph t r).state := by
  have eq : (if graph then ticket c t.state else nativeTicket c t.state) = ticket c t.state := by
    rw [native_agrees c reach]; simp
  unfold advance
  dsimp only
  rw [eq]
  cases ht : ticket c t.state with
  | none => exact reach
  | some l =>
    have sent : (machine c).step t.state (.send (fresh c t.state)) (dispatched t.state l) := by
      simp [machine,step,ht]
    simp only
    split
    · exact reach
    · rename_i done post
      exact .next (.next reach sent) (show (machine c).step _ (.post (fresh c t.state) r) done from post)

@[coder_level 3] theorem engines_agree (t : Trace) (rs : List Receipt) (reach : Reachable (machine c) t.state) :
    rs.foldl (advance c true) t = rs.foldl (advance c false) t := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rs ih =>
    have same : advance c true t r = advance c false t r := by
      simp [advance,native_agrees c reach]
    rw [List.foldl_cons,List.foldl_cons,same]
    exact ih _ (advance_reachable c false t r reach)

@[coder_level 0] def measured (u : Goal.Update) : Receipt :=
  {counts := some ⟨100,80,5,0⟩, output := some 7, charge := none, update := u}

@[coder_level 0] def fixture (budget : Nat) : Config := ⟨17,42,8,some budget,64,none⟩

-- The owner and run are checked even when two sessions use the same serial.
@[coder_level 1] theorem foreign_post (s : State) (id : Visit) (r : Receipt)
    (foreign : id.run ≠ c.run ∨ id.frame ≠ c.owner) : step c s (.post id r) = none := by
  have diff : id ≠ fresh c s := by intro h; simp [h,fresh,key] at foreign
  simp [step,diff]

@[coder_level 2] theorem protected_floor (s : State) (r : Receipt) :
    s.bill.cost + s.bill.extra + max (r.charge.getD 0) (r.quote.getD 0) ≤
      (posted c s r).bill.cost + (posted c s r).bill.extra :=
  Accounting.quote_floor s.bill r.call

@[coder_level 2] theorem spending_preserved (s : State) (r : Receipt) :
    s.bill.cost + s.bill.extra + r.charge.getD 0 ≤
      (posted c s r).bill.cost + (posted c s r).bill.extra := by
  have floor := protected_floor c s r
  omega

-- Even with room in the goal budget, the pre-send gate must protect the
-- full provider quote. Unknown prior spending also fails closed under a cap.
theorem quote_blocks {s t : State} {id : Visit} {r : Receipt} {limit q : Nat}
    (reach : Reachable (machine c) s) (hit : step c s (.post id r) = some t)
    (cap : c.cap = some limit) (reported : r.quote = some q)
    (exhausted : limit ≤ s.bill.cost + s.bill.extra + q) :
    ticket c t = none ∧ nativeTicket c t = none := by
  have next : Reachable (machine c) t := .next reach (show (machine c).step s (.post id r) t from hit)
  rw [← native_agrees c next, and_self]
  simp [step] at hit
  rw [← hit.2]
  apply blocked
  right; right; right; right; right
  intro allow
  have floor := protected_floor c s r
  rw [reported] at floor
  obtain ⟨total,price,lt⟩ := (Spending.allowed_iff _ _).mp allow limit cap
  unfold spent Accounting.publish at price
  split at price <;> simp [Option.mem_def] at price
  simp only [Option.getD_some] at floor
  omega

-- Witnesses for a real submission, two available continuations, and a
-- refusal at exact token equality. Both are reachable, not fabricated gates.
@[coder_level 4] theorem witnesses :
    (∃ s, Reachable (machine (fixture 100)) s ∧ s.bill.calls = 2 ∧
       s.goal.used = 54 ∧ (ticket (fixture 100) s).isSome = true) ∧
    (∃ s, Reachable (machine (fixture 54)) s ∧ s.bill.calls = 2 ∧
       s.goal.status = .budgetLimited ∧ (ticket (fixture 54) s).isSome = false) := by
  let twice := fun n =>
    let cfg := fixture n
    advance cfg true (advance cfg true {state := initial cfg} (measured .progress)) (measured .progress)
  have live (n : Nat) (h : 0 < n) : Reachable (machine (fixture n)) (twice n).state := by
    apply advance_reachable
    apply advance_reachable
    exact .start ⟨rfl,by simp [Admissible,fixture,Option.mem_def,h]⟩
  exact ⟨⟨_,live 100 (by decide),rfl,rfl,rfl⟩, ⟨_,live 54 (by decide),rfl,rfl,rfl⟩⟩

@[coder_level 4] def row (graph : Bool) (budget : Nat) : List Nat :=
  let cfg := fixture budget
  let t := [measured .progress, measured .progress, measured .complete].foldl
    (advance cfg graph) {state := initial cfg}
  let g := t.state.goal
  [graph.toNat,budget,t.offers.length,t.state.bill.calls,g.used,(g.status == .complete).toNat,
    (g.status == .budgetLimited).toNat] ++ t.offers ++ t.journal ++ (if graph then [40] else [])

end Coder.System.Session

@[coder_level 4] def Coder.systemGoalHistory := [false,true].flatMap fun graph =>
  [100,54,27].map (System.Session.row graph)
