import Coder.System.Turns

/-! Bounded work for one foreground session. A send reserves one post;
the last outstanding reply must still have fuel even with no tickets left.
A rejected attempt below stays observable but has no Session transition. -/
namespace Coder.System.Progress
open Session

@[coder_level 0] def fuel (s : State) := 2 * s.tickets.left + s.pending.toNat

@[coder_level 0] def productive : Event → Bool
  | .send _ | .post .. => true
  | .enqueue | .cancel => false

variable (c : Config)

theorem conservation {s : State} (reach : Reachable (machine c) s) :
    fuel s + 2 * s.bill.calls + s.pending.toNat = 2 * c.limit := by
  obtain ⟨_,⟨_,total⟩,_,used,_⟩ := (safe c).reachable reach
  unfold fuel; omega

@[coder_level 2] theorem decrease {s t : State} {e : Event} (hit : step c s e = some t) :
    fuel t + (productive e).toNat = fuel s := by
  cases e with
  | send id =>
    obtain ⟨_,l,grant,rfl⟩ := sent c hit
    obtain ⟨⟨_,_,idle,_⟩,_,left,_⟩ := ticket_spec c s l grant
    simp [fuel,productive,dispatched,idle]; omega
  | post id r =>
    simp [step] at hit
    rw [← hit.2]; simp [fuel,productive,posted,hit.1.1]
  | _ => simp [step] at hit; subst t; rfl

-- Any finite execution, including prefixes that start or end pending.
@[coder_level 2] theorem bounded {s t : State} {es : List Event} (reach : Reachable (machine c) s)
    (run : Execution (machine c) (fun e => [e]) s es t) :
    fuel t + es.countP productive = fuel s ∧ es.countP productive ≤ 2 * c.limit := by
  have total := conservation c reach
  suffices eq : fuel t + es.countP productive = fuel s from ⟨eq,by omega⟩
  clear reach total
  induction run with
  | nil => simp
  | @cons x e y xs z hit _ ih =>
    have one := decrease c (s := x) (t := y) (e := e) hit
    cases h : productive e <;> simp [h] at one ⊢ <;> omega

-- Totalize only for schedules of attempts: failure is not a successful
-- send/post. Measure work from the event and the observed success bit.
@[coder_level 1] def attempt (s : State) (e : Event) := (step c s e).getD s

@[coder_level 1] def count (s : State) : List Event → Nat
  | [] => 0
  | e :: es => ((step c s e).isSome && productive e).toNat + count (attempt c s e) es

@[coder_level 2] theorem attempts {s : State} (reach : Reachable (machine c) s) (es : List Event) :
    fuel (es.foldl (attempt c) s) + count c s es = fuel s ∧ count c s es ≤ 2 * c.limit := by
  have total := conservation c reach
  suffices eq : fuel (es.foldl (attempt c) s) + count c s es = fuel s from ⟨eq,by omega⟩
  clear reach total
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have tail := ih (s := attempt c s e)
    rw [List.foldl_cons,count]
    cases hit : step c s e with
    | none => simpa [attempt,hit] using tail
    | some t =>
      have one := decrease c hit
      simp [attempt,hit] at tail ⊢
      omega

-- The auxiliary rank also charges each latch's first change. Once a
-- schedule levels off, even input can only repeat an already true bit.
@[coder_level 0] def rank (s : State) := fuel s + (!s.queued).toNat + (!s.cancelled).toNat

@[coder_level 0] def Repeat (s : State) : Event → Prop
  | .enqueue => s.queued = true
  | .cancel => s.cancelled = true
  | _ => False

@[coder_level 2] theorem classify (s : State) (e : Event) :
    rank (attempt c s e) < rank s ∨
    (attempt c s e = s ∧ (step c s e = none ∨ Repeat s e)) := by
  unfold attempt
  cases hit : step c s e with
  | none => exact .inr ⟨rfl,.inl rfl⟩
  | some t =>
    have one := decrease c hit
    cases e with
    | send id =>
      obtain ⟨_,_,_,rfl⟩ := sent c hit
      simp only [rank,Option.getD_some]
      exact .inl (Nat.add_lt_add_right (Nat.add_lt_add_right (Nat.le_of_eq one) _) _)
    | post id r =>
      simp [step] at hit
      rw [← hit.2] at one ⊢
      simp only [rank,Option.getD_some]
      exact .inl (Nat.add_lt_add_right (Nat.add_lt_add_right (Nat.le_of_eq one) _) _)
    | enqueue =>
      simp [step] at hit; subst t
      cases h : s.queued <;> simp [Repeat,rank,fuel,h]
      rw [← h]
    | cancel =>
      simp [step] at hit; subst t
      cases h : s.cancelled <;> simp [Repeat,rank,fuel,h]
      rw [← h]

-- Start at any reachable prefix. Rejected attempts can occur arbitrarily
-- often and are not silently counted as transitions of Session.machine.
@[coder_level 2] structure Schedule where
  state : Nat → State
  event : Nat → Event
  start : Reachable (machine c) (state 0)
  follows : ∀ n, state (n+1) = attempt c (state n) (event n)

@[coder_level 2] theorem reachable (a : Schedule c) (n : Nat) : Reachable (machine c) (a.state n) := by
  induction n with
  | zero => exact a.start
  | succ n ih =>
    rw [a.follows,attempt]
    cases h : step c (a.state n) (a.event n) with
    | none => exact ih
    | some t => exact .next ih (show (machine c).step _ (a.event n) t from h)

@[coder_level 0] private theorem minimum (f : Nat → Nat) : ∃ n, ∀ k, f n ≤ f k := by
  suffices ∀ d i, f i = d → ∃ n, ∀ k, f n ≤ f k from this _ 0 rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i eq
    by_cases less : ∃ j, f j < d
    · obtain ⟨j,h⟩ := less; exact ih _ h j rfl
    · exact ⟨i,fun k => by rw [eq]; exact Nat.le_of_not_gt fun h => less ⟨k,h⟩⟩

-- In an infinite stream of successful machine steps only repeated external
-- input remains. If attempts are included, rejection is the other possibility.
@[coder_level 2] theorem stabilizes (a : Schedule c) :
    ∃ n, ∀ k, a.state (n+k) = a.state n ∧
      (step c (a.state (n+k)) (a.event (n+k)) = none ∨
        Repeat (a.state (n+k)) (a.event (n+k))) := by
  obtain ⟨n,least⟩ := minimum (fun k => rank (a.state k))
  have stay (k : Nat) (eq : a.state k = a.state n) :
      a.state (k+1) = a.state n ∧
      (step c (a.state k) (a.event k) = none ∨ Repeat (a.state k) (a.event k)) := by
    have casesAt := classify c (a.state k) (a.event k)
    rw [← a.follows] at casesAt
    rcases casesAt with drop | ⟨same,why⟩
    · rw [eq] at drop; exact False.elim (Nat.not_lt_of_ge (least (k+1)) drop)
    · exact ⟨same.trans eq,why⟩
  refine ⟨n,fun k => ?_⟩
  have eq : a.state (n+k) = a.state n := by
    induction k with
    | zero => rfl
    | succ k ih => exact (stay _ ih).1
  exact ⟨eq,(stay _ eq).2⟩

-- Specialize to Session.machine itself, where no rejected proposal is a step.
@[coder_level 2] theorem machine_tail (s : Nat → State) (e : Nat → Event)
    (start : Reachable (machine c) (s 0))
    (run : ∀ n, (machine c).step (s n) (e n) (s (n+1))) :
    ∃ n, ∀ k, s (n+k) = s n ∧ Repeat (s n) (e (n+k)) := by
  have hit (n : Nat) : step c (s n) (e n) = some (s (n+1)) := run n
  let a : Schedule c := ⟨s,e,start,fun n => by simp [attempt,hit]⟩
  obtain ⟨n,tail⟩ := stabilizes c a
  refine ⟨n,fun k => ?_⟩
  obtain ⟨eq,why⟩ := tail k
  have repeated := why.resolve_left (by simp [a,hit])
  rw [eq] at repeated
  exact ⟨eq,repeated⟩

-- Named stops concern NEW admission only; they never discharge a pending reply.
inductive Denial (s : State) : Prop where
  | goal : s.goal.status ≠ .active → Denial s
  | queued : s.queued = true → Denial s
  | cancelled : s.cancelled = true → Denial s
  | turns : c.limit ≤ s.bill.calls → Denial s
  | spending : Spending.policy c.cap (spent s) ≠ .allow → Denial s

@[coder_level 1] theorem gate_open (s : State) (ok : ¬ Denial c s) :
    SigilGoal.allowed s.goal (gate c s) = true := by
  have live : s.goal.status = .active := Classical.byContradiction fun h => ok (.goal h)
  have room := Nat.lt_of_not_ge (fun h => ok (.turns h))
  have queue : s.queued ≠ true := fun h => ok (.queued h)
  have cancel : s.cancelled ≠ true := fun h => ok (.cancelled h)
  have allow : Spending.policy c.cap (spent s) = .allow := Classical.byContradiction fun h => ok (.spending h)
  simp [SigilGoal.allowed,gate,live,room,queue,cancel,allow]

-- Includes a fresh initial state, for which delivery of a previous answer
-- is neither possible nor required.
theorem available {s : State} (reach : Reachable (machine c) s) (idle : s.pending = false)
    (ok : ¬ Denial c s) : (ticket c s).isSome = true := by
  obtain ⟨_,⟨_,total⟩,_,used,_⟩ := (safe c).reachable reach
  have room : s.bill.calls < c.limit := Nat.lt_of_not_ge fun h => ok (.turns h)
  have unused : fresh c s ∉ s.tickets.used := by
    intro h
    have past := Delivery.past c reach _ h
    simp [fresh,key,idle] at past; omega
  have left : 0 < s.tickets.left := by simp [idle] at used; omega
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt left)
  rw [native_agrees c reach]
  simp [nativeTicket,idle,gate_open c s ok,Sigil.claim,hn,Sigil.ready,unused]

-- Weak fairness for continuously available work, separately for provider
-- response plus settlement and for controller scheduling. No bound on delay.
@[coder_level 2] structure Fair (a : Schedule c) : Prop where
  reply : ∀ n, (∀ k, (a.state (n+k)).pending = true) →
    ∃ k r, a.event (n+k) = .post (fresh c (a.state (n+k))) r
  dispatch : ∀ n, (∀ k, (ticket c (a.state (n+k))).isSome = true) →
    ∃ k, a.event (n+k) = .send (fresh c (a.state (n+k)))

theorem fair_stop (a : Schedule c) (fair : Fair c a) :
    ∃ n, ∀ k, (a.state (n+k)).pending = false ∧ Denial c (a.state (n+k)) := by
  obtain ⟨n,stable⟩ := stabilizes c a
  have idle : (a.state n).pending = false := by
    cases h : (a.state n).pending with
    | false => rfl
    | true =>
      obtain ⟨k,r,post⟩ := fair.reply n (fun k => by rw [(stable k).1,h])
      have bad := (stable k).2
      simp [post,Repeat,step,(stable k).1,h] at bad
  have stop : Denial c (a.state n) := by
    apply Classical.byContradiction
    intro ok
    have grant := available c (reachable c a n) idle ok
    obtain ⟨k,send⟩ := fair.dispatch n (fun k => by rw [(stable k).1]; exact grant)
    obtain ⟨l,hit⟩ := Option.isSome_iff_exists.mp grant
    have bad := (stable k).2
    simp [send,Repeat,step,(stable k).1,hit] at bad
  exact ⟨n,fun k => by rw [(stable k).1]; exact ⟨idle,stop⟩⟩

-- No successful callback even inside a prefix of a failed host execution.
@[coder_invariant, coder_level 3] structure Stopped (s : State) (v : Nat) : Prop where
  reason : Denial c s
  graph : ticket c s = none
  native : nativeTicket c s = none
  send : ∀ id, step c s (.send id) = none
  permit : ∀ id, ¬ Permit c s (.send id)
  callback : ∀ es q, Execution (Delivery.host c ⟨s,v⟩) Delivery.records .pending es q →
    (.ask,.sent) ∉ es

theorem stopped {s : State} {v : Nat} (settled : Delivery.Settled c ⟨s,v⟩)
    (reason : Denial c s) : Stopped c s v := by
  have graph : ticket c s = none := by
    apply blocked
    cases reason <;> grind
  have native := (native_agrees c settled.1).symm.trans graph
  refine ⟨reason,graph,native,fun id => by simp [step,graph],?_,?_⟩
  · intro id h
    obtain ⟨_,_,_,_,live,room,queue,cancel,allow⟩ := h
    cases reason <;> grind
  intro es q run sent
  obtain ⟨_,_,reach,hit⟩ := Turns.callback c _ (.start rfl) run sent
  obtain ⟨_,_,send,_⟩ := Delivery.send_authorized c _ settled reach hit
  simp [step,graph] at send

-- The favorable branch is constructive *availability*, not a requirement
-- that every attempted host operation is well ordered or succeeds.
def Successor (s : State) (v : Nat) (receipt : Receipt) : Prop :=
  let r := Turns.Round.mk v (Delivery.success c ⟨s,v⟩) receipt
  let t := Turns.next c s r
  Turns.Delivered c s r ∧ Turns.Chain c s v [r] ∧
  Execution (machine c) (fun e => [e]) s [.send (fresh c s),.post (fresh c s) receipt] t ∧
  Delivery.Settled c ⟨t,v+1⟩ ∧ fuel t + 2 = fuel s

theorem successor {s : State} {v : Nat} (settled : Delivery.Settled c ⟨s,v⟩)
    (ok : ¬ Denial c s) (receipt : Receipt) : Successor c s v receipt := by
  let r := Turns.Round.mk v (Delivery.success c ⟨s,v⟩) receipt
  have host : Turns.Delivered c s r := Turns.enabled c s v receipt (gate_open c s ok)
  obtain ⟨_,_,l,grant,_,send,post,done⟩ := Turns.admitted c s r settled host
  have eq : Turns.next c s r = posted c (dispatched s l) r.receipt := by
    simp [Turns.next,advance,grant,post]
  refine ⟨host,.cons rfl host .nil,?_⟩
  change Execution _ _ _ _ (Turns.next c s r) ∧ Delivery.Settled c ⟨Turns.next c s r,v+1⟩ ∧
    fuel (Turns.next c s r) + 2 = fuel s
  rw [eq]
  have first := decrease c send
  have second := decrease c post
  simp only [productive,Bool.toNat_true] at first second
  exact ⟨.cons (e := Event.send (fresh c s)) send
    (.cons (e := Event.post (fresh c s) receipt) post .nil),done,by omega⟩

theorem window {s : State} {v : Nat} (settled : Delivery.Settled c ⟨s,v⟩) :
    Stopped c s v ∨ ∀ r, Successor c s v r := by
  by_cases stop : Denial c s
  · exact .inl (stopped c settled stop)
  · exact .inr (successor c settled stop)

-- Even infinite rejected proposals are possible. From an idle session,
-- repeating a post forever is fair exactly when no dispatch is enabled.
@[coder_level 2] theorem rejected_tail {s : State} (reach : Reachable (machine c) s) (idle : s.pending = false)
    (r : Receipt) : ∃ a : Schedule c,
      (∀ n, a.state n = s ∧ step c (a.state n) (a.event n) = none) ∧
      (Fair c a ↔ ticket c s = none) := by
  let e := Event.post (fresh c s) r
  have miss : step c s e = none := by simp [step,e,idle]
  let a : Schedule c := ⟨fun _ => s,fun _ => e,reach,fun _ => by simp [attempt,miss]⟩
  refine ⟨a,fun _ => ⟨rfl,miss⟩,?_⟩
  constructor
  · intro fair
    cases h : ticket c s with
    | none => rfl
    | some l =>
      have grant : (ticket c s).isSome = true := by rw [h]; rfl
      obtain ⟨_,bad⟩ := fair.dispatch 0 (fun _ => grant)
      contradiction
  · intro none
    constructor
    · intro n h; have bad := h 0; simp [a,idle] at bad
    · intro n h; have bad := h 0; simp [a,none] at bad

-- The same measured progress reply can stop for two different reasons.
@[coder_level 2] def first (cfg : Config) :=
  (advance cfg true {state := initial cfg} (measured .progress)).state

@[coder_level 4] theorem witnesses :
    let budget := fixture 27
    let turns := {fixture 100 with limit := 1}
    let openCfg := Delivery.config 2
    let ready := (Delivery.answer 2 false).session
    Delivery.Settled budget ⟨first budget,1⟩ ∧ (first budget).goal.status = .budgetLimited ∧
    fuel (first budget) = 126 ∧ Stopped budget (first budget) 1 ∧
    Delivery.Settled turns ⟨first turns,1⟩ ∧ (first turns).goal.status = .active ∧
    fuel (first turns) = 0 ∧ Stopped turns (first turns) 1 ∧
    Delivery.Settled openCfg ⟨ready,1⟩ ∧ ∀ r, Successor openCfg ready 1 r := by
  intro budget turns openCfg ready
  have init (cfg : Config) (ok : Admissible cfg) : Reachable (machine cfg) (first cfg) :=
    advance_reachable cfg true {state := initial cfg} (measured .progress) (.start ⟨rfl,ok⟩)
  have b : Delivery.Settled budget ⟨first budget,1⟩ :=
    ⟨init _ (by simp [Admissible,budget,fixture,Option.mem_def]),rfl,Nat.succ_pos _⟩
  have t : Delivery.Settled turns ⟨first turns,1⟩ :=
    ⟨init _ (by simp [Admissible,turns,fixture,Option.mem_def]),rfl,Nat.succ_pos _⟩
  have o : Delivery.Settled openCfg ⟨ready,1⟩ := Delivery.witnesses.1
  refine ⟨b,rfl,rfl,stopped _ b (.goal (by decide)),t,rfl,rfl,
    stopped _ t (.turns (by decide)),o,?_⟩
  exact (window _ o).resolve_left fun h => by
    have enabled : (ticket openCfg ready).isSome = true := rfl
    simp [h.graph] at enabled

-- The last ticket was spent, but posting is still possible. Repeated
-- cancellation can starve that post forever, even with no rejected steps.
@[coder_level 2] theorem starvation :
    let cfg := {fixture 100 with limit := 1}
    ∃ a : Schedule cfg, ¬ Fair cfg a ∧ ∀ n, (a.state n).pending = true ∧
      fuel (a.state n) = 1 ∧ (machine cfg).step (a.state n) .cancel (a.state (n+1)) ∧
      a.event n = .cancel := by
  intro cfg
  let s := initial cfg
  let w := dispatched s ⟨0,[fresh cfg s]⟩
  let t := {w with cancelled := true}
  have init : Reachable (machine cfg) s :=
    .start ⟨rfl,by simp [Admissible,cfg,fixture,Option.mem_def]⟩
  have send : (machine cfg).step s (.send (fresh cfg s)) w := rfl
  have input : (machine cfg).step w .cancel t := rfl
  let a : Schedule cfg := ⟨fun _ => t,fun _ => .cancel,.next (.next init send) input,fun _ => rfl⟩
  refine ⟨a,?_,fun _ => ⟨rfl,rfl,rfl,rfl⟩⟩
  intro fair
  obtain ⟨_,_,bad⟩ := fair.reply 0 (fun _ => rfl)
  contradiction

end Coder.System.Progress
