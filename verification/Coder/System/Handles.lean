import Coder.System.VisitFuel
import Coder.System.LiveBudget
import Coder.System.Continuation

/-! Borrowed Full, goal grant, one fresh open, text answers with an optional
last singleton completion (Completion below), measure.fits, no repair or retry.
Successful adapter operations except for the
explicit delivery decisions. Private values are interpreter-local. Producer
visits are proof metadata on ports, NOT extra checks on Rust Value. -/
namespace Coder.System.Handles
open Session VisitBridge

-- The unmarked reply and classified tags are text. Elide answer bytes and
-- the fixed None script payload of adapter-backed MainAttempt.
@[coder_level 0] inductive Value where
  | session (index : Nat)
  | turn (number : Nat)
  | view (turn generation : Nat)
  | attempt (turn call : Nat)
  | reply (turn : Nat)
  | classified (turn : Nat)
  | toolReply (turn : Nat)
  | toolResult (turn : Nat)
  | calls (turn : Nat)
  | answer (turn : Nat)
  deriving DecidableEq

@[coder_level 0] structure Port where
  visit : Nat
  value : Value
  deriving DecidableEq

@[coder_level 1] structure Host where
  slots : Nat := 0
  turns : Nat := 0
  bound : Nat := 0
  active : Option Nat := none
  views : Nat := 0
  calls : Nat := 0
  pendingView : Option Nat := none
  delivery : Option Nat := none
  through : Nat := 0
  deriving DecidableEq

-- Successful OpenSession returns the *previous* blank-vector length.
-- The borrowed adapter opens only once; `start` uses only the empty host.
@[coder_level 1] def allocate (h : Host) : Host × Value :=
  ({h with slots := h.slots + 1},.session h.slots)

@[coder_level 0] inductive Begin | unsettled | exhausted | invalid | ready (t : Value)
  deriving DecidableEq

-- Host-selected limit supplied at the fixed turn site. The generic VM
-- checks the session variant, not its index against an owner or a visit.
@[coder_level 1] def beginTurn (h : Host) (s : Value) (argument ceiling : Nat) : Host × Begin :=
  if h.active.isSome then (h,.unsettled) else
  let h := {h with delivery := none}
  let limit := min argument ceiling
  if h.turns ≥ limit then (h,.exhausted) else
  let h := {h with pendingView := none, bound := limit, turns := h.turns + 1}
  match s with
  | .session i => ({h with active := some i},.ready (.turn h.turns))
  | _ => (h,.invalid)

@[coder_level 1] def live (h : Host) (t : Value) := h.active.isSome && t == .turn h.turns

@[coder_level 1] def viewOK (h : Host) (v : Value) := v == .view h.turns h.views

@[coder_level 1] def prepare (h : Host) (t : Value) : Option (Host × Value) :=
  if live h t then some ({h with views := h.views + 1},.view h.turns (h.views+1)) else none

-- Model grant and successful tool-grant recheck at the adapter. The latter
-- is a comparison of grant classes, not of session IDs in a View.
@[coder_level 1] def send (h : Host) (t v : Value) (model sameGrant : Bool) : Option (Host × Value) :=
  if live h t && viewOK h v && model && sameGrant then
    some ({h with calls := h.calls + 1},.attempt h.turns (h.calls+1))
  else none

@[coder_level 1] def attemptOK (h : Host) (t a : Value) :=
  live h t && a == .attempt h.turns h.calls

@[coder_level 1] def decode (h : Host) (t a : Value) : Option Value :=
  if attemptOK h t a then some (.reply h.turns) else none

@[coder_level 1] def accept (h : Host) (t v r : Value) : Option Value :=
  if live h t && viewOK h v && r == .reply h.turns then some r else none

@[coder_level 1] def classify (h : Host) (t r : Value) : Option Value :=
  if live h t && r == .reply h.turns then some (.classified h.turns) else none

@[coder_level 1] def finish (h : Host) (t result : Value) : Option (Host × Value) :=
  if live h t && result == .classified h.turns then
    some ({h with active := none, pendingView := some h.turns, delivery := h.active},.answer h.turns)
  else none

-- FinishView is special: it is not subject to `live`. The pending turn
-- and latest generation suffice. Full has no context::View payload.
@[coder_level 1] def finishView (h : Host) (t v : Value) : Option Host :=
  match t,v with
  | .turn k,.view j g =>
    if g = h.views ∧ k = j ∧ h.pendingView = some k then some {h with pendingView := none} else none
  | _,_ => none

@[coder_level 0] inductive Result | invalid | limit | skip | fault | delivered
  deriving DecidableEq

-- continue_goal checks queue/activity before cancellation and cost. A
-- control/cost error is not a successful queue.done. Stable host samples.
@[coder_level 3] def callback (c : Config) (s : State) : Result :=
  if s.queued || s.goal.status != .active then .skip
  else if s.cancelled || decide (Spending.policy c.cap (spent s) ≠ .allow) then .fault
  else .delivered

-- Value tag mismatch and a pending view short-circuit before Option.take.
-- An incorrect session INDEX consumes the token, even though the VM exits.
@[coder_level 3] def queue (c : Config) (s : State) (h : Host) (obj : Value) : Host × Result :=
  match obj with
  | .session i =>
    if h.pendingView.isSome then (h,.invalid) else
    let next := {h with delivery := none}
    if h.delivery ≠ some i then (next,.invalid) else
    if h.turns ≥ h.bound then (next,.limit) else
    match callback c s with
    | .delivered => ({next with through := h.turns},.delivered)
    | other => (next,other)
  | _ => (h,.invalid)

@[coder_level 1] def publish (h : Host) : Value → Bool
  | .answer k => decide (h.through < k)
  | _ => false

-- Store only the current successful site outputs read on this route.
-- All consumers take the value, never the visit label. Child measurement
-- consumes a report ID but cannot change these parent ports.
@[coder_level 1] structure Frame where
  host : Host
  obj : Port
  turn : Port
  context : Port
  ask : Port
  decoded : Port
  accepted : Port
  result : Port
  answer : Port
  deriving DecidableEq

@[coder_level 2] def body (h : Host) (obj : Port) (limit n : Nat) : Option Frame := do
  let (begun,.ready t) := beginTurn h obj.value limit limit | none
  let (prepared,v) ← prepare begun t
  guard (viewOK prepared v) -- fit
  let (sent,a) ← send prepared t v true true
  guard (attemptOK sent t a) -- prior
  let r ← decode sent t a
  let accepted ← accept sent t v r
  let result ← classify sent t accepted
  let (paid,answer) ← finish sent t result
  return ⟨paid,obj,⟨n,t⟩,⟨n+9,v⟩,⟨n+11,a⟩,⟨n+13,r⟩,⟨n+14,accepted⟩,
    ⟨n+15,result⟩,⟨n+16,answer⟩⟩

@[coder_level 2] def start (limit : Nat) : Option Frame :=
  let (h,obj) := allocate {}
  body h ⟨1,obj⟩ limit 2

@[coder_level 3] def close (c : Config) (s : State) (f : Frame) : Option (Host × Result) := do
  let sealed ← finishView f.host f.turn.value f.context.value
  return queue c s sealed f.obj.value

@[coder_level 3] def resume (c : Config) (s : State) (f : Frame) : Option Frame := do
  let (h,.delivered) ← close c s f | none
  body h f.obj c.limit (f.answer.visit+3)

-- Run from open through a prefix of normalized responses. The state used
-- by queue is the preceding posted session, never the future receipt.
@[coder_level 3] def walk (c : Config) (s : State) (f : Frame) : List Turns.Round → Option Frame
  | [] => some f
  | a :: rs => (resume c s f).bind fun g => walk c (Turns.next c s a) g rs

@[coder_level 3] def execute (c : Config) (r : Receipt) (rs : List Turns.Round) : Option Frame :=
  (start c.limit).bind fun f => walk c (first c r) f rs

-- i completed continuation windows after the first reply. Compute the
-- expected ports independently, including the prior Answer invalidation.
@[coder_level 0] def expected (limit i : Nat) : Frame :=
  let t := i+1
  let n := 19*i
  ⟨⟨1,t,limit,none,t,t,some t,some 0,i⟩,⟨1,.session 0⟩,⟨n+2,.turn t⟩,
    ⟨n+11,.view t t⟩,⟨n+13,.attempt t t⟩,⟨n+15,.reply t⟩,⟨n+16,.reply t⟩,
    ⟨n+17,.classified t⟩,⟨n+18,.answer t⟩⟩

-- Between cycles: the previous turn is closed, the old Answer is no
-- longer exportable, and the next BeginTurn must create a fresh Turn.
@[coder_level 0] def idle (i bound : Nat) : Host := ⟨1,i,bound,none,i,i,none,none,i⟩

@[coder_level 2] theorem make (limit i bound : Nat) (room : i < limit) :
    body (idle i bound) ⟨1,.session 0⟩ limit (19*i+2) = some (expected limit i) := by
  simp [body,idle,beginTurn,Nat.not_le_of_gt room,prepare,live,viewOK,send,attemptOK,
    decode,accept,classify,finish,guard,expected]

@[coder_level 2] theorem opened (limit : Nat) (room : 0 < limit) :
    start limit = some (expected limit 0) := make limit 0 0 room

@[coder_level 1] theorem once {h after : Host} {t v : Value}
    (ok : finishView h t v = some after) :
    after.delivery = h.delivery ∧ ∀ a b, finishView after a b = none := by
  cases t <;> cases v <;> simp [finishView] at ok
  obtain ⟨_,rfl⟩ := ok
  refine ⟨rfl,fun a b => ?_⟩
  cases a <;> cases b <;> simp [finishView]

@[coder_level 1] theorem consumed (c : Config) (s : State) (h : Host) (index : Nat)
    (ready : h.pendingView = none) : (queue c s h (.session index)).1.delivery = none := by
  simp only [queue,ready,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
  split <;> try rfl
  split <;> try rfl
  cases callback c s <;> rfl

@[coder_level 2] theorem no_second (c : Config) (s other : State) (h : Host) (index : Nat)
    (ready : h.pendingView = none) (obj : Value) :
    (queue c other (queue c s h (.session index)).1 obj).2 = .invalid := by
  have taken := consumed c s h index ready
  generalize eq : (queue c s h (.session index)).1 = k at *
  cases obj <;> simp [queue,taken]
  split <;> rfl

@[coder_level 1] theorem revoke (h : Host) (obj : Value) (argument ceiling : Nat)
    (free : h.active = none) (full : min argument ceiling ≤ h.turns) :
    beginTurn h obj argument ceiling = ({h with delivery := none},.exhausted) := by
  simp [beginTurn,free,full]

variable {c : Config} {s : State} {i : Nat}

-- The clean route uses the actual adapter decision, not a supplied
-- success flag. Only reachable settled state supplies view ownership.
@[coder_level 3] theorem gate_iff (ready : Delivery.Settled c ⟨s,i⟩)
    (align : s.bill.calls = i+1) :
    close c s (expected c.limit i) = some (idle (i+1) c.limit,.delivered) ↔
      Sigil.route SigilGoal.edges (SigilGoal.signal s.goal (gate c s)) = some .turn := by
  have pending : s.pending = false := ready.2.1
  have owner : s.view = some c.owner := by
    have view := ((Session.safe c).reachable ready.1).2.2.2.2.1
    simpa [pending,align] using view
  rw [SigilGoal.routes]
  simp [close,expected,finishView,queue,callback,idle,owner,gate,align]
  split
  · simp; omega
  · split
    · simp; grind
    · split <;> simp <;> grind

@[coder_level 3] theorem next_frame (ready : Delivery.Settled c ⟨s,i⟩)
    (align : s.bill.calls = i+1)
    (go : Sigil.route SigilGoal.edges (SigilGoal.signal s.goal (gate c s)) = some .turn) :
    resume c s (expected c.limit i) = some (expected c.limit (i+1)) := by
  have room : i+1 < c.limit := by rw [← align]; exact ((SigilGoal.routes ..).mp go).2.2.1
  rw [resume,(gate_iff ready align).mpr go]
  change body (idle (i+1) c.limit) ⟨1,.session 0⟩ c.limit (19*i+18+3) = _
  rw [show 19*i+18+3 = 19*(i+1)+2 by omega]
  exact make _ _ _ room

-- Alignment is derived at every cut, including the last completed answer.
-- No continuation ticket, handle, chosen producer, or per-window owner is
-- a premise of the induction.
@[coder_invariant, coder_level 3] structure Aligned (c : Config) (s : State) (i : Nat)
    (f : Frame) : Prop where
  settled : Delivery.Settled c ⟨s,i⟩
  calls : s.bill.calls = i+1
  frame : f = expected c.limit i

variable {r : Receipt} {n : Nat} {xs : List Entry} {us ws : List Turns.Round}

@[coder_level 3] theorem through_prefix (ready : Delivery.Settled c ⟨s,i⟩)
    (align : s.bill.calls = i+1) (path : Path c s i n (us ++ ws) xs) :
    let j := i + us.length
    let t := us.foldl (Turns.next c) s
    walk c s (expected c.limit i) us = some (expected c.limit j) ∧
      Aligned c t j (expected c.limit j) := by
  induction us generalizing s i n xs with
  | nil => exact ⟨rfl,ready,align,rfl⟩
  | cons a us ih =>
    rw [List.cons_append] at path
    cases path with
    | @more _ _ _ receipt _ _ route _ tail =>
      obtain ⟨_,_,_,next,calls,_⟩ := VisitFuel.payment (r := receipt) ready route
      have h := ih next (calls.trans (by rw [align])) tail
      simp only [List.length_cons,List.foldl_cons,walk,next_frame ready align route,Option.bind_some,
        show i + (us.length + 1) = i+1 + us.length by omega]
      exact h

-- Fresh costs and counters, before the first model reply. No fictitious
-- delivered view is needed on this branch.
@[coder_level 3] theorem initial_ticket (range : VisitFuel.Range c) (cap : ∀ m ∈ c.cap, 0 < m) :
    (ticket c (initial c)).isSome = true := by
  have allow : Spending.policy c.cap (spent (initial c)) = .allow :=
    (Spending.allowed_iff ..).mpr fun m h => ⟨0,rfl,cap m h⟩
  have limit : 0 < c.limit := range.1
  have go : SigilGoal.allowed (initial c).goal (gate c (initial c)) = true := by
    simp [SigilGoal.allowed,gate,allow]
    exact ⟨⟨⟨rfl,decide_eq_true limit⟩,rfl⟩,rfl⟩
  obtain ⟨m,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt limit)
  simp only [ticket,show (initial c).pending = false from rfl,
    show (initial c).bill.calls = 0 from rfl,go,ite_true,Bool.false_eq_true,ite_false]
  simp [Sigil.claim,initial,eq,Sigil.ready]

@[coder_level 4] theorem produced (range : VisitFuel.Range c) (ok : Admissible c)
    (cap : ∀ m ∈ c.cap, 0 < m) (path : Path c (first c r) 0 19 (us ++ ws) xs) :
    let f := expected c.limit us.length
    execute c r us = some f ∧ Aligned c (us.foldl (Turns.next c) (first c r)) us.length f := by
  obtain ⟨_,_,ready,one⟩ := submit (r := r) ok (initial_ticket range cap)
  have cut := through_prefix ready one path
  simpa [execute,opened c.limit range.1] using cut

-- Values and metadata used at SendAttempt, prior, decode, accept, classify
-- and finish. `pending` here is the VM during a turn, before FinishTurn.
@[coder_level 0] def pending (limit i : Nat) : Host :=
  ⟨1,i+1,limit,some 0,i+1,i+1,none,none,i⟩

@[coder_level 2] theorem ports (limit i bound : Nat) (room : i < limit) :
    let f := expected limit i
    let h := pending limit i
    let before := {h with calls := i}
    beginTurn (idle i bound) f.obj.value limit limit =
      ({before with views := i},.ready f.turn.value) ∧
    prepare {before with views := i} f.turn.value = some (before,f.context.value) ∧
    send before f.turn.value f.context.value true true = some (h,f.ask.value) ∧
    attemptOK h f.turn.value f.ask.value = true ∧
    decode h f.turn.value f.ask.value = some f.decoded.value ∧
    accept h f.turn.value f.context.value f.decoded.value = some f.accepted.value ∧
    classify h f.turn.value f.accepted.value = some f.result.value ∧
    finish h f.turn.value f.result.value = some (f.host,f.answer.value) := by
  simp [expected,pending,beginTurn,idle,prepare,live,send,viewOK,decode,attemptOK,accept,
    classify,finish,Nat.not_le_of_gt room]

@[coder_level 1] theorem seal_iff (limit i : Nat) (t v : Value) :
    (finishView (expected limit i).host t v).isSome = true ↔
      t = .turn (i+1) ∧ v = .view (i+1) (i+1) := by
  cases t <;> cases v <;> simp [finishView,expected] <;> grind

-- Every earlier emitted turn stays stale across an arbitrary number of
-- successful continuations. Isolate the generation check with a CURRENT
-- turn; likewise isolate the attempt counter on the correct active turn.
@[coder_level 2] theorem old (limit j k : Nat) (prior : j < k) :
    let a := expected limit j
    let b := expected limit k
    let h := pending limit k
    live h a.turn.value = false ∧ viewOK h a.context.value = false ∧
    viewOK h (.view (k+1) (j+1)) = false ∧
    decode h b.turn.value (.attempt (k+1) (j+1)) = none ∧
    accept h b.turn.value b.context.value a.decoded.value = none ∧
    finish h b.turn.value a.result.value = none ∧
    finishView b.host b.turn.value a.context.value = none ∧
    publish b.host a.answer.value = false ∧ publish b.host b.answer.value = true := by
  simp [expected,pending,live,viewOK,decode,attemptOK,accept,finish,finishView,publish]
  exact ⟨by omega,by omega,decide_eq_false (by omega)⟩

-- At the terminal boundary the token is consumed even on a skip or limit.
-- A cost-only or cancellation-only fault is NOT a clean stop in Path.
@[coder_level 3] theorem terminal (path : Path c s i n [] xs) (align : s.bill.calls = i+1) :
    let f := expected c.limit i
    let h := {f.host with pendingView := none, delivery := none}
    close c s f = some (h,if c.limit ≤ s.bill.calls then .limit else .skip) ∧
    publish h f.answer.value = true ∧ (∀ obj, (queue c s h obj).2 = .invalid) := by
  cases path with
  | done stop =>
    refine ⟨?_,by simp [publish,expected],fun obj => ?_⟩
    · simp [close,expected,finishView,queue,align]
      split
      · rfl
      · have skip : s.queued = true ∨ s.goal.status ≠ .active := by grind
        simp [callback,skip]
    · cases obj <;> rfl

-- Check actual report positions inside one whole delivered window. This
-- audits producer occurrence; it is not part of the dynamic value tests.
@[coder_level 3] def Sources (g : Frame) (es : List Entry) : Prop :=
  es[2]? = some (root g.turn.visit "turn" "ready") ∧
  es[11]? = some (root g.context.visit "context" "ready") ∧
  es[13]? = some (root g.ask.visit "ask" "returned") ∧
  es[15]? = some (root g.decoded.visit "decode" "valid") ∧
  es[16]? = some (root g.accepted.visit "accept" "ready") ∧
  es[17]? = some (root g.result.visit "classify" "final") ∧
  es[18]? = some (root g.answer.visit "finish" "final")

@[coder_level 3] theorem sources (limit i : Nat) (tail : List Entry) :
    Sources (expected limit (i+1)) (window (19+19*i) ++ tail) := by
  rw [Nat.add_comm 19]
  unfold Sources
  simp only [expected,Nat.mul_add,Nat.mul_one]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Keep the two independent checks separate. The owner check belongs to
-- Delivery/Session. Only the slot is present as the DeliverNext argument.
@[coder_level 3] theorem wrong_owner (c : Config) (s : State) (i owner : Nat)
    (bad : owner ≠ c.owner) :
    Delivery.applyAction c ⟨s,i⟩ .ready (.deliver owner) = (.stale,.stopped) ∧
    ∀ serial, ¬ Permit c s (.send ⟨c.run,owner,0,serial⟩) := by
  refine ⟨by simp [Delivery.applyAction,bad],fun serial permit => ?_⟩
  exact bad (congrArg Sigil.Visit.frame permit.1)

@[coder_level 1] theorem wrong_object (c : Config) (s : State) (i index : Nat) (bad : index ≠ 0) :
    let f := expected c.limit i
    let h := {f.host with pendingView := none}
    queue c s h (.session index) = ({h with delivery := none},.invalid) ∧
    (queue c s f.host (.session index)) = (f.host,.invalid) := by
  simp [expected,queue,Ne.symm bad]

-- No check of producer visits by FinishView or DeliverNext. The canonical
-- frame comes from the execution proof, not from such a comparison.
@[coder_level 1] theorem relabel (c : Config) (s : State) (f : Frame) (v k : Nat) :
    close c s {f with context := {f.context with visit := v},obj := {f.obj with visit := k}} =
      close c s f := rfl

-- Bind runtime port provenance, authorization and the exact surrounding
-- report at an arbitrary position, not by identifying visit and ticket.
@[coder_level 4] theorem occurrence {a : Turns.Round} (range : VisitFuel.Range c)
    (ok : Admissible c) (cap : ∀ m ∈ c.cap, 0 < m) (plain : r.update = .progress)
    (path : Path c (first c r) 0 19 (us ++ a :: ws) xs) :
    let i := us.length
    let t := us.foldl (Turns.next c) (first c r)
    let f := expected c.limit i
    let g := expected c.limit (i+1)
    let id := key c (i+2)
    execute c r us = some f ∧ Aligned c t i f ∧
    close c t f = some (idle (i+1) c.limit,.delivered) ∧
    resume c t f = some g ∧ execute c r (us ++ [a]) = some g ∧
    a.view = i ∧ a.events = [(.finish (i+1) i,.sealed),(.deliver c.owner,.reminder),
      (.beginTurn,.began),(.ask,.sent)] ∧
    (asks xs)[i]? = some g.ask.visit ∧ Sources g (xs.drop (19*i)) ∧
    VisitFuel.SafeSites (VisitFuel.cap c.limit) 0 (submission ++ xs) ∧
    f.obj = ⟨1,.session 0⟩ ∧ g.obj = f.obj ∧ g.context.value = .view (i+2) (i+2) ∧
    g.ask.value = .attempt (i+2) (i+2) ∧
    publish g.host f.answer.value = false ∧
    Permit c t (.send id) ∧ id ∉ t.tickets.used ∧
    ∃ p, step c t (.send id) = some p ∧ step c p (.post id a.receipt) = some (Turns.next c t a) ∧
      (Turns.next c t a).tickets.used = id :: t.tickets.used := by
  intro i t f g id
  have grant := initial_ticket range cap
  obtain ⟨_,_,ready,one⟩ := submit (r := r) ok grant
  obtain ⟨run,h⟩ := produced range ok cap path
  have longer : Path c (first c r) 0 19 ((us ++ [a]) ++ ws) xs := by simpa using path
  have run' := (produced range ok cap longer).1
  rw [List.length_append,List.length_singleton] at run'
  have safe := (VisitFuel.clean range ok grant plain path).2.2.2.2.1
  obtain ⟨⟨front,back,len,log⟩,asked,events,auth⟩ := binding ready path
  rw [one,Nat.add_comm 1 us.length] at events auth
  rw [Nat.zero_add] at events
  obtain ⟨_,_,_,_,_,tail⟩ := cut path
  rw [Nat.zero_add] at tail
  cases tail with
  | more route _ _ =>
    refine ⟨run,h,(gate_iff h.settled h.calls).mpr route,next_frame h.settled h.calls route,
      run',rfl,events,?_,?_,safe,rfl,rfl,rfl,rfl,?_,auth⟩
    · rw [asked]
      simp only [g,expected,i,Nat.mul_add,Nat.mul_one]
      congr 1; omega
    · rw [log,List.append_assoc,← len,List.drop_left,len]
      exact sources c.limit i back
    · exact (old c.limit i (i+1) (by omega)).2.2.2.2.2.2.2.1

-- End-to-end alignment at opening and publication. The guard on Answer
-- is a lower bound only; freshness here uses the produced port.
@[coder_level 4] theorem complete (range : VisitFuel.Range c) (ok : Admissible c)
    (cap : ∀ m ∈ c.cap, 0 < m) (plain : r.update = .progress)
    (path : Path c (first c r) 0 19 us xs) :
    let t := us.foldl (Turns.next c) (first c r)
    let f := expected c.limit us.length
    Permit c (initial c) (.send (key c 1)) ∧
    (∃ p, step c (initial c) (.send (key c 1)) = some p ∧
      step c p (.post (key c 1) r) = some (first c r)) ∧
    start c.limit = some (expected c.limit 0) ∧
    execute c r us = some f ∧ Aligned c t us.length f ∧
    (asks (submission ++ xs)) = List.range' 13 (1+us.length) 19 ∧
    VisitFuel.denied (VisitFuel.cap c.limit) 0 (submission ++ xs) = none ∧
    ticket c t = none ∧ nativeTicket c t = none ∧
    ∃ h, close c t f = some (h,if c.limit ≤ t.bill.calls then .limit else .skip) ∧
      publish h f.answer.value = true ∧ ∀ obj, (queue c t h obj).2 = .invalid := by
  intro t f
  have grant := initial_ticket range cap
  obtain ⟨permit,post,_,_⟩ := submit (r := r) ok grant
  have all : Path c (first c r) 0 19 (us ++ []) xs := by simpa using path
  obtain ⟨hit,aligned⟩ := produced range ok cap all
  obtain ⟨_,_,_,_,_,last⟩ := cut all
  rw [Nat.zero_add] at last
  obtain ⟨asks,_,_,graph,native,_⟩ := foreground ok grant path
  exact ⟨permit,post,opened _ range.1,hit,aligned,asks,
    (VisitFuel.clean range ok grant plain path).2.2.2.2.2,graph,native,
    _,terminal last aligned.calls⟩

-- The submitted open and its first body bind the *same* slots used by
-- the continuation proof. No closeView sites precede the first BeginTurn.
@[coder_level 3] theorem opening_sites (limit : Nat) (room : 0 < limit) :
    ∃ f, start limit = some f ∧
      submission[0]? = some (root f.obj.visit "open" "ready") ∧
      submission[1]? = some (root f.turn.visit "turn" "ready") ∧
      submission[10]? = some (root f.context.visit "context" "ready") ∧
      submission[12]? = some (root f.ask.visit "ask" "returned") ∧
      submission[14]? = some (root f.decoded.visit "decode" "valid") ∧
      submission[15]? = some (root f.accepted.visit "accept" "ready") ∧
      submission[16]? = some (root f.result.visit "classify" "final") ∧
      submission[17]? = some (root f.answer.visit "finish" "final") :=
  ⟨_,opened limit room,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Compare actual produced ports at two cuts, with an arbitrary nonempty
-- intervening segment. The old Session remains valid, not the old View.
@[coder_level 4] theorem suffix {middle : List Turns.Round} (range : VisitFuel.Range c)
    (ok : Admissible c) (cap : ∀ m ∈ c.cap, 0 < m) (later : middle ≠ [])
    (path : Path c (first c r) 0 19 ((us ++ middle) ++ ws) xs) :
    ∃ f g, execute c r us = some f ∧ execute c r (us ++ middle) = some g ∧
      f.obj = g.obj ∧ f.turn.value ≠ g.turn.value ∧ f.context.visit < g.context.visit ∧
      f.ask.visit < g.ask.visit ∧ publish g.host f.answer.value = false ∧
      finishView g.host g.turn.value f.context.value = none ∧
      finishView g.host g.turn.value g.context.value = some {g.host with pendingView := none} := by
  have next := (produced range ok cap path).1
  rw [List.append_assoc] at path
  have prev := (produced range ok cap path).1
  have lt : us.length < (us ++ middle).length := by simp [List.length_pos_iff,later]
  have stale := old c.limit us.length (us ++ middle).length lt
  refine ⟨_,_,prev,next,rfl,?_,?_,?_,stale.2.2.2.2.2.2.2.1,stale.2.2.2.2.2.2.1,?_⟩
  · simp only [expected,ne_eq,Value.turn.injEq]; omega
  · simp only [expected]; omega
  · simp only [expected]; omega
  · simp [finishView,expected]

namespace Demo

@[coder_level 0] def cfg : Config := {fixture 54 with limit := 3}
@[coder_level 0] def reply := measured .progress
@[coder_level 3] def s1 := first cfg reply
@[coder_level 1] def round := delivered cfg s1 0 reply
@[coder_level 3] def s2 := Turns.next cfg s1 round
@[coder_level 0] def report := window 19 ++ closeView 38 false

@[coder_level 4] theorem route : Path cfg s1 0 19 [round] report := VisitBridge.witnesses.2.1

-- Both logical authority and the executable port trace originate at open.
@[coder_level 4] theorem positive :
    execute cfg reply [] = some (expected 3 0) ∧
    execute cfg reply [round] = some (expected 3 1) ∧
    Delivery.Settled cfg ⟨s1,0⟩ ∧ Delivery.Settled cfg ⟨s2,1⟩ ∧
    Permit cfg s1 (.send (key cfg 2)) ∧ key cfg 2 ∉ s1.tickets.used ∧
    Sources (expected 3 1) report ∧ s2.goal.status = .budgetLimited ∧
    ticket cfg s2 = none ∧ nativeTicket cfg s2 = none := by
  have range : VisitFuel.Range cfg := by unfold VisitFuel.Range; decide
  have ok : Admissible cfg := by simp [cfg,fixture,Admissible,Option.mem_def]
  have cap : ∀ m ∈ cfg.cap, 0 < m := by simp [cfg,fixture]
  have path : Path cfg (first cfg reply) 0 19 ([] ++ round :: []) report := route
  obtain ⟨firstRun,h,_,_,secondRun,_,_,_,sites,_,_,_,_,_,_,permit,new,_⟩ :=
    occurrence range ok cap (by rfl) path
  obtain ⟨_,_,_,_,last,_,_,graph,native,_⟩ := complete range ok cap (by rfl) route
  exact ⟨firstRun,secondRun,h.settled,last.settled,permit,new,sites,rfl,graph,native⟩

-- A separately opened host has the same raw values. This is *not* an
-- injection mechanism: inputs are scalar and frames are invocation-local.
@[coder_level 4] theorem aliasing :
    let other := {cfg with owner := 91,run := 92}
    first other reply ≠ s1 ∧ key other 1 ≠ key cfg 1 ∧
    Delivery.Settled other ⟨first other reply,0⟩ ∧
    execute other reply [] = execute cfg reply [] ∧
    (∃ p, step cfg (initial cfg) (.send (key cfg 1)) = some p ∧
      step cfg p (.post (key cfg 1) reply) = some s1 ∧
      (∀ r, step cfg p (.post (key other 1) r) = none) ∧
      (∀ r, step cfg p (.post ⟨cfg.run,other.owner,0,1⟩ r) = none)) ∧
    close cfg s1 {expected 3 0 with context := ⟨99,.view 1 1⟩} = some (idle 1 3,.delivered) := by
  intro other
  obtain ⟨p,send1,post⟩ := (submit (c := cfg) (r := reply)
    (by simp [cfg,fixture,Admissible,Option.mem_def]) rfl).2.1
  have openedOther := (submit (c := other) (r := reply)
    (by simp [other,cfg,fixture,Admissible,Option.mem_def]) rfl).2.2.1
  refine ⟨?_,by decide,openedOther,rfl,⟨p,send1,post,
    fun r => foreign_post cfg _ _ r (.inl (by decide)),
    fun r => foreign_post cfg _ _ r (.inr (by decide))⟩,rfl⟩
  intro eq
  have bad : some 91 = (some 17 : Option Nat) := congrArg State.view eq
  contradiction

-- Raw predicates are deliberately weaker than producer provenance.
-- Hypothetical substitutions, not claims about what a validated graph
-- can construct or the adapter would accept out of phase.
@[coder_level 2] theorem limits :
    (beginTurn (idle 1 3) (.session 91) 3 3).1.active = some 91 ∧
    publish (expected 3 0).host (.answer 91) = true ∧
    decode (pending 3 1) (.turn 2) (.attempt 2 2) = some (.reply 2) ∧
    (send (pending 3 1) (.turn 2) (.view 2 2) true true).isSome = true ∧
    accept {pending 3 1 with calls := 3} (.turn 2) (.view 2 2) (.reply 2) = some (.reply 2) := by
  decide

-- Stale view and attempt with current turn, wrong dynamic variants,
-- duplicate finalization, premature queue, wrong object, exhausted begin,
-- delivery versus skip and the difference between owner and object.
@[coder_level 4] theorem checks :
    let f := expected 3 0
    let g := expected 3 1
    let h := {f.host with pendingView := none}
    let p := pending 3 1
    let early := queue cfg s1 f.host f.obj.value
    let mismatch := queue cfg s1 h (.session 17)
    let sent := queue cfg s1 h f.obj.value
    let revoked := beginTurn h f.obj.value 1 3
    start 3 = some f ∧ resume cfg s1 f = some g ∧
    f.context = ⟨11,.view 1 1⟩ ∧ f.ask = ⟨13,.attempt 1 1⟩ ∧
    g.context = ⟨30,.view 2 2⟩ ∧ g.ask = ⟨32,.attempt 2 2⟩ ∧
    finishView f.host f.turn.value f.context.value = some h ∧
    finishView h f.turn.value f.context.value = none ∧
    finishView g.host g.turn.value (.view 2 1) = none ∧
    finishView g.host f.turn.value (.view 1 2) = none ∧
    finishView g.host g.turn.value g.ask.value = none ∧
    early.2 = .invalid ∧ early.1.delivery = some 0 ∧
    mismatch.2 = .invalid ∧ mismatch.1.delivery = none ∧
    sent = (idle 1 3,.delivered) ∧ (queue cfg s1 sent.1 f.obj.value).2 = .invalid ∧
    revoked.2 = .exhausted ∧ (queue cfg s1 revoked.1 f.obj.value).2 = .invalid ∧
    (Delivery.applyAction cfg ⟨s1,0⟩ .ready (.deliver 0)).1 = .stale ∧
    decode p g.turn.value (.attempt 2 1) = none ∧ decode p g.turn.value (.attempt 1 2) = none ∧
    accept p g.turn.value g.context.value f.decoded.value = none ∧
    send p f.turn.value g.context.value true true = none ∧
    send p g.turn.value (.view 2 1) true true = none ∧
    send p g.turn.value g.context.value false true = none ∧
    send p g.turn.value g.context.value true false = none ∧
    publish sent.1 f.answer.value = false ∧ publish g.host g.answer.value = true ∧
    (close cfg s2 g).map Prod.snd = some .skip ∧
    (queue cfg s1 {h with bound := 1} f.obj.value).2 = .limit ∧
    (queue cfg {s1 with queued := true} h f.obj.value).2 = .skip ∧
    (queue cfg {s1 with cancelled := true} h f.obj.value).2 = .fault ∧
    (queue {cfg with cap := some 1} s1 h f.obj.value).2 = .fault := by decide

-- A joint executable check: read actual handles, not expected frames.
-- Report identities and the logical key are checked here as observations,
-- not silently made into additional VM guards.
@[coder_level 4] def joined : Bool := Id.run do
  let some f := execute cfg reply [] | return false
  let some g := execute cfg reply [round] | return false
  let some (h,.delivered) := close cfg s1 f | return false
  let some (_, .skip) := close cfg s2 g | return false
  let id := fresh cfg s1
  let some p := step cfg s1 (.send id) | return false
  let some done := step cfg p (.post id reply) | return false
  return f.obj == g.obj && f.obj.value == .session 0 &&
    f.context.value == .view 1 1 && g.context.value == .view 2 2 &&
    g.ask.value == .attempt 2 2 &&
    submission[12]? == some (root f.ask.visit "ask" "returned") &&
    report[11]? == some (root g.context.visit "context" "ready") &&
    report[13]? == some (root g.ask.visit "ask" "returned") &&
    report[18]? == some (root g.answer.visit "finish" "final") &&
    id == key cfg 2 && p.tickets.used == [key cfg 2,key cfg 1] &&
    !(step cfg p (.post (key cfg 1) reply)).isSome &&
    !(step cfg p (.post ⟨cfg.run,0,0,2⟩ reply)).isSome &&
    !publish h f.answer.value && !publish g.host f.answer.value && publish g.host g.answer.value &&
    done.goal.used == 54 && done.bill.calls == 2 && !(ticket cfg done).isSome

@[coder_level 4] theorem agreement : joined = true := by decide

end Demo

-- Any aligned text boundary, not only those followed by a successful
-- reported window. A denied close can be a fault, not just queue.done.
@[coder_level 3] theorem decision {f : Frame} (a : Aligned c s i f) :
    let h := {f.host with pendingView := none}
    let q := queue c s h f.obj.value
    let go := close c s f = some (idle (i+1) c.limit,.delivered)
    finishView f.host f.turn.value f.context.value = some h ∧ close c s f = some q ∧
    (∀ other obj, (queue c other q.1 obj).2 = .invalid) ∧
    (go ↔ SigilGoal.signal s.goal (gate c s) = true) ∧
    (go ↔ (ticket c s).isSome = true) ∧ nativeTicket c s = ticket c s ∧
    (go ↔ Permit c s (.send (fresh c s))) ∧ (q.2 = .delivered ↔ go) ∧
    (¬go → ∀ es, Continuation.Frozen c s (es.foldl (Progress.attempt c) s) ∧
      Progress.count c s es = 0) := by
  obtain ⟨ready,calls,rfl⟩ := a
  intro h q go
  have done : finishView (expected c.limit i).host (.turn (i+1)) (.view (i+1) (i+1)) = some h := by
    simp [finishView,expected,h]
  have goSignal : go ↔ SigilGoal.signal s.goal (gate c s) = true := by
    apply (gate_iff ready calls).trans
    cases SigilGoal.signal s.goal (gate c s) <;> decide
  have hit := goSignal.trans (Delivery.available c ready.1 ready.2.1 ready.2.2).symm
  have stop (no : ¬go) : Progress.Denial c s := Classical.byContradiction fun ok =>
    no (hit.mpr (Progress.available c ready.1 ready.2.1 ok))
  refine ⟨done,?_,fun other obj => no_second c s other h 0 rfl obj,goSignal,hit,
    (native_agrees c ready.1).symm,⟨fun yes => ?_,fun permit => ?_⟩,
    ?_,fun no => Continuation.freeze c ready (stop no)⟩
  · unfold close
    rw [show (expected c.limit i).turn.value = .turn (i+1) from rfl,
      show (expected c.limit i).context.value = .view (i+1) (i+1) from rfl,done]
    rfl
  · exact (Delivery.authorized_of_signal c _ ready (goSignal.mp yes)).1
  · exact Classical.byContradiction fun no => (Progress.stopped c ready (stop no)).permit _ permit
  · simp [go,q,h,close,expected,finishView,queue,idle]
    split
    · simp
    · cases callback c s <;> simp

namespace Completion

-- Fixed borrowed goal grant. Decode produces Reply::Tools, followed by
-- AcceptReply and Classify. Both classify outputs have the SAME producer.
@[coder_level 1] def acceptTools (h : Host) (t v r : Value) (tools : Bool) : Option (Value × Value) :=
  if live h t && viewOK h v && r == .toolReply h.turns && tools then
    some (.toolResult h.turns,.calls h.turns) else none

@[coder_level 0] inductive Stage | accepted | reserved | performed deriving DecidableEq

-- Both operations use classify.calls (not a reservation handle). The
-- adapter checks phase and grant stability; VM checks turn and Calls.
@[coder_level 1] def act (h : Host) (t calls : Value) (grant perform : Bool)
    (stage : Stage) : Option Stage := do
  guard (live h t && calls == .calls h.turns && grant)
  if perform then guard (stage == .reserved); return .performed
  else guard (stage == .accepted); return .reserved

-- Model only the final branch. GoalStopped converts Tools to Answer;
-- Ready with an active goal would route to more, outside this branch.
@[coder_level 3] def finalTool (h : Host) (t result : Value) (stage : Stage)
    (goalGrant : Bool) (paid : State) : Option (Host × Value) := do
  guard (result == .toolResult h.turns && stage == .performed && goalGrant &&
    paid.goal.status != .active)
  finish h t (.classified h.turns)

@[coder_level 3] def last (c : Config) (s paid : State) (f : Frame) : Option (Frame × Port) := do
  let (h,.delivered) ← close c s f | none
  let (begun,.ready t) := beginTurn h f.obj.value c.limit c.limit | none
  let (prepared,v) ← prepare begun t
  guard (viewOK prepared v)
  let (sent,a) ← send prepared t v true true
  guard (attemptOK sent t a)
  -- Stable pre-send goal-only scope, not recomputed from the stopped goal.
  let grant := (Continuation.tools s).contains .update
  let r := Value.toolReply sent.turns
  let (result,calls) ← acceptTools sent t v r grant
  let held ← act sent t calls grant false .accepted
  let ran ← act sent t calls grant true held
  let (endHost,answer) ← finalTool sent t result ran grant paid
  let n := f.answer.visit + 3
  return (⟨endHost,f.obj,⟨n,t⟩,⟨n+9,v⟩,⟨n+11,a⟩,⟨n+13,r⟩,⟨n+14,r⟩,
    ⟨n+15,result⟩,⟨n+18,answer⟩⟩,⟨n+15,calls⟩)

-- Relative to a plain second turn, only the reply kind, result kind and
-- FinishTurn offset change. Reserve and Perform add no new ticket.
@[coder_level 0] def ending (limit : Nat) : Frame :=
  {expected limit 1 with
    decoded := ⟨34,.toolReply 2⟩, accepted := ⟨35,.toolReply 2⟩,
    result := ⟨36,.toolResult 2⟩, answer := ⟨39,.answer 2⟩}

@[coder_level 3] theorem built {paid : State} (room : 1 < c.limit)
    (go : close c s (expected c.limit 0) = some (idle 1 c.limit,.delivered))
    (active : s.goal.status = .active) (stop : paid.goal.status ≠ .active) :
    last c s paid (expected c.limit 0) = some (ending c.limit,⟨36,.calls 2⟩) := by
  rw [last,go,(Continuation.scope s active).1]
  simp [idle,beginTurn,Nat.not_le_of_gt room,prepare,live,viewOK,send,attemptOK,acceptTools,
    act,finalTool,finish,guard,ending,expected,stop]

-- The exact same normalized pair drives handle issuance, the reserved
-- settlement proof and ticket denial. No proposed third send on the VM.
@[coder_level 4] theorem joint {u : Receipt} {events : List VisitTrail.Event}
    (o : Lineage.Origin) (range : VisitFuel.Range c) (ok : Admissible c)
    (cap : ∀ m ∈ c.cap, 0 < m) (text : Selective.Ordinary .text r)
    (tool : Selective.Tool Selective.singleton u) (enabled : ¬ Progress.Denial c (first c r))
    (checked : VisitLink.accepts c VisitSettlement.report events = true) :
    let s := first c r
    let a := delivered c s 0 u
    let t := Turns.next c s a
    let f := expected c.limit 0
    let g := ending c.limit
    let h := {g.host with pendingView := none, delivery := none}
    start c.limit = some f ∧ Aligned c s 0 f ∧
    close c s f = some (idle 1 c.limit,.delivered) ∧
    (∃ w, Continuation.Issued c s a [] w t) ∧
    last c s t f = some (g,⟨g.result.visit,.calls 2⟩) ∧
    VisitSettlement.starts events "ask" = [f.ask.visit,g.ask.visit] ∧
    VisitSettlement.report[35]? = some (root g.result.visit "classify" "tools") ∧
    VisitSettlement.starts events "reserve" = [g.result.visit+1] ∧
    VisitSettlement.starts events "tools" = [g.result.visit+2] ∧
    VisitSettlement.starts events "finish" = [f.answer.visit,g.answer.visit] ∧
    VisitSettlement.starts events "final" = [f.answer.visit+1,g.answer.visit+1] ∧
    VisitSettlement.starts events "queue" = [f.answer.visit+2,g.answer.visit+2] ∧
    Lineage.Trace c o (.live (initial c),[]) (VisitSettlement.proposed events c o r u)
      (.live t,VisitSettlement.book o r u) ∧ VisitFuel.Certificate c t 2 true VisitSettlement.report ∧
    finishView g.host g.turn.value f.context.value = none ∧ publish g.host f.answer.value = false ∧
    close c t g = some (h,if c.limit ≤ 2 then .limit else .skip) ∧
    publish h g.answer.value = true ∧ (∀ obj, (queue c t h obj).2 = .invalid) ∧
    (∀ es, Continuation.Frozen c t (es.foldl (Progress.attempt c) t) ∧ Progress.count c t es = 0) := by
  intro s a t f g h
  have grant := initial_ticket range cap
  obtain ⟨_,_,ready,one⟩ := submit (r := r) ok grant
  have aligned : Aligned c s 0 f := ⟨ready,one,rfl⟩
  have go := (decision aligned).2.2.2.2.1.mpr (Progress.available c ready.1 ready.2.1 enabled)
  have route := (gate_iff ready one).mp go
  obtain ⟨cert,_,run,_⟩ := LiveBudget.joined o range ok grant text tool route checked
  obtain ⟨_,asks,reserve,tools,fin,view,q⟩ := VisitSettlement.positions checked
  obtain ⟨permit,_,room,_,_,_,inactive⟩ := VisitFuel.payment (r := u) ready route
  rw [one] at room
  have stop : t.goal.status ≠ .active := inactive tool.2
  obtain ⟨w,issued⟩ := (Continuation.available c s 0 u [] ready).mp permit
  have window : Continuation.Issued c s a [] w t := by
    change Continuation.Issued c s a [] w (PendingInputs.latched t []) at issued
    rw [show PendingInputs.latched t [] = t by simp [PendingInputs.latched]] at issued
    exact issued
  have exit : Path c t 1 40 [] (closeView 40 false) := .done (.inl stop)
  have sealed := terminal exit cert.1
  rw [cert.1] at sealed
  exact ⟨opened _ range.1,aligned,go,⟨w,window⟩,built room go permit.2.2.2.2.1 stop,asks,rfl,reserve,tools,
    fin,view,q,run,cert,rfl,rfl,sealed.1,sealed.2.1,sealed.2.2,window.stopped (.inr (.goal stop))⟩

-- The mixed fixture with one ticket still left, and a tighter two-turn
-- version: same checked report, but no adapter callback on the last queue.
@[coder_level 4] theorem witness (tight : Bool) :
    let c := {fixture 100 with limit := if tight then 2 else 3}
    let s := first c (measured .progress)
    let a := delivered c s 0 (measured .complete)
    let t := Turns.next c s a
    let g := ending c.limit
    (∃ w, Continuation.Issued c s a [] w t) ∧
    (start c.limit).bind (last c s t) = some (g,⟨36,.calls 2⟩) ∧
    t.goal.status = .complete ∧ t.goal.used = 54 ∧ t.tickets.left = (if tight then 0 else 1) ∧
    (close c t g).map Prod.snd = some (if tight then .limit else .skip) ∧
    ticket c t = none ∧ nativeTicket c t = none := by
  intro c s a t g
  have range : VisitFuel.Range c := by unfold VisitFuel.Range; cases tight <;> decide
  have ok : Admissible c := by simp [c,fixture,Admissible,Option.mem_def]
  have cap : ∀ m ∈ c.cap, 0 < m := by simp [c,fixture]
  have ready := (submit (r := measured .progress) ok (initial_ticket range cap)).2.2.1
  have enabled : ¬ Progress.Denial c s := by
    intro no
    have absent := (Progress.stopped c ready no).graph
    have present : (ticket c s).isSome = true := by cases tight <;> decide
    rw [absent] at present
    contradiction
  obtain ⟨startAt,_,_,issued,run,_,_,_,_,_,_,_,_,cert,_,_,done,_⟩ :=
    joint (c := c) (r := measured .progress) (u := measured .complete)
      (events := VisitLink.notifications c VisitSettlement.report) Mixed.origin range ok cap
      ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ enabled (by cases tight <;> decide)
  refine ⟨issued,?_,?_,?_,?_,?_,cert.2.2.2.2.1,cert.2.2.2.2.2.1⟩
  · rw [startAt,Option.bind_some]; exact run
  · cases tight <;> rfl
  · cases tight <;> rfl
  · cases tight <;> rfl
  · rw [done]; cases tight <;> rfl

-- A checked callback list cannot replace admission: enqueue at a live
-- settlement leaves those metadata checkable, but prevents the tool turn.
@[coder_level 4] theorem veto :
    let c := Demo.cfg
    let s := PendingInputs.latched Demo.s1 [.enqueue]
    let f := expected 3 0
    VisitLink.accepts c VisitSettlement.report (VisitLink.notifications c VisitSettlement.report) = true ∧
    Aligned c s 0 f ∧ (close c s f).map Prod.snd = some .skip ∧ (∀ t, last c s t f = none) ∧
    ticket c s = none ∧ nativeTicket c s = none ∧
    (∀ es, Continuation.Frozen c s (es.foldl (Progress.attempt c) s) ∧ Progress.count c s es = 0) := by
  intro c s f
  have a : Aligned c s 0 f :=
    ⟨Continuation.latch_settled c _ _ Demo.positive.2.2.1,rfl,rfl⟩
  obtain ⟨_,_,_,_,hit,same,_,_,freeze⟩ := decision a
  have denied : ticket c s = none := rfl
  exact ⟨by decide,a,rfl,fun _ => rfl,denied,same.trans denied,
    freeze (fun go => by have yes := hit.mp go; rw [denied] at yes; contradiction)⟩

@[coder_level 3] theorem controls :
    let h := pending 3 1
    let op := act h (.turn 2) (.calls 2)
    let endAt := finalTool h (.turn 2) (.toolResult 2)
    acceptTools h (.turn 2) (.view 2 2) (.reply 2) true = none ∧
    acceptTools h (.turn 2) (.view 2 2) (.toolReply 1) true = none ∧
    acceptTools h (.turn 2) (.view 2 2) (.toolReply 2) false = none ∧
    act h (.turn 2) (.calls 1) true false .accepted = none ∧
    act h (.turn 2) (.calls 1) true true .reserved = none ∧
    op true true .accepted = none ∧ op true false .reserved = none ∧
    op false false .accepted = none ∧ op false true .reserved = none ∧
    endAt .reserved true Demo.s2 = none ∧ endAt .performed false Demo.s2 = none ∧
    finalTool h (.turn 2) (.toolResult 1) .performed true Demo.s2 = none ∧
    endAt .performed true Demo.s1 = none ∧
    endAt .performed true Demo.s2 = some ((ending 3).host,.answer 2) := by decide

end Completion
end Coder.System.Handles
