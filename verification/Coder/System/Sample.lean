import Coder.System.PendingInputs
import Coder.System.VisitFuel

/-! The `goal_waiting` sample, not an atomic guard on HTTP dispatch.
The TUI consults the screen queue. With no screen, a successful nonblocking
receive transfers exactly the oldest available item to the pending deque.
An empty channel includes no receiver and an empty disconnected channel.
IDs denote occurrences, not text. No other consumer during this sample. -/
namespace Coder.System.Sample
open Session PendingInputs

@[coder_level 1] inductive Inbox
  | screen (lines : List Nat)
  | plain (pending channel : List Nat)
  deriving DecidableEq

@[coder_level 1] def contents : Inbox → List Nat
  | .screen lines => lines
  | .plain pending channel => pending ++ channel

@[coder_level 1] def check : Inbox → Bool × Inbox
  | .screen lines => (!lines.isEmpty, .screen lines)
  | .plain [] (x :: xs) => (true, .plain [x] xs)
  | .plain pending channel => (!pending.isEmpty, .plain pending channel)

@[coder_level 1] theorem stable (q : Inbox) :
    contents (check q).2 = contents q ∧ (check q).1 = !(contents q).isEmpty ∧
    check (check q).2 = check q := by
  cases q with
  | screen => exact ⟨rfl,rfl,rfl⟩
  | plain pending channel => cases pending <;> cases channel <;> exact ⟨rfl,rfl,rfl⟩

-- Include withdrawals before the decision. Only the current screen
-- snapshot, not a latch of every key ever pressed, inhibits the next turn.
@[coder_level 1] inductive Change
  | arrive (id : Nat)
  | withdrawn (index : Nat)
  | sample

@[coder_level 1] def apply (q : Inbox) : Change → Inbox
  | .sample => (check q).2
  | .arrive id => match q with
    | .screen lines => .screen (lines ++ [id])
    | .plain pending channel => .plain pending (channel ++ [id])
  | .withdrawn i => match q with
    | .screen lines => .screen (lines.eraseIdx i)
    | .plain .. => q

@[coder_level 0] def visible : Inbox → Bool
  | .screen _ => true
  | .plain .. => false

@[coder_level 1] def update (tui : Bool) (xs : List Nat) : Change → List Nat
  | .sample => xs
  | .arrive id => xs ++ [id]
  | .withdrawn i => if tui then xs.eraseIdx i else xs

@[coder_level 2] theorem history (q : Inbox) (es : List Change) :
    let t := es.foldl apply q
    let xs := es.foldl (update (visible q)) (contents q)
    visible t = visible q ∧ contents t = xs ∧ contents (check t).2 = xs ∧
    (check t).1 = !xs.isEmpty := by
  have step (q : Inbox) (e : Change) : visible (apply q e) = visible q ∧
      contents (apply q e) = update (visible q) (contents q) e := by
    cases q with
    | screen => cases e <;> exact ⟨rfl,rfl⟩
    | plain a b => cases e <;> cases a <;> cases b <;> simp [apply,visible,update,contents,check]
  induction es generalizing q with
  | nil => exact ⟨rfl,rfl,(stable q).1,(stable q).2.1⟩
  | cons e es ih =>
    simpa only [List.foldl_cons,(step q e).1,(step q e).2] using ih (apply q e)

-- This is a projection of *presence at the decision*, not an event log
-- of keystrokes. A withdrawn line does not send a Session.enqueue.
@[coder_level 2] def sampled (q : Inbox) (s : State) : State :=
  if (check q).1 then {s with queued := true} else s

@[coder_level 3] theorem settled (c : Config) {s : State} {v : Nat}
    (h : Delivery.Settled c ⟨s,v⟩) (q : Inbox) :
    Delivery.Settled c ⟨sampled q s,v⟩ ∧
    ((sampled q s).queued = false ↔ s.queued = false ∧ contents q = []) ∧
    (sampled q s).bill = s.bill ∧ (sampled q s).goal = s.goal ∧
    (sampled q s).cancelled = s.cancelled ∧ (sampled q s).tickets = s.tickets := by
  unfold sampled
  rw [(stable q).2.1]
  cases e : contents q with
  | nil => exact ⟨h,by simp,rfl,rfl,rfl,rfl⟩
  | cons =>
    refine ⟨⟨.next h.1 (show (machine c).step s .enqueue {s with queued := true} from rfl),h.2⟩,?_,rfl,rfl,rfl,rfl⟩
    simp

@[coder_level 3] theorem decision (c : Config) {s : State} {v : Nat}
    (h : Delivery.Settled c ⟨s,v⟩) (q : Inbox) :
    let t := sampled q s
    ticket c t = nativeTicket c t ∧
    ((ticket c t).isSome = true ↔
      s.goal.status = .active ∧ 0 < s.tickets.left ∧ s.queued = false ∧
      contents q = [] ∧ s.cancelled = false ∧ Spending.policy c.cap (spent s) = .allow) := by
  intro t
  obtain ⟨ready,queue,bill,goal,cancel,_⟩ := settled c h q
  have owner : (sampled q s).view = some c.owner := by
    have join := ((safe c).reachable ready.1).2.2
    have idle : (sampled q s).pending = false := ready.2.1
    have prior : 0 < (sampled q s).bill.calls := ready.2.2
    simpa [idle,Nat.ne_of_gt prior] using join.2.2.1
  have fuel : s.bill.calls < c.limit ↔ 0 < s.tickets.left := by
    have capacity := (VisitFuel.conserved h).1
    omega
  have route (b : Bool) : b = true ↔ Sigil.route SigilGoal.edges b = some .turn := by
    cases b <;> decide
  refine ⟨native_agrees c ready.1,?_⟩
  rw [Delivery.available c ready.1 ready.2.1 ready.2.2,route,SigilGoal.routes]
  simp only [gate,spent,owner,true_and,bill,goal,fuel,queue,cancel,and_assoc]

-- A host callback is possible exactly on an authorized sample. No
-- post-state validity argument can license a duplicate or an early ask.
@[coder_level 3] theorem callback (c : Config) {s : State} {v : Nat}
    (h : Delivery.Settled c ⟨s,v⟩) (q : Inbox) :
    let t := sampled q s
    ((∃ xs p, Execution (Delivery.host c ⟨t,v⟩) Delivery.records .pending xs p ∧
        (.ask,.sent) ∈ xs) ↔ (ticket c t).isSome = true) ∧
    ∀ xs p, Execution (Delivery.host c ⟨t,v⟩) Delivery.records .pending xs p →
      (.ask,.sent) ∈ xs → xs = Delivery.success c ⟨t,v⟩ ∧
      (xs.count (.ask,.sent) = 1) ∧
      ∃ l, ticket c t = some l ∧ fresh c t ∉ t.tickets.used ∧ l.left + 1 = t.tickets.left ∧
        (dispatched t l).view = none ∧ ∀ id, step c (dispatched t l) (.send id) = none := by
  intro t
  have ready := (settled c h q).1
  have grant (xs p) (run : Execution (Delivery.host c ⟨t,v⟩) Delivery.records .pending xs p)
      (sent : (.ask,.sent) ∈ xs) : (ticket c t).isSome = true := by
    obtain ⟨_,_,reach,hit⟩ := Turns.callback c _ (.start rfl) run sent
    obtain ⟨_,_,send,_⟩ := Delivery.send_authorized c _ ready reach hit
    obtain ⟨_,l,ok,_⟩ := Session.sent c send
    exact Option.isSome_iff_exists.mpr ⟨l,ok⟩
  refine ⟨⟨fun ⟨xs,p,run,sent⟩ => grant xs p run sent,?_⟩,?_⟩
  · intro ok
    obtain ⟨l,hit⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨⟨_,_,_,_,active,room,queue,cancel,cost⟩,_⟩ := ticket_spec c t l hit
    have allowed : SigilGoal.allowed t.goal (gate c t) = true := by
      simp [SigilGoal.allowed,gate,active,room,queue,cancel,cost]
    have host := Turns.enabled c t v (measured .progress) allowed
    exact ⟨_,_,host.1,host.2⟩
  · intro xs p run sent
    have order := Delivery.ordered_send c _ ready run sent
    obtain ⟨l,hit⟩ := Option.isSome_iff_exists.mp (grant xs p run sent)
    obtain ⟨_,fresh,used,_⟩ := ticket_spec c t l hit
    exact ⟨order,by rw [order]; rfl,l,hit,fresh,used,rfl,fun id => by simp [step,ticket,dispatched]⟩

-- Plain chat after the sender has closed, no stop signal. A read prefers
-- the pending deque. Bound the simulated reads independently of output.
@[coder_level 1] def read : Inbox → Option (Nat × Inbox)
  | .plain (x :: xs) ys => some (x,.plain xs ys)
  | .plain [] (y :: ys) => some (y,.plain [] ys)
  | _ => none

@[coder_level 1] def drain : Nat → Inbox → List Nat × Inbox
  | 0, q => ([],q)
  | n+1, q => match read q with
    | none => ([],q)
    | some (x,t) => let (xs,u) := drain n t; (x :: xs,u)

@[coder_level 2] theorem ordered (n : Nat) (xs ys : List Nat) (enough : xs.length + ys.length ≤ n) :
    drain n (.plain xs ys) = (xs ++ ys,.plain [] []) := by
  induction n generalizing xs ys with
  | zero => simp at enough; simp [drain,enough]
  | succ n ih =>
    cases xs with
    | cons x xs => simp [drain,read,ih xs ys (by simp at enough; omega)]
    | nil =>
      cases ys with
      | nil => rfl
      | cons y ys => simp [drain,read,ih [] ys (by simpa using enough)]

@[coder_level 2] theorem retained (xs ys : List Nat) :
    let q := Inbox.plain xs ys
    let again := check (check q).2
    drain (contents q).length again.2 = (contents q,.plain [] []) ∧
    (again.1 = false ↔ xs = [] ∧ ys = []) := by
  intro q again
  have final : drain (contents q).length (check q).2 = (contents q,.plain [] []) := by
    rw [← (stable q).1]
    cases xs <;> cases ys <;> exact ordered _ _ _ (by simp [q,check,contents] <;> omega)
  rw [show again = check q from (stable q).2.2]
  exact ⟨final,by simp [(stable q).2.1,q,contents]⟩

-- Latched inputs delivered to the run are not the same as a draft that
-- was withdrawn before the sample. Neither can change a matching debit.
@[coder_level 3] theorem after_reply (c : Config) {s p : State} {id : Sigil.Visit}
    (live : Reachable (machine c) s) (sent : step c s (.send id) = some p)
    (signals : List Input) (r : Receipt) (q : Inbox) (es : List Change) (v : Nat) :
    let after := es.foldl apply q
    let w := latched p signals
    let u := posted c w r
    let t := sampled after u
    let xs := es.foldl (update (visible q)) (contents q)
    let bill := Accounting.record s.bill r.call
    step c w (.post id r) = some u ∧ Outcome c s id signals r u ∧
    contents (check after).2 = xs ∧ t.bill = bill ∧ ticket c t = nativeTicket c t ∧
    ((∃ events phase, Execution (Delivery.host c ⟨t,v⟩) Delivery.records .pending events phase ∧
        (.ask,.sent) ∈ events) ↔
      (Goal.settle p.goal r.amount r.update).status = .active ∧
      0 < p.tickets.left ∧ signals = [] ∧ xs = [] ∧
      Spending.policy c.cap (Accounting.publish bill.priced (bill.cost + bill.extra)) = .allow) := by
  intro after w u t xs bill
  obtain ⟨post,out⟩ := settlement c live sent signals r
  have ready := out.settled v
  obtain ⟨both,ok⟩ := decision c ready after
  have queue := history q es
  have same : t.bill = bill := (settled c ready after).2.2.1.trans out.ledger
  have idle : (u.queued = false ∧ u.cancelled = false) ↔ signals = [] := by
    rw [out.queued,out.cancelled]
    cases signals with
    | nil => simp
    | cons a as => cases a <;> simp
  refine ⟨post,out,queue.2.2.1,same,both,(callback c ready after).1.trans (ok.trans ?_)⟩
  rw [← idle,show contents after = xs from queue.2.1]
  have ledger : spent u = Accounting.publish bill.priced (bill.cost + bill.extra) := by
    unfold spent; rw [out.ledger]
  rw [ledger]
  change (_ ∧ 0 < p.tickets.left ∧ u.queued = false ∧ xs = [] ∧ u.cancelled = false ∧ _) ↔ _
  simp only [u,posted,w,latched,and_assoc,and_left_comm,and_comm]

-- Same settled reply and allowance. Removing a line from the screen
-- restores eligibility; merely observing a channel twice never does.
@[coder_level 4] theorem witnesses :
    let c := fixture 100
    let s := initial c
    let id := fresh c s
    let p := dispatched s ⟨c.limit - 1,[id]⟩
    let r := measured .progress
    let t := posted c p r
    let held := Inbox.plain [] [7,7,9]
    let withdrawn := apply (.screen [7]) (.withdrawn 0)
    Reachable (machine c) s ∧ step c s (.send id) = some p ∧
    t.goal.used = 27 ∧ t.bill.calls = 1 ∧
    Turns.Delivered c (sampled withdrawn t) ⟨17,Delivery.success c ⟨t,17⟩,r⟩ ∧
    Blocked c (sampled (.screen [7]) t) ∧ Blocked c (sampled (check held).2 t) ∧
    drain 3 (check (check held).2).2 = ([7,7,9],.plain [] []) ∧
    (let u := posted c (latched p [.cancel]) r
     Outcome c s id [.cancel] r u ∧ u.bill = t.bill ∧ Blocked c (sampled withdrawn u)) := by
  intro c s id p r t held withdrawn
  have init : Reachable (machine c) s :=
    .start ⟨rfl,by simp [c,fixture,Admissible,Option.mem_def]⟩
  have send : step c s (.send id) = some p := rfl
  have ready : Delivery.Settled c ⟨t,17⟩ := (settlement c init send [] r).2.settled 17
  have deny (q : Inbox) (nonempty : (check q).1 = true) : Blocked c (sampled q t) := by
    apply inhibited c (settled c ready q).1
    left; simp [sampled,nonempty]
  have stop := (settlement c init send [.cancel] r).2
  exact ⟨init,send,rfl,rfl,Turns.enabled c t 17 r rfl,deny _ rfl,deny _ rfl,
    rfl,stop,rfl,stop.denied (by decide)⟩

@[coder_level 0] def pending : Inbox → Nat
  | .plain xs _ => xs.length
  | _ => 0

@[coder_level 2] def row (q : Inbox) (i : Nat) : List Nat :=
  let a := check q
  let b := check a.2
  let (lines,t) := drain ((contents q).length + 1) b.2
  let c := check t
  [i,a.1.toNat,pending a.2,b.1.toNat,pending b.2] ++ lines ++ [c.1.toNat,pending c.2]

@[coder_level 0] def cases : List Inbox :=
  [.plain [] [],.plain [] [7,9],.plain [4,5] [7,9],.plain [] [7,7,9],.plain [4] []]

end Coder.System.Sample

open Coder.System.Sample in
@[coder_level 2] def Coder.channelSample := cases.zipIdx.map fun (q,i) => row q i
