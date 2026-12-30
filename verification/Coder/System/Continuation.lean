import Coder.System.PendingDraft
import Coder.System.Progress
import Coder.System.TurnReplay

/-! Full, fresh, no shell. A continuation is a delivered host window on an
already submitted session. Inputs below are sampled *after* that send;
normalized replies and already billed amounts are supplied, not inferred.
A stopped settled state and a stopped request still awaiting its post are
intentionally different. No transition here models time or physical I/O. -/
namespace Coder.System.Continuation
open Session PendingInputs

variable (c : Config)

-- In particular, a stop excludes a successful reminder even on a host
-- prefix that never got as far as asking. A host may still report a skip.
@[coder_level 3] theorem no_note {s : State} (ready : Delivery.Settled c ⟨s,0⟩)
    (stop : Progress.Denial c s) (v owner : Nat) {es q}
    (trace : Execution (Delivery.host c ⟨s,v⟩) Delivery.records .pending es q) :
    (.deliver owner,.reminder) ∉ es := by
  let w : Delivery.Window := ⟨s,v⟩
  have h : Delivery.Settled c w := ready
  have exclude {a b xs} (reach : Reachable (Delivery.host c w) a)
      (run : Execution (Delivery.host c w) Delivery.records a xs b) :
      (.deliver owner,.reminder) ∉ xs := by
    induction run with
    | nil => simp
    | @cons a e b rest z hit _ ih =>
      simp only [Delivery.records,List.singleton_append,List.mem_cons]
      rintro (rfl | later)
      · have ok := (Delivery.refines c w h).dispatch (Delivery.protocol_safe c w h) reach hit
        obtain ⟨_,_,permit,_⟩ := ok
        exact (Progress.stopped c ready stop).permit _ permit
      · exact ih (.next reach hit) later
  exact exclude (.start rfl) trace

-- The only possible successful events in a closed suffix are inputs.
@[coder_level 0] def input : Event → Option Input
  | .enqueue => some .enqueue
  | .cancel => some .cancel
  | _ => none

@[coder_level 2] theorem latch_denial (s : State) (xs : List Input)
    (stop : Progress.Denial c s) : Progress.Denial c (latched s xs) := by
  cases stop with
  | goal h => exact .goal h
  | queued h => exact .queued (by simp [latched,h])
  | cancelled h => exact .cancelled (by simp [latched,h])
  | turns h => exact .turns h
  | spending h => exact .spending h

@[coder_level 2] theorem latch_settled (s : State) (xs : List Input)
    (h : Delivery.Settled c ⟨s,0⟩) : Delivery.Settled c ⟨latched s xs,0⟩ :=
  ⟨PendingInputs.reachable c h.1 ((endpoint c s xs _).mpr rfl),h.2⟩

@[coder_level 2] theorem only_inputs (s : State) (es : List Event)
    (h : Delivery.Settled c ⟨s,0⟩) (stop : Progress.Denial c s) :
    es.foldl (Progress.attempt c) s = latched s (es.filterMap input) ∧
    Progress.count c s es = 0 := by
  induction es generalizing s with
  | nil => simp [latched,Progress.count]
  | cons e es ih =>
    have send := (Progress.stopped c h stop).send
    have idle : s.pending = false := h.2.1
    have enqueue := ih (latched s [.enqueue]) (latch_settled c s _ h) (latch_denial c s _ stop)
    have cancel := ih (latched s [.cancel]) (latch_settled c s _ h) (latch_denial c s _ stop)
    cases e with
    | send id => simpa [Progress.count,Progress.attempt,List.filterMap_cons,input,send] using ih s h stop
    | post id r => simpa [Progress.count,Progress.attempt,List.filterMap_cons,input,step,idle] using ih s h stop
    | enqueue => simpa [Progress.count,Progress.attempt,input,step,Progress.productive,latched] using enqueue
    | cancel => simpa [Progress.count,Progress.attempt,input,step,Progress.productive,latched] using cancel

@[coder_invariant, coder_level 3] structure Frozen (s t : State) : Prop where
  settled : Delivery.Settled c ⟨t,0⟩
  goal : t.goal = s.goal
  bill : t.bill = s.bill
  tickets : t.tickets = s.tickets
  kept : s.queued = true → t.queued = true
  stopped : ∀ v, Progress.Stopped c t v
  noPost : ∀ id r, step c t (.post id r) = none
  noReminder : ∀ v owner es q, Execution (Delivery.host c ⟨t,v⟩) Delivery.records .pending es q →
    (.deliver owner,.reminder) ∉ es
  noReplay : ∀ graph os js r, advance c graph ⟨t,os,js⟩ r = ⟨t,os,js⟩

@[coder_level 3] theorem freeze {s : State} (ready : Delivery.Settled c ⟨s,0⟩)
    (stop : Progress.Denial c s) (es : List Event) :
    Frozen c s (es.foldl (Progress.attempt c) s) ∧ Progress.count c s es = 0 := by
  obtain ⟨eq,zero⟩ := only_inputs c s es ready stop
  rw [eq]
  let xs := es.filterMap input
  have settled := latch_settled c s xs ready
  have deny := latch_denial c s xs stop
  have halted := Progress.stopped c settled deny
  refine ⟨⟨settled,rfl,rfl,rfl,fun h => by simp [latched,h],fun v => Progress.stopped c settled deny,
    ?_,fun v owner _ _ => no_note c settled deny v owner,?_⟩,zero⟩
  · have idle : (latched s xs).pending = false := settled.2.1
    intro id r
    change step c (latched s xs) (.post id r) = none
    simp [step,idle]
  · intro graph os js r
    change advance c graph ⟨latched s xs,os,js⟩ r = ⟨latched s xs,os,js⟩
    simp [advance,halted.graph,halted.native]

-- A text chunk has an opaque identity. The option here represents a
-- cancellation or one enqueue, not a possibly absent model receipt.
@[coder_level 0] def latch : Option Nat → Input
  | none => .cancel
  | some _ => .enqueue

@[coder_level 0] def text (xs : List (Option Nat)) := (xs.filterMap id).map Draft.Part.text

@[coder_level 0] theorem has_text (xs : List (Option Nat)) :
    (.enqueue ∈ xs.map latch ↔ text xs ≠ []) ∧ (text xs).any Draft.image = false := by
  induction xs with
  | nil => simp [text]
  | cons a xs ih => cases a <;> simp [text,latch,Draft.image] at ih ⊢ <;> simp_all

@[coder_level 3] theorem keep_text {s u : State} {k : Sigil.Visit} {r : Receipt}
    (xs : List (Option Nat)) (out : Outcome c s k (xs.map latch) r u) :
    let h := routeDraft u (text xs)
    (u.queued = true ↔ text xs ≠ []) ∧ h.editor ++ h.ordinary = text xs ∧
    (if none ∈ xs then h.editor = text xs ∧ h.ordinary = []
     else h.editor = [] ∧ h.ordinary = text xs) := by
  have queue : u.queued = true ↔ text xs ≠ [] := by rw [out.queued,decide_eq_true_eq,(has_text xs).1]
  have cancel : .cancel ∈ xs.map latch ↔ none ∈ xs := by
    rw [List.mem_map]
    constructor
    · rintro ⟨a,h,e⟩; cases a <;> simp [latch] at e <;> assumption
    · exact fun h => ⟨none,h,rfl⟩
  refine ⟨queue,(retainedDraft _ _).1,?_⟩
  by_cases empty : text xs = []
  · simp [empty,routeDraft,Draft.enter,Draft.restore]
  · have routed := (queue_handoff c out ((has_text xs).1.mpr empty) _ (has_text xs).2).2.2
    simpa only [cancel] using routed

-- The actual Replay.advance branch uses this exact no-shell offer. A count
-- of two by itself would not rule out substituting a shell for goal.read.
@[coder_level 1] def tools (s : State) := SigilGoal.offer (s.goal.status == .active) false

@[coder_level 1] theorem scope (s : State) (active : s.goal.status = .active) :
    tools s = [.read,.update] ∧
    ∀ batch, SigilGoal.Tool.shell ∈ batch → SigilGoal.accepts (tools s) batch = false := by
  have same : tools s = [.read,.update] := by simp [tools,active,SigilGoal.offer]
  refine ⟨same,fun batch present => Bool.eq_false_iff.mpr ?_⟩
  intro yes
  have bad := List.all_eq_true.mp yes .shell present
  rw [same] at bad
  contradiction

@[coder_level 0] def log (rs : List Turns.Round) : List Nat :=
  [10,20] ++ rs.flatMap fun _ => [30,20]

@[coder_level 0] theorem single_user (rs : List Turns.Round) : (log rs).count 10 = 1 := by
  induction rs with
  | nil => rfl
  | cons _ _ ih => simpa [log,List.count_append] using ih

@[coder_level 3] def first (r : Receipt) : Trace := advance c true {state := initial c} r

@[coder_level 3] def play (graph : Bool) (r : Receipt) (rs : List Turns.Round) : Trace :=
  (rs.map Turns.Round.receipt).foldl (advance c graph) (advance c graph {state := initial c} r)

-- The one user entry belongs to submission. Derive the first ticket from
-- the launch domain; no ticket, post or favorable response is postulated.
@[coder_level 3] theorem seed (r : Receipt) (ok : Admissible c) (room : 0 < c.limit)
    (cap : ∀ n ∈ c.cap, 0 < n) :
    let t := first c r
    Delivery.Settled c ⟨t.state,0⟩ ∧ t.state.bill = Accounting.record {} r.call ∧
    t.offers = [2] ∧ t.journal = [10,20] ∧ tools (initial c) = [.read,.update] ∧
    ∀ graph, advance c graph {state := initial c} r = t := by
  have reach : Reachable (machine c) (initial c) := .start ⟨rfl,ok⟩
  have allow : Spending.policy c.cap (spent (initial c)) = .allow :=
    (Spending.allowed_iff ..).mpr fun n mem => ⟨0,rfl,cap n mem⟩
  have openGate : ¬Progress.Denial c (initial c) := by
    intro h
    cases h with
    | spending no => exact no allow
    | turns full => exact Nat.not_le_of_gt room full
    | goal dead => exact dead rfl
    | queued q => contradiction
    | cancelled x => contradiction
  obtain ⟨l,hit⟩ := Option.isSome_iff_exists.mp (Progress.available c reach rfl openGate)
  have send : step c (initial c) (.send (fresh c (initial c))) = some (dispatched (initial c) l) := by
    simp [step,hit]
  have done := (settlement c reach send [] r).2
  have eq : first c r = ⟨posted c (dispatched (initial c) l) r,[2],[10,20]⟩ := by
    have post : step c (dispatched (initial c) l) (.post (fresh c (initial c)) r) =
        some (posted c (dispatched (initial c) l) r) := by simp [step,dispatched,fresh]
    simp only [first,advance,hit,ite_true,post]
    rfl
  have both (graph : Bool) : advance c graph {state := initial c} r = first c r := by
    simp [first,advance,native_agrees c reach]
  refine ⟨?_,?_,?_,?_,rfl,both⟩ <;> rw [eq]
  · exact done.settled 0
  · rfl

@[coder_invariant, coder_level 4] structure Prefix (r : Receipt) (rs : List Turns.Round)
    (s : State) : Prop where
  ready : Delivery.Settled c ⟨s,0⟩
  objective : s.goal.objective = c.objective
  budget : s.goal.budget = c.budget
  bill : s.bill = (r.call :: rs.map (fun a => a.receipt.call)).foldl Accounting.record {}
  serial : s.bill.calls = 1 + rs.length
  left : s.tickets.left + (1 + rs.length) = c.limit
  replay : ∀ graph, play c graph r rs = ⟨s,[2] ++ rs.map (fun _ => 2),log rs⟩
  users : ∀ graph, (play c graph r rs).journal.count 10 = 1

@[coder_level 4] theorem prefix_ok (r : Receipt) (rs : List Turns.Round) (v : Nat)
    (ok : Admissible c) (room : 0 < c.limit) (cap : ∀ n ∈ c.cap, 0 < n)
    (chain : Turns.Chain c (first c r).state v rs) :
    Prefix c r rs (rs.foldl (Turns.next c) (first c r).state) := by
  let s := rs.foldl (Turns.next c) (first c r).state
  obtain ⟨start,bill,offers,journal,_,both⟩ := seed c r ok room cap
  obtain ⟨settled,_,calls,_,paid,_⟩ := Turns.history c _ v rs start chain
  have endAt : Delivery.Settled c ⟨s,0⟩ := settled
  obtain ⟨goal,⟨_,total⟩,_,size,_⟩ := (safe c).reachable endAt.1
  have one : (first c r).state.bill.calls = 1 := by rw [bill]; rfl
  have serial : s.bill.calls = 1 + rs.length := calls.trans (by rw [one])
  have replay (graph : Bool) : play c graph r rs = ⟨s,[2] ++ rs.map (fun _ => 2),log rs⟩ := by
    rw [play,both graph,Turns.replay c _ v rs start chain graph,offers,journal]
    rfl
  refine ⟨endAt,goal.1,goal.2.1,?_,serial,?_,replay,fun graph => ?_⟩
  · rw [paid,bill]; rfl
  · have idle : s.pending = false := endAt.2.1
    change s.tickets.left + (1 + rs.length) = c.limit
    simpa [size,idle,serial] using total
  · rw [replay]; exact single_user rs

@[coder_level 2] theorem inhibitor {s u : State} {id : Sigil.Visit} {xs : List Input}
    {r : Receipt} (out : Outcome c s id xs r u) (someInput : xs ≠ []) : Progress.Denial c u := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    cases x with
    | enqueue => exact .queued (out.queued.trans (by simp))
    | cancel => exact .cancelled (out.cancelled.trans (by simp))

-- The send has already happened. Inhibitors prevent another send but
-- do not disqualify the reserved post. The waiting ledger is pre-reply.
@[coder_invariant, coder_level 3] structure Issued (s : State) (r : Turns.Round)
    (xs : List (Option Nat)) (w u : State) : Prop where
  delivered : Turns.Delivered c s r
  order : r.events = Delivery.success c ⟨s,r.view⟩
  authority : Permit c s (.send (fresh c s))
  priorView : s.view = some c.owner
  run : Runs c s (.send (fresh c s) :: (xs.map latch).map Input.event) w
  waiting : Waiting c s (fresh c s) (xs.map latch) w
  goal : w.goal = {s.goal with turn := s.goal.turn + 1}
  view : w.view = none
  scopeKept : tools s = tools (initial c) ∧ tools w = [.read,.update] ∧
    ∀ batch, SigilGoal.Tool.shell ∈ batch → SigilGoal.accepts (tools w) batch = false
  freshKey : fresh c s ∉ s.tickets.used ∧ w.tickets.used = fresh c s :: s.tickets.used
  debit : w.tickets.left + 1 = s.tickets.left
  before : spent w = spent s ∧ w.estimated = s.estimated
  exclusive : ∀ id other, step c w (.send id) = none ∧
    (step c w (.post id other) = some (posted c w other) ↔ id = fresh c s) ∧
    (id ≠ fresh c s → step c w (.post id other) = none)
  permitPost : Permit c w (.post (fresh c s) r.receipt)
  post : step c w (.post (fresh c s) r.receipt) = some u
  outcome : Outcome c s (fresh c s) (xs.map latch) r.receipt u
  unchanged : u.goal.objective = s.goal.objective ∧ u.goal.budget = s.goal.budget ∧
    u.tickets = w.tickets ∧ u.goal.turn = w.goal.turn
  floor : s.bill.cost + s.bill.extra + max (r.receipt.charge.getD 0) (r.receipt.quote.getD 0) ≤
    u.bill.cost + u.bill.extra
  draft : let h := routeDraft u (text xs)
          (u.queued = true ↔ text xs ≠ []) ∧ h.editor ++ h.ordinary = text xs ∧
          (if none ∈ xs then h.editor = text xs ∧ h.ordinary = []
           else h.editor = [] ∧ h.ordinary = text xs)
  stopped : xs ≠ [] ∨ Progress.Denial c u → ∀ es,
    Frozen c u (es.foldl (Progress.attempt c) u) ∧ Progress.count c u es = 0
  replay : ∀ graph os js,
    let t := advance c graph ⟨s,os,js⟩ r.receipt
    latched t.state (xs.map latch) = u ∧ t.offers = os ++ [(tools s).length] ∧
    t.journal = js ++ [30,20] ∧ t.journal.count 10 = js.count 10

@[coder_level 3] theorem issue (s : State) (r : Turns.Round) (xs : List (Option Nat))
    (ready : Delivery.Settled c ⟨s,r.view⟩) (host : Turns.Delivered c s r) :
    ∃ w, Issued c s r xs w (latched (Turns.next c s r) (xs.map latch)) := by
  obtain ⟨order,permit,l,grant,_,send,post,_⟩ := Turns.admitted c s r ready host
  have ⟨_,new,_,prior,active,_⟩ := permit
  obtain ⟨_,cost,used⟩ := (ticket_spec c s l grant).2
  have owner := prior.resolve_left (Nat.ne_of_gt ready.2.2)
  let w := latched (dispatched s l) (xs.map latch)
  obtain ⟨steps,wait⟩ := waiting c ready.1 send (xs.map latch)
  obtain ⟨paid,out⟩ := settlement c ready.1 send (xs.map latch) r.receipt
  have permission : Permit c w (.post (fresh c s) r.receipt) :=
    (safe c).dispatch wait.reach (show (machine c).step w (.post (fresh c s) r.receipt) _ from paid)
  have eq : Turns.next c s r = posted c (dispatched s l) r.receipt := by
    simp [Turns.next,advance,grant,post]
  rw [eq]
  refine ⟨w,host,order,permit,owner,.cons (e := .send (fresh c s)) send steps,wait,rfl,rfl,
    ⟨(scope s active).1,scope w active⟩,⟨new,used⟩,cost,⟨rfl,rfl⟩,exclusive c wait,permission,
    paid,out,?_,?_,keep_text c xs out,?_,?_⟩
  · have keep := Goal.model_cannot_rewrite w.goal r.receipt.amount r.receipt.update
    have turn : (Goal.settle w.goal r.receipt.amount r.receipt.update).turn = w.goal.turn := by
      unfold Goal.settle; split <;> rfl
    exact ⟨keep.1,keep.2.1,rfl,turn⟩
  · exact protected_floor c w r.receipt
  · intro stop es
    apply freeze c (out.settled 0) _ es
    rcases stop with input | denied
    · exact inhibitor c out (by simpa using input)
    · exact denied
  · intro graph os js
    have old : s.bill.calls ≠ 0 := Nat.ne_of_gt ready.2.2
    have next : advance c graph ⟨s,os,js⟩ r.receipt =
        ⟨posted c (dispatched s l) r.receipt,os ++ [(tools s).length],js ++ [30,20]⟩ := by
      have native : nativeTicket c s = some l := (native_agrees c ready.1).symm.trans grant
      simp [advance,native,grant,post,old,tools]
    simp [next,List.count_append]

-- Conversely, a permitted continuation really has such a host window.
-- This is existence, not a claim that the host eventually schedules it.
@[coder_level 3] theorem available (s : State) (v : Nat) (reply : Receipt)
    (xs : List (Option Nat)) (ready : Delivery.Settled c ⟨s,v⟩) :
    let r := Turns.Round.mk v (Delivery.success c ⟨s,v⟩) reply
    Permit c s (.send (fresh c s)) ↔
      ∃ w, Issued c s r xs w (latched (Turns.next c s r) (xs.map latch)) := by
  intro r
  constructor
  · rintro ⟨_,_,_,_,active,room,queue,cancel,spend⟩
    have openGate : ¬ Progress.Denial c s := by
      intro deny
      cases deny <;> grind
    exact issue c s r xs ready (Turns.enabled c s v reply (Progress.gate_open c s openGate))
  · rintro ⟨_,h⟩
    exact h.authority

-- A position in a fresh history is chosen by a split, not by supplying
-- another session, budget, grant, visit key or spending base. The tail is
-- for identifying the position only, not replayed past intervening inputs.
@[coder_level 4] theorem joint (opening : Receipt) (v : Nat) (xs : List Turns.Round)
    (r : Turns.Round) (ys : List Turns.Round) (ok : Admissible c) (room : 0 < c.limit)
    (cap : ∀ n ∈ c.cap, 0 < n)
    (chain : Turns.Chain c (first c opening).state v (xs ++ r :: ys)) :
    let s := xs.foldl (Turns.next c) (first c opening).state
    Prefix c opening xs s ∧ r.view = v + xs.length ∧
    (∀ n, c.budget = some n → s.goal.used < n ∧
      Turns.note s.goal n = [1 + xs.length + 1,n - s.goal.used]) ∧
    ∀ arrivals, ∃ w, Issued c s r arrivals w (latched (Turns.next c s r) (arrivals.map latch)) ∧
      w.tickets.left + (1 + xs.length + 1) = c.limit ∧
      w.bill = (opening.call :: xs.map (fun a => a.receipt.call)).foldl Accounting.record {} := by
  intro s
  obtain ⟨before,after⟩ := Turns.split c _ v xs (r :: ys) chain
  have past := prefix_ok c opening xs v ok room cap before
  cases after with
  | cons view host _ =>
    refine ⟨past,view,?_,?_⟩
    · intro n budget
      obtain ⟨start,bill,_⟩ := seed c opening ok room cap
      obtain ⟨_,_,_,_,_,debit,_⟩ := Turns.history c _ v xs start before
      obtain ⟨_,_,bound,note⟩ := Turns.reminder c _ v xs r ys n budget start chain
      rw [← debit] at bound note
      rw [bill] at note
      exact ⟨bound,note⟩
    · intro arrivals
      obtain ⟨w,h⟩ := issue c s r arrivals past.ready host
      have left : s.tickets.left + (1 + xs.length) = c.limit := past.left
      refine ⟨w,h,?_,h.waiting.bill.trans past.bill⟩
      rw [← h.debit] at left
      omega

-- Match the inherited no-input controller replay to the real Session
-- run WITH interleaved input. Only its two latches need updating.
@[coder_level 4] theorem extend {s w u : State} {opening : Receipt} {rs : List Turns.Round}
    {r : Turns.Round} {xs : List (Option Nat)} (before : Prefix c opening rs s)
    (h : Issued c s r xs w u) (graph : Bool) :
    let t := play c graph opening (rs ++ [r])
    latched t.state (xs.map latch) = u ∧ t.offers = [2] ++ rs.map (fun _ => 2) ++ [2] ∧
    t.journal = log rs ++ [30,20] ∧ t.journal.count 10 = 1 ∧
    u.bill = Accounting.record ((play c graph opening rs).state.bill) r.receipt.call ∧
    u.goal.objective = c.objective ∧ u.goal.budget = c.budget ∧
    u.tickets.left + (1 + rs.length + 1) = c.limit := by
  have next : play c graph opening (rs ++ [r]) =
      advance c graph (play c graph opening rs) r.receipt := by simp [play,List.foldl_append]
  have counts : (tools s).length = 2 := by rw [h.scopeKept.1]; rfl
  have total := before.left
  rw [← h.debit] at total
  rw [next,before.replay]
  obtain ⟨state,offers,journal,users⟩ := h.replay graph ([2] ++ rs.map (fun _ => 2)) (log rs)
  rw [counts] at offers
  refine ⟨state,offers,journal,users.trans (single_user rs),h.outcome.ledger,
    h.unchanged.1.trans before.objective,h.unchanged.2.1.trans before.budget,?_⟩
  rw [h.unchanged.2.2.1]; omega

-- A queued input already visible *before* a window precludes issuing it.
-- Even an arbitrary later attempt schedule cannot consume that queued bit.
@[coder_level 3] theorem preempt {s : State} (ready : Delivery.Settled c ⟨s,0⟩)
    (xs : List Input) (queued : .enqueue ∈ xs) (es : List Event) :
    let q := latched s xs
    let t := es.foldl (Progress.attempt c) q
    Runs c s (xs.map Input.event) q ∧ Frozen c q t ∧ t.queued = true ∧
    t.bill = s.bill ∧ t.tickets = s.tickets ∧ ∀ r, ¬ Turns.Delivered c t r := by
  intro q t
  have bit : q.queued = true := by simp [q,latched,queued]
  have lock := (freeze c (latch_settled c s xs ready) (.queued bit) es).1
  refine ⟨(endpoint c s xs _).mpr rfl,lock,lock.kept bit,lock.bill,lock.tickets,?_⟩
  intro r host
  exact (lock.stopped r.view).callback _ _ host.1 host.2

namespace Demo

-- Charges and quotes are supplied in ledger units, not derived from token
-- counts. With four tickets only the price gate closes on the third reply.
@[coder_level 0] def cfg : Config := {fixture 100 with limit := 4, cap := some 7000}

@[coder_level 0] def paid (quote : Nat) : Receipt :=
  {measured .progress with charge := some 1000, quote := some quote}

@[coder_level 3] def a := (first cfg (paid 2000)).state
@[coder_level 1] def second : Turns.Round := ⟨17,Delivery.success cfg ⟨a,17⟩,paid 3000⟩
@[coder_level 3] def b := Turns.next cfg a second
@[coder_level 1] def third : Turns.Round := ⟨18,Delivery.success cfg ⟨b,18⟩,paid 2000⟩
@[coder_level 3] def d := Turns.next cfg b third

@[coder_level 4] theorem chain : Turns.Chain cfg a 17 [second,third] := by
  have two : Turns.Delivered cfg a second := Turns.enabled cfg a 17 (paid 3000) rfl
  have three : Turns.Delivered cfg b third := Turns.enabled cfg b 18 (paid 2000) rfl
  exact .cons rfl two (.cons rfl three .nil)

@[coder_level 4] theorem positive : Prefix cfg (paid 2000) [second] b ∧
    ∀ xs, ∃ w, Issued cfg b third xs w (latched d (xs.map latch)) ∧
      w.tickets.left = 1 ∧ w.bill = Accounting.record (Accounting.record {} (paid 2000).call)
        (paid 3000).call := by
  have h := joint cfg (paid 2000) 17 [second] third []
    (by simp [Admissible,cfg,fixture,Option.mem_def]) (by decide)
    (by simp [cfg,Option.mem_def]) chain
  refine ⟨h.1,fun xs => ?_⟩
  obtain ⟨w,issued,allowance,meter⟩ := h.2.2.2 xs
  change w.tickets.left + (1 + 1 + 1) = 4 at allowance
  exact ⟨w,issued,by omega,meter⟩

@[coder_level 4] theorem cap_stop (es : List Event) :
    Delivery.Settled cfg ⟨d,19⟩ ∧ d.goal.status = .active ∧ d.tickets.left = 1 ∧
    d.queued = false ∧ d.cancelled = false ∧ spent d = some 7000 ∧
    Frozen cfg d (es.foldl (Progress.attempt cfg) d) ∧ Progress.count cfg d es = 0 := by
  obtain ⟨_,h,_⟩ := positive.2 []
  have ready : Delivery.Settled cfg ⟨d,0⟩ := h.outcome.settled 0
  have deny : Spending.policy cfg.cap (spent d) ≠ .allow := by decide
  exact ⟨ready,rfl,rfl,rfl,rfl,rfl,freeze cfg ready (.spending deny) es⟩

-- The same second call is otherwise followed by a successful third one.
-- Repeated text and cancellation change no prior charge or ticket. A stale
-- first visit cannot replace this post, even though cancellation arrived.
@[coder_level 0] def arrivals : List (Option Nat) := [some 41,none,some 52,some 41]

@[coder_level 4] theorem interrupted (es : List Event) :
    let u := latched b (arrivals.map latch)
    (ticket cfg b).isSome = true ∧ (ticket cfg u).isSome = false ∧ u.goal.status = .active ∧
    u.bill = b.bill ∧ (routeDraft u (text arrivals)).editor = [.text 41,.text 52,.text 41] ∧
    ∃ w, Issued cfg a second arrivals w u ∧ w.queued = true ∧ w.cancelled = true ∧
      step cfg w (.post (key cfg 1) second.receipt) = none ∧
      step cfg w (.post (key cfg 2) second.receipt) = some u ∧
      Frozen cfg u (es.foldl (Progress.attempt cfg) u) := by
  intro u
  have h := joint cfg (paid 2000) 17 [] second [third]
    (by simp [Admissible,cfg,fixture,Option.mem_def]) (by decide)
    (by simp [cfg,Option.mem_def]) chain
  obtain ⟨w,issued,_⟩ := h.2.2.2 arrivals
  refine ⟨rfl,rfl,rfl,rfl,rfl,w,issued,issued.waiting.queued,issued.waiting.cancelled,?_,issued.post,
    (issued.stopped (.inl (by decide)) es).1⟩
  exact (issued.exclusive (key cfg 1) second.receipt).2.2 (by decide)

-- Neither zero remaining tickets nor a late cancellation invalidates the
-- last receipt. A separate uncapped run retains unknown spending as unknown.
@[coder_level 4] theorem last_ticket :
    let c := Delivery.config 2
    let start := (Delivery.answer 2 false).session
    let r := Turns.Round.mk 1 (Delivery.success c ⟨start,1⟩) (measured .complete)
    let u := latched (Turns.next c start r) [.cancel]
    ∃ w, Issued c start r [none] w u ∧ w.tickets.left = 0 ∧ w.cancelled = true ∧
      spent w = none ∧ u.bill.calls = 2 ∧ u.goal.status = .complete ∧
      ∀ id, step c u (.send id) = none := by
  intro c start r u
  have ready : Delivery.Settled c ⟨start,1⟩ := Delivery.witnesses.1
  have host : Turns.Delivered c start r := ⟨Delivery.witnesses.2.1,by simp [r,Delivery.success]⟩
  obtain ⟨w,h⟩ := issue c start r [none] ready host
  have one : start.tickets.left = 1 := rfl
  have debit := h.debit
  exact ⟨w,h,by omega,h.waiting.cancelled,h.before.1,rfl,rfl,
    (h.outcome.denied (by decide)).2.2.1⟩

-- Executable cross-check. Preserve the order of chunks; the text is not a
-- new user entry in the controller journal. Failure branches are distinct
-- from either success row. Sample the exact used key, not just its length.
@[coder_level 4] def row (graph : Bool) (xs : List (Option Nat)) : List Nat := Id.run do
  let t := play cfg graph (paid 2000) []
  let id := fresh cfg t.state
  let some send := step cfg t.state (.send id) | return [0]
  let wait := latched send (xs.map latch)
  let some u := step cfg wait (.post id second.receipt) | return [1]
  let replay := advance cfg graph t second.receipt
  let h := routeDraft u (text xs)
  let next := advance cfg graph {replay with state := u} third.receipt
  let some prior := spent wait | return [2]
  let some current := spent u | return [3]
  return [wait.goal.objective,wait.goal.turn,wait.tickets.left,wait.bill.calls,
    prior,wait.queued.toNat,wait.cancelled.toNat,
    (step cfg wait (.post (key cfg 1) second.receipt)).isSome.toNat,
    (step cfg wait (.send id)).isSome.toNat,u.bill.calls,u.goal.used,current,
    (step cfg u (.post id second.receipt)).isSome.toNat,next.state.bill.calls,
    (ticket cfg next.state).isSome.toNat,(nativeTicket cfg next.state).isSome.toNat,
    (SigilGoal.accepts (tools wait) [.read,.shell]).toNat,
    h.editor.length,h.ordinary.length] ++
    wait.tickets.used.flatMap (fun k => [k.run,k.frame,k.serial]) ++ replay.offers ++
    next.journal ++ (h.editor ++ h.ordinary).filterMap (fun | .text n => some n | _ => none)

@[coder_level 4] theorem checks (graph : Bool) :
    row graph [] = [8,2,2,1,2000,0,0,0,0,2,54,5000,0,3,0,0,0,0,0,
      42,17,2,42,17,1,2,2,10,20,30,20,30,20] ∧
    row graph [some 41,some 52,some 41] = [8,2,2,1,2000,1,0,0,0,2,54,5000,0,2,0,0,0,0,3,
      42,17,2,42,17,1,2,2,10,20,30,20,41,52,41] ∧
    row graph arrivals = [8,2,2,1,2000,1,1,0,0,2,54,5000,0,2,0,0,0,3,0,
      42,17,2,42,17,1,2,2,10,20,30,20,41,52,41] := by
  cases graph <;> decide

end Demo
end Coder.System.Continuation
