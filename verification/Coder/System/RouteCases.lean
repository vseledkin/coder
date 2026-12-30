import Coder.System.Route
import Coder.System.GoalResume

/-! Constructive controls for the borrowed, one-call text path. A proposed
pending state is not an authority: both edges below require a real ticket. -/
namespace Coder.System.RouteCases
open Session Handles HandlePath Route

variable {c : Config} {i : Nat} {s p : State} {r : Reply} {f : Frame}

@[coder_level 1] def debit (c : Config) (s : State) : Sigil.Ledger :=
  ⟨s.tickets.left - 1, fresh c s :: s.tickets.used⟩

@[coder_level 1] def sentState (c : Config) (s : State) := dispatched s (debit c s)

@[coder_level 1] theorem claim (go : (ticket c s).isSome = true) :
    ticket c s = some (debit c s) ∧ step c s (.send (fresh c s)) = some (sentState c s) := by
  obtain ⟨⟨n,vs⟩,hit⟩ := Option.isSome_iff_exists.mp go
  obtain ⟨_,_,fuel,used⟩ := ticket_spec c s _ hit
  have eq : debit c s = ⟨n,vs⟩ := by unfold debit; rw [← fuel,← used]; rfl
  exact ⟨by rw [eq]; exact hit,by simp [step,hit,sentState,eq]⟩

@[coder_level 3] theorem first (ok : Admissible c) (range : VisitFuel.Range c)
    (cap : ∀ m ∈ c.cap, 0 < m) (r : Reply) :
    Window c 0 (initial c) (sentState c (initial c)) r (expected c.limit 0) :=
  .first r ok (claim (initial_ticket range cap)).2 (opened _ range.1)

-- Preserve the exact queue endpoint, including its consumed token on denial.
@[coder_level 3] def outcome (c : Config) (p : State) (r : Reply) (f : Frame) :=
  queue c (observe c p r) (sealed f) f.obj.value

@[coder_level 3] theorem classify (w : Window c i s p r f) :
    (outcome c p r f).2 = if c.limit ≤ i+1 then .limit else callback c (observe c p r) := by
  rw [(align w).2.2.2.frame]
  simp only [outcome,queue,sealed,expected,Option.isSome_none,Bool.false_eq_true,ite_false,
    ne_eq,not_true_eq_false,ge_iff_le]
  split <;> first | rfl | (cases callback c (observe c p r) <;> rfl)

-- Keep both the five-mark path and resume equation, not just a fresh
-- window that happens to have the same index.
@[coder_level 3] structure Continue (c : Config) (i : Nat) (s p : State) (r : Reply)
    (f : Frame) (q : Reply) : Prop where
  current : Window c i s p r f
  delivered : (outcome c p r f).2 = .delivered
  authorized : Permit c (observe c p r) (.send (fresh c (observe c p r)))
  sendHit : step c (observe c p r) (.send (fresh c (observe c p r))) = some (sentState c (observe c p r))
  path : Run c (observe c p r) (.final f.host) (script c (observe c p r) i)
    (.sent (pending c.limit (i+1)) (expected c.limit (i+1)).ask.value
      (some (sentState c (observe c p r))))
  resumed : resume c (observe c p r) f = some (expected c.limit (i+1))
  later : Window c (i+1) (observe c p r) (sentState c (observe c p r)) q (expected c.limit (i+1))

@[coder_level 3] theorem advanceWindow (w : Window c i s p r f)
    (yes : (outcome c p r f).2 = .delivered) (q : Reply) : Continue c i s p r f q := by
  have a := (align w).2.2.2
  obtain ⟨_,_,_,_,ticketed,_,permit,delivered,_⟩ := decision a
  have grant := claim (ticketed.mp (delivered.mp yes))
  have path := (possible a _).mpr grant.1
  have resumed : resume c (observe c p r) f = some (expected c.limit (i+1)) := by
    obtain ⟨_,_,gateEq,_,_,_,target,_⟩ := source w
    have route := target.mp yes
    rw [gateEq] at route
    rw [a.frame]; exact next_frame a.settled a.calls route
  exact ⟨w,yes,permit.mp (delivered.mp yes),grant.2,path,resumed,.next q w path resumed⟩

@[coder_level 3] structure Refused (c : Config) (i : Nat) (s p : State) (r : Reply)
    (f : Frame) (reason : Result) : Prop where
  current : Window c i s p r f
  result : (outcome c p r f).2 = reason
  path : Run c (observe c p r) (.final f.host) [.finish f.turn.value f.context.value]
    (.halt (outcome c p r f).1 (.queue reason))
  spentSlot : Reentry.Spent (outcome c p r f).1
  denied : ticket c (observe c p r) = none
  noSend : ∀ v, step c (observe c p r) (.send v) = none
  closed : resume c (observe c p r) f = none

@[coder_level 3] theorem refuse {z : Result} (w : Window c i s p r f)
    (eq : (outcome c p r f).2 = z) (no : z ≠ .delivered) : Refused c i s p r f z := by
  obtain ⟨fin,closeHit,_,_,ticketed,_,_,delivered,_⟩ := decision (align w).2.2.2
  have pair : queue c (observe c p r) (sealed f) f.obj.value = ((outcome c p r f).1,z) := by
    rw [← eq]; rfl
  have none : ticket c (observe c p r) = none := by
    apply Option.isNone_iff_eq_none.mp
    apply Option.isSome_eq_false_iff.mp
    exact Bool.eq_false_iff.mpr fun h => no (eq.symm.trans (delivered.mpr (ticketed.mpr h)))
  refine ⟨w,eq,.cons (.finish fin) (.cons (.deny pair no) .nil),(source w).2.2.2.2.2.1,none,
    fun v => by simp [step,none],?_⟩
  change close c (observe c p r) f = some (outcome c p r f) at closeHit
  rw [resume,closeHit,show outcome c p r f = ((outcome c p r f).1,z) from pair]
  cases z <;> first | rfl | contradiction

-- The boolean route alone does not distinguish skip, limit and fault.
-- Reconstruct their priority from the very same raw observations.
@[coder_level 3] theorem priority (w : Window c i s p r f) :
    let k := readGate c s r (sealed f)
    let g := Goal.settle p.goal r.receipt.amount r.receipt.update
    (outcome c p r f).2 =
      if k.limit ≤ k.calls then .limit
      else if k.queued || g.status != .active then .skip
      else if k.cancelled || decide (Spending.policy k.cap k.spent ≠ .allow) then .fault
      else .delivered := by
  obtain ⟨_,_,gateEq,goalEq,_⟩ := source w
  dsimp only
  rw [classify w,gateEq,← goalEq]
  unfold gate callback
  simp only [(align w).2.2.2.calls]

@[coder_level 3] theorem second (ok : Admissible c) (range : VisitFuel.Range c)
    (cap : ∀ m ∈ c.cap, 0 < m) (r q : Reply)
    (active : (Goal.settle (sentState c (initial c)).goal r.receipt.amount r.receipt.update).status = .active)
    (room : 1 < c.limit) (quiet : r.signals = []) (empty : inboxLines r = [])
    (allow : Spending.policy c.cap (readGate c (initial c) r (sealed (expected c.limit 0))).spent = .allow) :
    Continue c 0 (initial c) (sentState c (initial c)) r (expected c.limit 0) q := by
  have w := first ok range cap r
  apply advanceWindow w
  obtain ⟨_,_,_,goalEq,_,_,_,go⟩ := source w
  apply go.mpr
  rw [goalEq]
  exact ⟨active,Nat.sub_pos_of_lt room,quiet,empty,allow⟩

namespace Controls

-- Already billed cents, or the original measured but unpriced fixture.
-- No tool-shaped update is supplied by a text answer.
@[coder_level 0] def cfg (limit budget cents : Nat) : Config :=
  {fixture budget with limit := limit, cap := some (cents * 10000000)}

@[coder_level 1] def text : Reply :=
  {receipt := GoalResume.billed .progress 1, inbox := .screen []}

@[coder_level 1] def queued : Reply := {text with changes := [.arrive 7,.sample]}
@[coder_level 1] def withdrawn : Reply := {queued with changes := queued.changes ++ [.withdrawn 0]}
@[coder_level 1] def unpriced : Reply := {text with receipt := measured .progress}

-- A single ordinary profile, with a one-parameter boundary for each stop.
@[coder_level 0] def regular := cfg 3 81 3

@[coder_level 3] theorem submission (r : Reply) :
    Window regular 0 (initial regular) (sentState regular (initial regular)) r (expected 3 0) :=
  first (by simp [Admissible,regular,cfg,fixture,Option.mem_def])
    ⟨by decide,by decide⟩ (by simp [regular,cfg,Option.mem_def]) r

@[coder_level 4] theorem waiting :
    inboxLines queued = [7] ∧ queued.signals = [] ∧
    Refused regular 0 (initial regular) (sentState regular (initial regular)) queued (expected 3 0) .skip := by
  refine ⟨rfl,rfl,refuse (submission queued) ?_ (by decide)⟩
  rw [priority (submission queued)]; rfl

@[coder_level 4] theorem cancel :
    let x := {text with signals := [.cancel]}
    Refused regular 0 (initial regular) (sentState regular (initial regular)) x (expected 3 0) .fault := by
  intro x
  apply refuse (submission x) _ (by decide)
  rw [priority (submission x)]; rfl

-- Withdrawal before the decision removes a screen line, not a signal
-- already latched in the pending session.
@[coder_level 4] theorem latched :
    let x := {withdrawn with signals := [.enqueue]}
    inboxLines x = [] ∧
    Refused regular 0 (initial regular) (sentState regular (initial regular)) x (expected 3 0) .skip := by
  intro x
  refine ⟨rfl,refuse (submission x) ?_ (by decide)⟩
  rw [priority (submission x)]; rfl

@[coder_level 4] theorem proceed {limit budget cents : Nat} (lo : 1 < limit)
    (hi : limit ≤ VisitFuel.maxTurns) (units : 27 < budget) (funds : 1 < cents) (q : Reply) :
    let c := cfg limit budget cents
    Continue c 0 (initial c) (sentState c (initial c)) withdrawn (expected limit 0) q := by
  intro c
  have allow : Spending.policy c.cap (some 10000000) = .allow := by
    apply (Spending.allowed_iff ..).mpr
    intro m member
    change m ∈ some (cents * 10000000) at member
    rw [Option.mem_def,Option.some.injEq] at member
    exact ⟨_,rfl,by omega⟩
  refine second (c := c) ?_ ⟨Nat.le_of_lt lo,hi⟩ ?_ withdrawn q ?_ lo rfl rfl ?_
  · simp [Admissible,c,cfg,fixture,Option.mem_def]; omega
  · simp [c,cfg,Option.mem_def]; omega
  · change (Goal.settle {objective := 8, budget := some budget, turn := 1} (some 27) .progress).status = .active
    simp [Goal.settle,Nat.not_le.mpr units]
  · have cost : (readGate c (initial c) withdrawn (sealed (expected c.limit 0))).spent = some 10000000 := by
      simp [readGate,initial,withdrawn,queued,text,GoalResume.billed,Receipt.call,
        Accounting.record,Accounting.publish,Accounting.rounded]
    rw [cost]; exact allow

@[coder_level 3] def middle (c : Config) := observe c (sentState c (initial c)) withdrawn

-- The second response is deliberately arbitrary; no part of it was
-- consulted in authorizing the second send.
@[coder_level 4] theorem handoff (q : Reply) :
    let c := regular
    let t := middle c
    let u := sentState c t
    inboxLines withdrawn = [] ∧
    Continue c 0 (initial c) (sentState c (initial c)) withdrawn (expected 3 0) q ∧
    Window c 1 t u q (expected 3 1) ∧ t.bill.calls = 1 ∧ t.goal.used = 27 ∧
    u.tickets.used = [key c 2,key c 1] ∧ u.tickets.left = 1 := by
  intro c t u
  have h := proceed (limit := 3) (budget := 81) (cents := 3) (by decide) (by decide)
    (by decide) (by decide) q
  exact ⟨rfl,h,h.later,rfl,rfl,rfl,rfl⟩

@[coder_level 4] theorem exhausted :
    let c := cfg 2 81 3
    let t := middle c
    let p := sentState c t
    let u := observe c p text
    p.tickets.left = 0 ∧ u.goal.status = .active ∧ u.bill.calls = 2 ∧
    Refused c 1 t p text (expected 2 1) .limit := by
  intro c t p u
  have w : Window c 1 t p text (expected 2 1) :=
    (proceed (limit := 2) (budget := 81) (cents := 3) (by decide) (by decide)
      (by decide) (by decide) text).later
  refine ⟨rfl,rfl,rfl,refuse w ?_ (by decide)⟩
  rw [classify w]; rfl

-- Terminal by exhaustion of goal units, not a fabricated tool update.
@[coder_level 4] theorem terminal :
    let c := cfg 3 54 3
    let t := middle c
    let p := sentState c t
    let u := observe c p text
    p.tickets.left = 1 ∧ u.goal.used = 54 ∧ u.goal.status = .budgetLimited ∧
    Refused c 1 t p text (expected 3 1) .skip := by
  intro c t p u
  have w : Window c 1 t p text (expected 3 1) :=
    (proceed (limit := 3) (budget := 54) (cents := 3) (by decide) (by decide)
      (by decide) (by decide) text).later
  refine ⟨rfl,rfl,rfl,refuse w ?_ (by decide)⟩
  rw [priority w]; rfl

-- Reading the new gate uses the previous bill, not a fresh session.
@[coder_level 3] theorem accumulated (c : Config) (f : Frame) :
    (readGate c (middle c) text (sealed f)).spent = some 20000000 ∧
    (readGate c (middle c) unpriced (sealed f)).spent = none := by
  have base : (middle c).bill = Accounting.record {} text.receipt.call := rfl
  simp only [readGate,base]
  simp [text,unpriced,GoalResume.billed,measured,Receipt.call,Accounting.record,
    Accounting.publish,Accounting.rounded]

@[coder_level 4] theorem exactCap :
    let c := cfg 3 81 2
    let t := middle c
    let p := sentState c t
    let u := observe c p text
    u.goal.status = .active ∧ u.bill.calls = 2 ∧ spent u = c.cap ∧
    Spending.policy c.cap (spent u) = .reached ∧
    Refused c 1 t p text (expected 3 1) .fault := by
  intro c t p u
  have w : Window c 1 t p text (expected 3 1) :=
    (proceed (limit := 3) (budget := 81) (cents := 2) (by decide) (by decide)
      (by decide) (by decide) text).later
  have cost : spent u = some 20000000 :=
    (congrArg SigilGoal.Gate.spent (source w).2.2.1).symm.trans (accumulated c _).1
  refine ⟨rfl,rfl,cost,by rw [cost]; rfl,refuse w ?_ (by decide)⟩
  rw [priority w]
  rw [show (readGate c t text (sealed (expected 3 1))).spent = _ from (accumulated c _).1]
  rfl

@[coder_level 4] theorem unknown :
    let c := regular
    let t := middle c
    let p := sentState c t
    let u := observe c p unpriced
    u.goal.status = .active ∧ u.goal.used = 54 ∧ u.bill.complete = true ∧ spent u = none ∧
    Spending.policy c.cap (spent u) = .unknown ∧
    Refused c 1 t p unpriced (expected 3 1) .fault := by
  intro c t p u
  have w : Window c 1 t p unpriced (expected 3 1) := (handoff unpriced).2.2.1
  have cost : spent u = none :=
    (congrArg SigilGoal.Gate.spent (source w).2.2.1).symm.trans (accumulated c _).2
  refine ⟨rfl,rfl,rfl,cost,by rw [cost]; rfl,refuse w ?_ (by decide)⟩
  rw [priority w]
  rw [show (readGate c t unpriced (sealed (expected 3 1))).spent = _ from (accumulated c _).2]
  rfl

-- The same simultaneous cancellation and queued item stop as skip
-- with turn room, but as limit before callback when the last turn is used.
@[coder_level 4] theorem overlap :
    let x := {queued with signals := [.cancel]}
    let a := regular
    let b := cfg 1 81 3
    Refused a 0 (initial a) (sentState a (initial a)) x (expected 3 0) .skip ∧
    Refused b 0 (initial b) (sentState b (initial b)) x (expected 1 0) .limit := by
  intro x a b
  have w : Window b 0 (initial b) (sentState b (initial b)) x (expected 1 0) :=
    first (by simp [Admissible,b,cfg,fixture,Option.mem_def])
      ⟨by decide,by decide⟩ (by simp [b,cfg,Option.mem_def]) x
  refine ⟨refuse (submission x) ?_ (by decide),refuse w ?_ (by decide)⟩
  · exact (priority (submission x)).trans rfl
  · exact (priority w).trans rfl

end Controls
end Coder.System.RouteCases
