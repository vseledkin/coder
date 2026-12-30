import Coder.Billing
import Coder.System.Levels

/-! One automatic summary after a successful intent save. An attempt is a
transport invocation (possibly unsent), not a new summary. Retry advice and
remaining fuel come from transport; neither can override billing evidence.
Only already reported amounts enter the ledger, never a price estimate. -/
namespace Coder.System.SummaryAttempts
open Billing

@[coder_level 1] structure Stamp where
  id : Nat
  time : Nat
  prompt : Nat
  deriving DecidableEq

@[coder_level 1] structure Response where
  outcome : Outcome
  offered : Bool

-- Inventory attempts separately from the stable submission. Empty input
-- means the process exited with an intent but no further durable answer.
@[coder_level 1] structure Flight where
  visits : List (Stamp × Nat)
  final : Option Outcome

@[coder_level 2] def run (s : Stamp) (n fuel : Nat) : List Response → Flight
  | [] => ⟨[],none⟩
  | r :: rs =>
    if r.offered && mayRetry r.outcome && fuel > 0 then
      let tail := run s (n+1) (fuel-1) rs
      ⟨(s,n) :: tail.visits,tail.final⟩
    else ⟨[(s,n)],some r.outcome⟩

@[coder_invariant, coder_level 1] def Ordered (s : Stamp) (n fuel : Nat) (f : Flight) : Prop :=
  f.visits.length ≤ fuel + 1 ∧
  f.visits = (List.range' n f.visits.length).map (fun i => (s,i))

@[coder_level 2] theorem ordered (s : Stamp) (n fuel : Nat) (rs : List Response) : Ordered s n fuel (run s n fuel rs) := by
  induction rs generalizing n fuel with
  | nil => simp [run,Ordered]
  | cons r rs ih =>
    rw [run]; split
    · next h =>
      obtain ⟨bound,ids⟩ := ih (n+1) (fuel-1)
      simp at h
      refine ⟨by simp; omega,?_⟩
      simp only [List.length_cons,List.range'_succ,List.map_cons]
      exact congrArg (List.cons (s,n)) ids
    · simp [Ordered,List.range'_succ]

-- Regardless of any later successes in the provider script, the first
-- possibly billable answer terminates this invocation, even with spare fuel.
@[coder_level 1] theorem stop (s : Stamp) (n fuel : Nat) (r : Response) (rs : List Response)
    (billable : mayRetry r.outcome = false) :
    run s n fuel (r :: rs) = ⟨[(s,n)],some r.outcome⟩ := by simp [run,billable]

@[coder_level 1] def safeRetry (r : Response) := r.offered = true ∧ mayRetry r.outcome = true

@[coder_level 2] theorem after_retries (s : Stamp) (n fuel : Nat) (pre rest : List Response)
    (ok : ∀ r ∈ pre, safeRetry r) (room : pre.length ≤ fuel) :
    (run s n fuel (pre ++ rest)).final = (run s (n+pre.length) (fuel-pre.length) rest).final := by
  induction pre generalizing n fuel with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨yes,safe⟩ := ok r (by simp)
    simp only [List.length_cons] at room
    have left : 0 < fuel := by omega
    simp only [List.cons_append,run,yes,safe,left,decide_true,Bool.and_self,↓reduceIte,List.length_cons]
    rw [ih (n+1) (fuel-1) (fun x h => ok x (by simp [h])) (by omega)]
    congr 2 <;> omega

-- One fresh stamp, atomic debit and outbox replacement, successful writes.
-- The journal and cache counter are local deltas, not the whole session.
@[coder_level 1] structure Disk where
  meter : Compaction.Meter
  pending : Option Stamp
  last : Option Stamp := none
  receipt : Option Stamp := none
  log : List Stamp := []
  unresolved : Unresolved := []
  reads : Nat := 0

@[coder_level 1] def reserve (m : Compaction.Meter) (s : Stamp) : Disk := {meter := m,pending := some s}

def settle (d : Disk) (o : Outcome) : Disk :=
  match d.pending with
  | none => d
  | some s =>
    let closed := {d with pending := none}
    let post := fun amount =>
      {closed with last := some s, receipt := some s, meter := Compaction.account d.meter amount .summary}
    match o with
    | .unsent | .rejected => closed
    | .uncertain => {post none with unresolved := (s.prompt,s.id) :: d.unresolved}
    | .reported cost hits => {post (some cost) with reads := d.reads + hits}

@[coder_level 1] def append (d : Disk) : Disk :=
  match d.receipt with
  | none => d
  | some s => if d.log.any (·.id == s.id) then d else {d with log := s :: d.log}

@[coder_level 1] def repair (d : Disk) : Disk := {append d with receipt := none}

@[coder_level 2] def reopen (d : Disk) := repair (settle (repair d) .uncertain)

@[coder_level 2] theorem closed (d : Disk) : (reopen d).pending = none ∧ (reopen d).receipt = none := by
  unfold reopen
  generalize repair d = x
  cases h : x.pending <;> simp [settle,h,repair,append] <;> split <;> simp_all <;> split <;> simp_all

@[coder_level 2] theorem repeated (d : Disk) (times : Nat) :
    (List.range times).foldl (fun x _ => reopen x) (reopen d) = reopen d := by
  have once : reopen (reopen d) = reopen d := by
    obtain ⟨hp,hr⟩ := closed d
    generalize reopen d = x at *
    cases x; simp_all [reopen,repair,append,settle]
  induction times with
  | zero => rfl
  | succ n ih => rw [List.range_succ,List.foldl_append,ih]; exact once

@[coder_level 0] inductive Cut | outstanding | debit | logged | cleared

@[coder_level 1] def durable (cut : Cut) (answer : Option Outcome) :=
  match cut with
  | .outstanding => Outcome.uncertain
  | _ => answer.getD .uncertain

@[coder_level 2] def interrupt (d : Disk) (answer : Option Outcome) (cut : Cut) : Disk :=
  match answer with
  | none => d
  | some o => match cut with
    | .outstanding => d
    | .debit => settle d o
    | .logged => append (settle d o)
    | .cleared => repair (settle d o)

@[coder_level 2] theorem normalize (m : Compaction.Meter) (s : Stamp) (answer : Option Outcome) (cut : Cut) :
    reopen (interrupt (reserve m s) answer cut) =
      repair (settle (reserve m s) (durable cut answer)) := by
  cases answer with
  | none => cases cut <;> rfl
  | some o => cases o <;> cases cut <;> simp [reopen,interrupt,reserve,repair,append,settle,durable]

-- Do not discard any billable outcome at a durable boundary. If the process
-- died before replacing metadata, even an unobserved charge is uncertain.
@[coder_invariant] def Accounted (m : Compaction.Meter) (s : Stamp) (o : Outcome) (d : Disk) : Prop :=
  d.pending = none ∧ d.receipt = none ∧ d.meter.turns = m.turns ∧ d.meter.context = m.context ∧
  if mayRetry o then d.meter = m ∧ d.last = none ∧ d.log = []
  else d.last = some s ∧ d.log = [s] ∧ d.meter.calls = m.calls + 1 ∧
    match o with
    | .uncertain => d.meter.spent = none ∧ d.meter.subtotal = m.subtotal ∧
        d.unresolved = [(s.prompt,s.id)] ∧ ∀ cap, Spending.policy (some cap) d.meter.spent = .unknown
    | .reported cost reads => d.meter.known = m.known ∧ d.meter.subtotal = m.subtotal + cost ∧
        d.reads = reads ∧ d.unresolved = []
    | _ => False

theorem accounted (m : Compaction.Meter) (s : Stamp) (o : Outcome) :
    Accounted m s o (repair (settle (reserve m s) o)) := by
  cases o <;> simp [Accounted,repair,settle,reserve,append,mayRetry,Compaction.account,Compaction.Meter.spent]
  intro cap; rfl

theorem once (m : Compaction.Meter) (s : Stamp) (fuel times : Nat) (rs : List Response) (cut : Cut) :
    let f := run s 0 fuel rs
    let d := reopen (interrupt (reserve m s) f.final cut)
    Ordered s 0 fuel f ∧ Accounted m s (durable cut f.final)
      ((List.range times).foldl (fun x _ => reopen x) d) := by
  refine ⟨ordered s 0 fuel rs,?_⟩
  rw [repeated,normalize]
  exact accounted _ _ _

-- This is stronger than merely showing one debit per final answer. A suffix
-- cannot replace an earlier billable error by a later success.
theorem first_billable (m : Compaction.Meter) (s : Stamp) (fuel : Nat) (pre rest : List Response)
    (ok : ∀ r ∈ pre, safeRetry r) (room : pre.length ≤ fuel) (r : Response)
    (billable : mayRetry r.outcome = false) (cut : Cut) :
    let f := run s 0 fuel (pre ++ r :: rest)
    let d := reopen (interrupt (reserve m s) f.final cut)
    d.log = [s] ∧ d.meter.calls = m.calls + 1 ∧ Accounted m s (durable cut (some r.outcome)) d := by
  dsimp only
  rw [after_retries s 0 fuel pre _ ok room,stop _ _ _ _ _ billable,normalize]
  have h := accounted m s (durable cut (some r.outcome))
  have noRetry : mayRetry (durable cut (some r.outcome)) = false := by
    cases cut <;> first | rfl | exact billable
  have post := h.2.2.2.2
  simp only [noRetry,Bool.false_eq_true,↓reduceIte] at post
  exact ⟨post.2.1,post.2.2.1,h⟩

theorem suppress (m : Compaction.Meter) (s : Stamp) (tasks : List Nat) (present : s.prompt ∈ tasks)
    (answer : Option Outcome) (cut : Cut) (unknown : durable cut answer = .uncertain) :
    let d := reopen (interrupt (reserve m s) answer cut)
    automatic d.unresolved tasks = false ∧ ∀ cap, Spending.policy (some cap) d.meter.spent = .unknown := by
  rw [normalize,unknown]
  refine ⟨block_batch [] _ _ _ present,?_⟩
  simp [repair,settle,reserve,append,Compaction.account,Compaction.Meter.spent]
  intro cap; rfl

-- The cap is an admission check, not an upper bound on a reply in flight.
theorem overshoot (m : Compaction.Meter) (s : Stamp) (cap cost reads : Nat)
    (known : m.known = true) (below : m.subtotal < cap) (above : cap < m.subtotal + cost) :
    let d := repair (settle (reserve m s) (.reported cost reads))
    Spending.policy (some cap) m.spent = .allow ∧ cap < d.meter.subtotal ∧
      Spending.policy (some cap) d.meter.spent = .reached := by
  simp [repair,settle,reserve,append,Compaction.account,Compaction.Meter.spent,known,Spending.priced,
    below,above, Nat.not_lt_of_ge (Nat.le_of_lt above)]

@[coder_level 0] def sample : Stamp := ⟨47,23,91⟩
@[coder_level 0] def initial : Compaction.Meter := ⟨1,1,some 71,0,true⟩
@[coder_level 1] def rejected : Response := ⟨classify true 429 none,true⟩
@[coder_level 1] def lost : Response := ⟨classify true 503 none,true⟩

@[coder_level 2] theorem witnesses :
    (run sample 0 2 [rejected,lost,rejected]).visits = [(sample,0),(sample,1)] ∧
    (run sample 0 2 [rejected,lost,rejected]).final = some .uncertain ∧
    (run sample 0 0 [rejected,lost]).final = some .rejected ∧
    (run sample 0 2 [rejected,⟨classify true 400 (some (2,7)),true⟩,lost]).final = some (.reported 2 7) := by decide

@[coder_level 0] def snapshot (d : Disk) : List Nat :=
  [d.pending.isSome.toNat,(d.last == some sample).toNat,d.log.length,d.meter.calls,
   d.meter.calls - initial.calls,d.meter.known.toNat,d.meter.subtotal,
   (d.unresolved.lookup sample.prompt == some sample.id).toNat,d.reads]

@[coder_level 4] def row (i : Nat) (r : Response) (cut : Cut) : List Nat :=
  let f := run sample 0 2 [rejected,r]
  let start := reserve initial sample
  let d := interrupt start f.final cut
  let first := reopen d
  [i, (f.visits == [(sample,0),(sample,1)]).toNat, start.meter.calls] ++
    snapshot d ++ snapshot first ++ snapshot (reopen first)

end Coder.System.SummaryAttempts

open Coder.System.SummaryAttempts Coder.Billing in
@[coder_level 4] def Coder.summaryAttempts :=
  [row 0 ⟨classify true 400 (some (2,7)),false⟩ .cleared, row 1 lost .cleared,
   row 2 ⟨.uncertain,false⟩ .outstanding, row 3 ⟨classify true 200 (some (2,0)),false⟩ .cleared]
