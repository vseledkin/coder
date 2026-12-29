import Coder.System.Levels
import Coder.Compaction
import Coder.SessionEconomics

/- Admission and durable billing, after the transport supplies evidence.
   A timeout is not a rejection. The receipt time belongs to the request,
   not to the process that eventually appends it to the journal. -/
namespace Coder.Billing

@[coder_level 0] inductive Outcome where
  | unsent
  | rejected
  | uncertain
  | reported (cost reads : Nat)
  deriving DecidableEq

@[coder_level 1] def classify (sent : Bool) (status : Nat) (usage : Option (Nat × Nat)) : Outcome :=
  if !sent then .unsent
  else match usage with
  | some (cost, reads) => .reported cost reads
  | none => if status ∈ [400,401,403,404,405,413,415,422,429] then .rejected else .uncertain

-- The SDK bridge uses 400 even when it has no HTTP status.
@[coder_level 1] def sdkFailure (status : Nat) (usage : Option (Nat × Nat)) :=
  classify true (if status = 400 then 0 else status) usage

@[coder_level 1] theorem sdk_uncertain : sdkFailure 400 none = .uncertain ∧ sdkFailure 408 none = .uncertain :=
  ⟨rfl, rfl⟩

@[coder_level 1] def mayRetry : Outcome → Bool
  | .unsent | .rejected => true
  | _ => false

@[coder_level 1] def failure : Outcome → Compaction.Part
  | .unsent | .rejected => .failed
  | .uncertain => .interrupted
  | .reported cost _ => .reply (some cost) false

@[coder_level 1] theorem server_unknown (n : Nat) (h : 500 ≤ n) :
    classify true n none = .uncertain ∧ mayRetry (classify true n none) = false := by
  have he : classify true n none = .uncertain := by
    simp [classify]; omega
  rw [he]; exact ⟨rfl, rfl⟩

@[coder_level 3] theorem no_debit_before_submission (b : Compaction.Batch) (cap : Option Nat) (n : Nat) :
    (Compaction.step cap b (failure (classify false n none))).meter = b.meter := by
  simp [Compaction.step, classify, failure]; split <;> rfl

@[coder_level 1] theorem invalid_preserves_charge (status cost reads : Nat) :
    failure (classify true status (some (cost, reads))) = .reply (some cost) false ∧
    mayRetry (classify true status (some (cost, reads))) = false := ⟨rfl, rfl⟩

@[coder_level 3] theorem ambiguous_stops (b : Compaction.Batch) (limit : Nat) (ready : b.usable = true)
    (ok : Spending.policy (some limit) b.meter.spent = .allow) :
    mayRetry .uncertain = false ∧
    Spending.policy (some limit) (Compaction.step (some limit) b (failure .uncertain)).meter.spent = .unknown :=
  ⟨rfl, Compaction.interrupted_blocks b limit ready ok⟩

-- The fixture permits one retry for gateway errors and idle deadlines.
-- The refused local connection has retries disabled; 403 is terminal.
@[coder_level 3] def admissionRow (idx : Nat) (o : Outcome) (retryOffered : Bool) :=
  let b := Compaction.step (some 2) { meter := ⟨1,1,some 71,0,true⟩ } (failure o)
  let hits := match o with | .reported _ n => n | _ => 0
  [idx, b.meter.calls - 1, b.meter.known.toNat, b.meter.subtotal, hits,
    (Spending.policy (some 2) b.meter.spent == .allow).toNat, (mayRetry o && retryOffered).toNat]

@[coder_level 3] def admission :=
  let gateway := [500,502,503,504,408].map fun n => (classify true n none, true)
  let malformed := [200,200,400,200].map fun n => (classify true n (some (2,7)), false)
  (gateway ++ malformed ++ [(classify false 0 none, false), (sdkFailure 408 none, true),
    (sdkFailure 403 none, false), (sdkFailure 400 none, false)]).zipIdx.map fun ((o, retry), i) => admissionRow i o retry

-- One stable identity spans the pending tool prefix, the debited metadata,
-- the journal entry, and the merged generation. Model interruptions between
-- these steps, not just a successful run of the whole recovery routine.
@[coder_level 1] structure Pending where
  last : Option Nat := none
  meter : Compaction.Meter := ⟨0,0,none,0,true⟩
  receipt : Bool := false
  entries : Nat := 0
  merged : Nat := 0

-- The pending ledger is scoped to one stamp. Neither the original input
-- telemetry nor an already-billed amount is guaranteed to be available.
@[coder_level 3] def debitCall (p : Pending) (id : Nat) (amount input : Option Nat) : Pending :=
  if p.last = some id then p else
    {p with last := some id, meter := Compaction.account p.meter amount (.main input), receipt := true}

@[coder_level 3] def debit (p : Pending) (id price : Nat) : Pending :=
  debitCall p id (some price) (some 50)

@[coder_level 1] def append (p : Pending) : Pending :=
  if p.receipt && p.entries = 0 then {p with entries := p.entries + 1} else p

@[coder_level 1] def clear (p : Pending) := {append p with receipt := false}

@[coder_level 3] def recover (p : Pending) (id price : Nat) : Pending :=
  if p.merged = 0 then {clear (debit (clear p) id price) with merged := p.merged + 1} else p

@[coder_level 1] theorem debit_once (p : Pending) (id cost : Nat) :
    debit (debit p id cost) id cost = debit p id cost := by
  unfold debit debitCall; split <;> simp_all

@[coder_level 1] theorem settled (p : Pending) (id cost : Nat) :
    recover (recover p id cost) id cost = recover p id cost := by
  unfold recover; split <;> simp_all

@[coder_level 0] inductive Stage where | before | charged | logged | cleared

@[coder_level 3] def interrupted (id cost : Nat) : Stage → Pending
  | .before => {}
  | .charged => debit {} id cost
  | .logged => append (debit {} id cost)
  | .cleared => clear (debit {} id cost)

@[coder_level 3] theorem pending_once (stage : Stage) (id cost : Nat) :
    let done := recover (interrupted id cost stage) id cost
    done.meter.calls = 1 ∧ done.meter.spent = some cost ∧ done.entries = 1 ∧ done.merged = 1 := by
  cases stage <;> simp [recover, clear, append, debit, debitCall, interrupted, Compaction.account, Compaction.Meter.spent]

@[coder_level 3] def pendingRows :=
  ([.before,.charged,.logged,.cleared] : List Stage).zipIdx.flatMap fun (stage,i) =>
    let result := recover (interrupted 42 12 stage) 42 12
    [result, recover result 42 12].map fun s => [i,s.meter.calls,s.entries,s.meter.subtotal,s.merged]

-- Statistics consider both committed receipts and journal entries, but only
-- once per identity after dropping copied prefixes. Time is in relative days.
@[coder_level 0] structure Receipt where
  id : Nat
  timestamp : Nat
  amount : Nat
  deriving DecidableEq

@[coder_level 1] structure Report where
  seen : List Nat := []
  calls : Nat := 0
  cost : Nat := 0

@[coder_level 1] def add (since : Nat) (s : Report) (r : Receipt) : Report :=
  if r.timestamp < since ∨ r.id ∈ s.seen then s else
    ⟨r.id :: s.seen, s.calls + 1, s.cost + r.amount⟩

@[coder_level 1] theorem seen_stays (since id : Nat) (s : Report) (rs : List Receipt) (h : id ∈ s.seen) :
    id ∈ (rs.foldl (add since) s).seen := by
  induction rs generalizing s with
  | nil => exact h
  | cons r rs ih =>
    rw [List.foldl_cons]; apply ih; unfold add; split <;> simp [h]

theorem fork_once (s : Report) (since : Nat) (r : Receipt) (other : List Receipt) :
    let next := other.foldl (add since) (add since s r)
    add since next r = next := by
  intro next
  by_cases old : r.timestamp < since
  · simp [add, old]
  have h : r.id ∈ next.seen := by
    apply seen_stays; unfold add; split
    · next h => exact h.resolve_left old
    · simp
  simp only [add, h, or_true, ↓reduceIte]

@[coder_level 0] def replay (r : Receipt) (_restart : Nat) := r

@[coder_level 1] theorem old_expense (s : Report) (since restart : Nat) (r : Receipt) (old : r.timestamp < since) :
    add since s (replay r restart) = s := by simp [add, replay, old]

def forkRows :=
  let summary : Receipt := ⟨1,5,12⟩
  let ordinary : Receipt := ⟨2,7,1⟩
  [0,1,2,3].map fun stage =>
    let logged := List.replicate (min 2 stage) (replay summary 7)
    let pending := if stage < 2 then [summary] else []
    let events := ordinary :: (logged ++ pending)
    [stage,logged.length,(events.foldl (add 0) {}).calls,(events.foldl (add 6) {}).calls,
      (logged.filter (·.timestamp == summary.timestamp)).length]

-- A durable map of (prompt fingerprint, submission ID). Only a manual
-- retry can override uncertainty. Cost checks still apply independently.
@[coder_level 0] abbrev Unresolved := List (Nat × Nat)

@[coder_level 1] def automatic (u : Unresolved) (tasks : List Nat) : Bool :=
  !tasks.any fun h => u.any fun entry => entry.1 == h

@[coder_level 1] theorem block_batch (u : Unresolved) (h id : Nat) (tasks : List Nat) (present : h ∈ tasks) :
    automatic ((h,id) :: u) tasks = false := by
  simp only [automatic, Bool.not_eq_false', List.any_eq_true]
  exact ⟨h, present, by simp⟩

@[coder_level 1] def attempt (u : Unresolved) (h id : Nat) : Unresolved :=
  if automatic u [h] then (h,id) :: u else u

@[coder_level 1] theorem blocked_across_restarts (u : Unresolved) (h id : Nat) (ids : List Nat) :
    ids.foldl (fun pending next => attempt pending h next) ((h,id) :: u) = (h,id) :: u := by
  induction ids with
  | nil => rfl
  | cons a xs ih => simp [attempt, block_batch u h id [h] (by simp)] at ih ⊢; exact ih

@[coder_level 3] def replayTrace (crash : Bool) (launch : Nat) :=
  let original := attempt [] 7 42
  let recovered := original.foldl (fun b _ => Compaction.step none b (failure .uncertain))
    ({meter := ⟨0,0,none,0,true⟩} : Compaction.Batch)
  -- First launch may die before overflow; every restart tries both triggers.
  let retries := (if crash then 0 else 1) + 2 * launch
  let final := (List.range retries).foldl (fun u id => attempt u 7 id) original
  [crash.toNat, launch, final.length, (Spending.policy none recovered.meter.spent == .allow).toNat,
    original.length, (final.lookup 7 == some 42).toNat, recovered.meter.calls, recovered.meter.known.toNat]

@[coder_level 3] def replayRows := [0,1,2].map (replayTrace false) ++ [1,2].map (replayTrace true)

end Coder.Billing
