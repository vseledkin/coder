import Coder.Pricing

/- Costs are integer picodollars. A counterfactual is a comparison at
   published prices, not evidence of a provider invoice. -/
namespace Coder.SessionEconomics

structure Counts where
  input : Nat := 0
  read : Nat := 0
  missing : Nat := 0

def Counts.valid (a : Counts) := a.read + a.missing ≤ a.input

def merge (a b : Counts) : Counts :=
  ⟨a.input + b.input, a.read + b.read, a.missing + b.missing⟩

theorem commutes (a b : Counts) : merge a b = merge b a := by
  simp [merge, Nat.add_comm]

theorem associates (a b c : Counts) : merge (merge a b) c = merge a (merge b c) := by
  simp [merge, Nat.add_assoc]

theorem preserves (a b : Counts) (ha : a.valid) (hb : b.valid) : (merge a b).valid := by
  simp only [Counts.valid, merge] at *
  omega

theorem measured (c : Pricing.Counts) (ok : Pricing.Valid c) :
    Counts.valid ⟨c.input, c.cached, 0⟩ ∧ c.cached + (c.input - c.cached) = c.input := by
  unfold Pricing.Valid at ok
  simp [Counts.valid]; omega

theorem separate (plain read write : Nat) :
    Counts.valid ⟨plain + read + write, read, 0⟩ := by
  simp [Counts.valid]; omega

def tenths (c : Counts) :=
  (1000 * c.read + if c.missing = 0 then c.input / 2 else 0) / c.input

theorem bounded (c : Counts) (ok : c.valid) (pos : 0 < c.input) : tenths c ≤ 1000 := by
  unfold Counts.valid at ok
  apply Nat.le_of_lt_succ
  rw [tenths, Nat.div_lt_iff_lt_mul pos]
  split <;> omega

theorem lower_bound (c : Counts) (hits : Nat)
    (partialData : c.missing ≠ 0) (observed : c.read ≤ hits) :
    tenths c * c.input ≤ 1000 * hits := by
  simp only [tenths, ite_eq_right partialData, Nat.add_zero]
  exact Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_left _ observed)

theorem nearest (c : Counts) (known : c.missing = 0) (pos : 0 < c.input) :
    let value := tenths c * c.input
    2 * value ≤ 2000 * c.read + c.input ∧ 2000 * c.read < 2 * value + c.input := by
  have h := Nat.div_add_mod (1000 * c.read + c.input / 2) c.input
  have h' := Nat.mod_lt (1000 * c.read + c.input / 2) pos
  simp only [tenths, ite_eq_left known, Nat.mul_comm _ c.input]
  omega

def percent (c : Counts) : String :=
  let n := tenths c
  let mark := if c.missing = 0 then "" else "≥"
  if c.input = 0 || (c.read = 0 && c.missing ≠ 0) then ""
  else if n = 0 && c.read > 0 then if c.missing = 0 then "<0.1%" else ">0%"
  else if n = 1000 && c.read < c.input then ">99.9%"
  else mark ++ toString (n / 10) ++ (if n % 10 = 0 then "" else "." ++ toString (n % 10)) ++ "%"

structure Ledger where
  baseline : Nat := 0
  uncached : Nat := 0
  ordinary : Nat := 0
  summaries : Nat := 0

def paid (s : Ledger) := s.ordinary + s.summaries
def net (s : Ledger) : Int := (s.baseline : Int) - paid s
def cache (s : Ledger) : Int := (s.uncached : Int) - s.ordinary
def compact (s : Ledger) : Int := (s.baseline : Int) - s.uncached - s.summaries

theorem decomposition (s : Ledger) : cache s + compact s = net s := by
  unfold cache compact net paid; omega

theorem conserved (s : Ledger) : net s + paid s = s.baseline := by
  unfold net; omega

theorem profitable (s : Ledger) : 0 < net s ↔ paid s < s.baseline := by
  unfold net; omega

inductive Entry where
  | request (baseline uncached price : Nat)
  | summary (cost : Nat)
  | forecast (delta : Int)

def record (s : Ledger) : Entry → Ledger
  | .request b u p => { s with baseline := s.baseline + b, uncached := s.uncached + u,
                                ordinary := s.ordinary + p }
  | .summary cost => { s with summaries := s.summaries + cost }
  | .forecast _ => s

def delta : Entry → Int
  | .request b _ p => (b : Int) - p
  | .summary cost => -(cost : Int)
  | .forecast _ => 0

theorem debit (s : Ledger) (cost : Nat) :
    net (record s (.summary cost)) = net s - cost := by
  simp [record, net, paid]; omega

theorem no_free_summary (cost : Nat) (prediction : Int) :
    net (record (record {} (.summary cost)) (.forecast prediction)) = -(cost : Int) := by
  simp [net, record, paid]

theorem exact_trace (xs : List Entry) (s : Ledger) :
    net (xs.foldl record s) = net s + (xs.map delta).sum := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    cases x <;> simp [net, paid, record, delta] <;> omega

theorem resume (xs ys : List Entry) (s : Ledger) :
    (xs ++ ys).foldl record s = ys.foldl record (xs.foldl record s) := List.foldl_append

def accumulate (old next : Option Nat) : Option Nat := do return (← old) + (← next)

theorem unpriced (cost : Option Nat) :
    accumulate none cost = none ∧ accumulate cost none = none := by
  cases cost <;> exact ⟨rfl, rfl⟩

def forecast (original cold batch : Nat) := (original : Int) - cold - batch

theorem forecast_gain (original cold batch : Nat) :
    0 < forecast original cold batch ↔ cold + batch < original := by
  unfold forecast; omega

theorem cold_loss (original cold batch : Nat) (invalidation : original < cold) :
    forecast original cold batch < 0 := by
  unfold forecast; omega

theorem summary_once (s : Ledger) (first second : Nat) :
    net (record (record s (.summary first)) (.summary second)) =
    net s - (first + second : Nat) := by
  rw [debit, debit]; omega

def retained (active input output cap window : Nat) :=
  if input + active ≤ cap ∧ input + active + output ≤ window then active else 0

theorem stop (a i o cap w : Nat) (tooLong : cap < i + a ∨ w < i + a + o) :
    retained a i o cap w = 0 := by
  unfold retained; split <;> omega

theorem fits_footer (left right width : Nat) (budget : right + 4 ≤ width)
    (fits : left ≤ width - (right + 4)) : 2 + left + right + 2 ≤ width := by omega

-- A projection is valid only for the route on which it was measured.
structure Projection where
  active : Nat := 0
  anchor : Option Nat := none
  lastRead : Option Nat := none
  deriving DecidableEq

def install (p : Projection) (before removed : Nat) (comparable : Bool) : Projection :=
  if comparable && 0 < removed && removed < before then
    let bound := before + p.active
    ⟨p.active + removed, some (min (p.anchor.getD bound) bound), none⟩
  else {}

def calibrate (p : Projection) (input : Nat) :=
  match p.anchor with
  | none => p.active
  | some cap => min p.active (cap - input)

theorem calibration_never_increases (p : Projection) (i : Nat) :
    calibrate p i ≤ p.active := by
  unfold calibrate; split <;> omega

theorem calibrated (p : Projection) (before d i : Nat)
    (h : 0 < d) (h' : d < before) :
    calibrate (install p before d true) i ≤ before + p.active - i := by
  simp [install, calibrate, h, h']; omega

theorem preserves_anchor (p : Projection) (before d cap i : Nat) (ok : Bool)
    (h : p.anchor = some cap) : calibrate (install p before d ok) i ≤ cap - i := by
  unfold install; split <;> simp [calibrate, h] <;> omega

theorem no_overhead_credit (old new overhead : Nat) :
    (old + overhead) - (new + overhead) = old - new := by omega

def conservative (observedTier restoredTier : Nat) := min observedTier restoredTier

theorem no_speculative_jump (a b : Nat) : conservative a b ≤ a ∧ conservative a b ≤ b := by
  unfold conservative; omega

-- A receipt id identifies a single submission within an attempt. A retry
-- starts a fresh attempt. A missing charge poisons the comparison, not
-- already-known token counts or the fact that a response was received.
structure Session where
  counts : Counts := {}
  ledger : Ledger := {}
  projection : Projection := {}
  attempts : Nat := 0
  summaries : Nat := 0
  completed : Nat := 0
  summaryCost : Option Nat := some 0
  comparable : Bool := true
  batch : Option Nat := none

def beginAttempt (s : Session) : Session := {s with attempts := s.attempts + 1, batch := some 0}

def ticket (s : Session) := (s.attempts, s.summaries)

def accept (s : Session) (id : Nat × Nat) (counts : Counts) (cost : Option Nat) : Session :=
  if id = ticket s then
    { s with
      counts := merge s.counts counts, summaries := s.summaries + 1,
      summaryCost := accumulate s.summaryCost cost, batch := accumulate s.batch cost,
      ledger := record s.ledger (.summary (cost.getD 0)) }
  else s

def savings (s : Session) : Option Int :=
  if s.comparable && s.summaryCost.isSome then some (net s.ledger) else none

theorem duplicate_ignored (s : Session) (c : Counts) (price : Option Nat) :
    let after := accept s (ticket s) c price
    accept after (ticket s) c price = after := by
  simp [accept, ticket]

theorem old_attempt_ignored (s : Session) (c : Counts) (price : Option Nat) :
    accept (beginAttempt s) (ticket s) c price = beginAttempt s := by
  simp [accept, ticket, beginAttempt]

theorem charge_without_reads (s : Session) (c : Counts) (price : Nat) :
    net (accept s (ticket s) c (some price)).ledger = net s.ledger - price := by
  simp [accept, debit]

theorem unknown_blocks (s : Session) (c : Counts) :
    savings (accept s (ticket s) c none) = none := by
  simp [savings, accept, (unpriced _).2]

def finish (s : Session) (before old new : Nat) (ok : Bool) : Session :=
  {s with
    completed := s.completed + 1, batch := none,
    projection := install s.projection before (old - new) ok}

theorem no_forecast_credit (s : Session) (before old new : Nat) (ok : Bool) :
    savings (finish s before old new ok) = savings s := rfl

def invalidate (s : Session) : Session := {s with projection := {}}

-- Abstract a checked snapshot seal. The runtime comparison tests the actual
-- encoding and digest, including invalid fields and route changes.
structure Saved where
  version : Nat
  scope : Nat
  payload : Session
  valid : Bool

def save (s : Session) (scope : Nat) : Saved := ⟨1, scope, s, true⟩

def load (v : Saved) (scope : Nat) : Session :=
  if v.valid && v.version = 1 then
    if v.scope = scope then v.payload else invalidate v.payload
  else {comparable := false}

theorem roundtrip (s : Session) (route : Nat) : load (save s route) route = s := by
  simp [load, save]

theorem changed_model (s : Session) (old new : Nat) (h : old ≠ new) :
    let resumed := load (save s old) new
    resumed.projection = {} ∧ savings resumed = savings s := by
  simp [load, save, h, invalidate, savings]

theorem corrupt_snapshot (v : Saved) (scope : Nat) (bad : v.valid = false ∨ v.version ≠ 1) :
    savings (load v scope) = none := by
  rcases bad with h | h <;> simp [load, h, savings]

-- The reference scenario uses two price tiers in picodollars, with separate
-- input, cache-read, cache-write and output rates.
def priceAt (tier input read write output : Nat) :=
  let (p, r, w, o) := if tier > 100000 then (20, 4, 24, 40) else (10, 2, 12, 30)
  ((input - read - write) * p + read * r + write * w + output * o) * 1000000

def price (input read write output : Nat) := priceAt input input read write output

def alternative (observed restored read output : Nat) :=
  conservative (priceAt observed restored read 0 output) (price restored read 0 output)

def request (s : Session) (c : Counts) (write output : Nat) (charge : Option Nat) : Session :=
  let active := retained (calibrate s.projection c.input) c.input output 250000 250000
  let entry := Entry.request (alternative c.input (c.input + active) 0 output)
    (price c.input 0 0 output) (charge.getD 0)
  {s with
    counts := merge s.counts c, ledger := record s.ledger entry,
    comparable := s.comparable && charge.isSome && c.missing = 0,
    projection := ⟨active, none, if c.missing = 0 && write = 0 && c.input > 0 then some c.read else none⟩}

inductive Event where
  | start
  | summary (id : Nat × Nat) (c : Counts) (charge : Option Nat)
  | install (before old new : Nat) (ok : Bool)
  | ordinary (counts : Counts) (write output : Nat) (cost : Option Nat)
  | edit
  | resume (old new : Nat)

def step (s : Session) : Event → Session
  | .start => beginAttempt s
  | .summary id c cost => accept s id c cost
  | .install before old new ok => finish s before old new ok
  | .ordinary c write out cost => request s c write out cost
  | .edit => invalidate s
  | .resume old new => load (save s old) new

theorem unknown_persists (s : Session) (events : List Event) (h : s.summaryCost = none) :
    (events.foldl step s).summaryCost = none := by
  induction events generalizing s with
  | nil => exact h
  | cons e es ih =>
    rw [List.foldl_cons]; apply ih
    cases e <;> simp [step, request, accept, finish, beginAttempt, invalidate, load, save, h, accumulate]
    all_goals split <;> simp [h]

theorem history_resume (s : Session) (xs ys : List Event) (scope : Nat) :
    (xs ++ ys).foldl step s = ys.foldl step (load (save (xs.foldl step s) scope) scope) := by
  rw [roundtrip, List.foldl_append]

def call (s : Session) (input read write output : Nat) (summary := false) : Session :=
  let cost := some (price input read write output)
  let c := Counts.mk input read 0
  if summary then step s (.summary (ticket s) c cost) else step s (.ordinary c write output cost)

def snapshot (s : Session) :=
  [s.counts.input, s.counts.read, s.projection.active, s.ledger.baseline, s.ledger.uncached,
    s.ledger.ordinary, s.ledger.summaries] ++ (percent s.counts).toList.map Char.toNat

def trace : List (List Nat) :=
  let a := call {} 100000 80000 0 1000
  let b := call (step a .start) 10000 0 0 1000 true
  let c := step b (.install 120000 120000 30000 true)
  let d := call (step c (.resume 1 1)) 40000 0 0 1000
  let e := call (step d .start) 5000 0 0 0 true
  let f := call (step e .start) 4000 2000 1000 100 true
  let g := step f (.install 60000 60000 20000 true)
  let h := call g 30000 20000 0 500
  let i := call h 140000 0 0 1
  let j := call i 10000 10000 0 0
  [a,b,c,d,e,f,g,h,i,j].map snapshot

def ratios := ([⟨0,0,0⟩, ⟨20,0,0⟩, ⟨20,20,0⟩, ⟨10000,1,0⟩, ⟨10000,9999,0⟩,
    ⟨2000,1,0⟩, ⟨3,2,1⟩, ⟨10,0,10⟩, ⟨10000,1,9999⟩] : List Counts).map fun c =>
  (percent c).toList.map Char.toNat

-- Observe thousandths from rendered notifications, not a second computation
-- over serialized totals. Footer columns are measured in a 100-column frame.
def predict (s : Session) (before after : Nat) (ok : Bool) : Option Int := do
  guard (ok && after < before && before ≤ 250000)
  let hits ← s.projection.lastRead
  let batch ← s.batch
  return forecast (alternative after before (min before hits) 0) (price after 0 0 0) batch

theorem no_write_forecast (s : Session) (c : Counts) (w out before after : Nat)
    (cost : Option Nat) (hw : w ≠ 0) :
    predict (request s c w out cost) before after true = none := by
  simp [predict, request, hw, guard]

theorem no_unpriced_forecast (s : Session) (before after : Nat) (ok : Bool)
    (h : s.batch = none) : predict s before after ok = none := by
  cases he : s.projection.lastRead <;> simp [predict, h, he, guard] <;> split <;> rfl

def notice (s : Session) (before after : Nat) :=
  let millis := fun n : Nat => (n + 500000000) / 1000000000
  match predict s before after true with
  | none => []
  | some result => [millis (s.batch.getD 0), (decide (result < 0)).toNat, millis result.natAbs]

def display : List (List Nat) :=
  let first := call (beginAttempt (call {} 100000 80000 0 1000)) 10000 0 0 1000 true
  let s := call (finish first 120000 120000 30000 true) 40000 0 0 1000
  let failed := call (beginAttempt s) 5000 0 0 0 true
  let second := call (beginAttempt failed) 4000 2000 1000 100 true
  let last := call (beginAttempt (call {} 10000 10000 0 0)) 10000 0 0 1 true
  let label := "Cache-read ratio " ++ percent s.counts ++ " · $0.95"
  [notice first 120000 30000, notice second 60000 20000, notice last 10000 9000,
   [100 - 2 - label.length, 100 - 2 - "$0.95".length]]

-- Trade the three-column separator and outer padding for a short label.
def bashWidth (width cost : Nat) : Nat :=
  if cost + 19 ≤ width then 12 else if cost + 5 ≤ width then 4 else 1

theorem price_priority (w cost : Nat) (room : cost + 4 ≤ w) :
    cost + bashWidth w cost + 1 ≤ w := by
  unfold bashWidth; split <;> first | omega | split <;> omega

theorem bash_visible (w cost : Nat) (room : cost + 5 ≤ w) :
    4 ≤ bashWidth w cost := by
  unfold bashWidth; split <;> first | omega | split <;> omega

def compactFooter := [12,16,17,24,25,28,31,44,92].map fun width =>
  let cost := "≈$0.95".length
  let bash := bashWidth width cost
  [width, max (width - 2) (cost + bash + 1), (decide (4 ≤ bash)).toNat, (bash == 12).toNat]

def evidence (s : Session) :=
  [s.attempts, s.summaries, s.completed, s.projection.active,
   s.summaryCost.isSome.toNat, s.summaryCost.getD 0, ((savings s).getD 0 != 0).toNat,
   (savings s).isSome.toNat]

-- An estimate based on missing reads is reportable as an expense but
-- is not a comparable charge unless read and plain prices coincide.
def estimatedSummary (s : Session) (readRate : Nat) : Session :=
  let a := beginAttempt s
  let b := accept a (ticket a) ⟨10000,0,10000⟩ (some (price 10000 0 0 1000))
  if readRate = 10 then b else { b with comparable := false, batch := none }

def recovery :=
  let a := step (call {} 99000 0 0 0) .start
  let quote := fun id => Event.summary id ⟨10000,0,10000⟩ (some 31000000000)
  let retry := step (step a .start) (quote (ticket a))
  let paidOnce := step retry (quote (ticket retry))
  let duplicate := step paidOnce (quote (ticket retry))
  let installed := step duplicate (.install 99000 19000 8000 true)
  let restored := step installed (.resume 0 0)
  let changed := step installed (.resume 0 1)
  let corrupt := load {save installed 0 with valid := false} 0
  let failed := step (step {} .start) (.summary (1,0) {} none)
  let next := step (step failed (.resume 0 0)) .start
  let c := call {} 100000 0 0 0
  let d := finish (call (beginAttempt c) 1000 0 0 0 true) 100000 100000 50000 true
  let e := finish (call (beginAttempt d) 1000 0 0 0 true) 90000 90000 80000 true
  let calibrated := call (step e (.resume 0 0)) 85000 0 0 0
  let original := call {} 99000 0 0 0
  let estimate := finish (estimatedSummary original 2) 99000 99000 88000 true
  let equal := finish (estimatedSummary original 10) 99000 99000 86000 true
  ([retry,paidOnce,duplicate,installed,restored,call restored 98000 0 0 0,
    changed,call changed 98000 0 0 0] ++ List.replicate 7 corrupt ++
    [failed, step next (quote (ticket next)),d,e,calibrated,estimate,
     step estimate (.resume 0 0),equal]).map evidence

-- Durable state of one unique submission. A committed receipt contains
-- the already debited meter; replay only finishes its journal append.
inductive Durable where
  | submitted (s : Session)
  | committed (s : Session) (journaled : Bool)
  | settled (s : Session) (entries : Nat)

def recover : Durable → Durable
  | .submitted s => .settled (accept s (ticket s) {} none) 1
  | .committed s journaled => .settled s (journaled.toNat + (!journaled).toNat)
  | .settled s n => .settled s n

theorem replay_once (s : Session) (journaled : Bool) :
    recover (.committed s journaled) = .settled s 1 := by
  cases journaled <;> rfl

theorem recovery_idempotent (d : Durable) : recover (recover d) = recover d := by
  cases d <;> rfl

theorem lost_reply (s : Session) :
    let resumed := accept s (ticket s) {} none
    recover (.submitted s) = .settled resumed 1 ∧ savings resumed = none :=
  ⟨rfl, unknown_blocks s {}⟩

def recoveryRow (stage : Nat) : Durable → List Nat
  | .settled s entries => [stage,entries,1 + s.summaries,s.summaries,s.summaryCost.isSome.toNat,
      s.summaryCost.getD 0 / 10000000000]
  | _ => []

def summaryRecovery :=
  let waiting := beginAttempt {}
  let charged := accept waiting (ticket waiting) ⟨18,0,18⟩ (some 20000000000)
  ([.submitted waiting, .committed charged false, .committed charged true] : List Durable).zipIdx.flatMap
    fun (d, stage) => [recoveryRow stage (recover d), recoveryRow stage (recover (recover d))]

-- Flat input-only tariffs, in picodollars per token. Route replacement is
-- distinct from debiting: it cannot reprice previous calls, including unknowns.
structure Tariff where
  spent : Option Nat
  rate : Option Nat

def move (s : Tariff) (destination : Option Nat) := {s with rate := destination}

def chargeInput (s : Tariff) (tokens : Nat) : Tariff :=
  {s with spent := do
    let past ← s.spent
    let price ← s.rate
    return past + tokens * price}

theorem destination_only (s : Tariff) (rate tokens : Nat) :
    (move s (some rate)).spent = s.spent ∧
    (chargeInput (move s (some rate)) tokens).spent = s.spent.map (· + tokens * rate) ∧
    (chargeInput (move s none) tokens).spent = none := by
  cases s with | mk past old => cases past <;> exact ⟨rfl, rfl, rfl⟩

def migration :=
  let a := chargeInput ⟨some 0, some 1000000⟩ 1000
  let b := chargeInput (move a (some 1000000000)) 1000
  [[a.spent.getD 0, b.spent.getD 0, (Spending.policy (some 100000000000) b.spent == .allow).toNat]]

end Coder.SessionEconomics
