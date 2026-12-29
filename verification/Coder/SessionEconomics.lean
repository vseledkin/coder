import Coder.System.Levels
import Coder.Pricing

-- Session charges are in integer picodollars.
namespace Coder.SessionEconomics

@[coder_level 0] structure Counts where
  input : Nat := 0
  read : Nat := 0
  missing : Nat := 0

@[coder_invariant, coder_level 0] def Counts.valid (a : Counts) := a.read + a.missing ≤ a.input

@[coder_level 0] def merge (a b : Counts) : Counts :=
  ⟨a.input + b.input, a.read + b.read, a.missing + b.missing⟩

@[coder_level 0] theorem commutes (a b : Counts) : merge a b = merge b a := by
  simp [merge, Nat.add_comm]

@[coder_level 0] theorem associates (a b c : Counts) : merge (merge a b) c = merge a (merge b c) := by
  simp [merge, Nat.add_assoc]

@[coder_level 0] theorem preserves (a b : Counts) (ha : a.valid) (hb : b.valid) : (merge a b).valid := by
  simp only [Counts.valid, merge] at *
  omega

@[coder_level 0] theorem measured (c : Pricing.Counts) (ok : Pricing.Valid c) :
    Counts.valid ⟨c.input, c.cached, 0⟩ ∧ c.cached + (c.input - c.cached) = c.input := by
  unfold Pricing.Valid at ok
  simp [Counts.valid]; omega

@[coder_level 0] theorem separate (plain read write : Nat) :
    Counts.valid ⟨plain + read + write, read, 0⟩ := by
  simp [Counts.valid]; omega

@[coder_level 0] def tenths (c : Counts) :=
  (1000 * c.read + if c.missing = 0 then c.input / 2 else 0) / c.input

@[coder_level 0] theorem bounded (c : Counts) (ok : c.valid) (pos : 0 < c.input) : tenths c ≤ 1000 := by
  unfold Counts.valid at ok
  apply Nat.le_of_lt_succ
  rw [tenths, Nat.div_lt_iff_lt_mul pos]
  split <;> omega

@[coder_level 0] theorem lower_bound (c : Counts) (hits : Nat)
    (partialData : c.missing ≠ 0) (observed : c.read ≤ hits) :
    tenths c * c.input ≤ 1000 * hits := by
  simp only [tenths, ite_eq_right partialData, Nat.add_zero]
  exact Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_left _ observed)

@[coder_level 0] theorem nearest (c : Counts) (known : c.missing = 0) (pos : 0 < c.input) :
    let value := tenths c * c.input
    2 * value ≤ 2000 * c.read + c.input ∧ 2000 * c.read < 2 * value + c.input := by
  have h := Nat.div_add_mod (1000 * c.read + c.input / 2) c.input
  have h' := Nat.mod_lt (1000 * c.read + c.input / 2) pos
  simp only [tenths, ite_eq_left known, Nat.mul_comm _ c.input]
  omega

@[coder_level 0] def percent (c : Counts) : String :=
  let n := tenths c
  let mark := if c.missing = 0 then "" else "≥"
  if c.input = 0 || (c.read = 0 && c.missing ≠ 0) then ""
  else if n = 0 && c.read > 0 then if c.missing = 0 then "<0.1%" else ">0%"
  else if n = 1000 && c.read < c.input then ">99.9%"
  else mark ++ toString (n / 10) ++ (if n % 10 = 0 then "" else "." ++ toString (n % 10)) ++ "%"

@[coder_level 0] def accumulate (old next : Option Nat) : Option Nat := do return (← old) + (← next)

@[coder_level 0] theorem unpriced (cost : Option Nat) :
    accumulate none cost = none ∧ accumulate cost none = none := by
  cases cost <;> exact ⟨rfl, rfl⟩

@[coder_level 0] theorem fits_footer (left right width : Nat) (budget : right + 4 ≤ width)
    (fits : left ≤ width - (right + 4)) : 2 + left + right + 2 ≤ width := by omega

@[coder_level 0] theorem no_overhead_credit (old new overhead : Nat) :
    (old + overhead) - (new + overhead) = old - new := by omega

-- Only submitted requests with billing evidence contribute known charges.
@[coder_level 1] structure Session where
  counts : Counts := {}
  spent : Option Nat := some 0
  attempts : Nat := 0
  summaries : Nat := 0
  completed : Nat := 0
  removed : Nat := 0
  summaryCost : Option Nat := some 0
  estimated : Bool := false
  batch : Option Nat := none

@[coder_level 1] def beginAttempt (s : Session) : Session := {s with attempts := s.attempts + 1, batch := some 0}

@[coder_level 0] def ticket (s : Session) := (s.attempts, s.summaries)

@[coder_level 1] def request (s : Session) (c : Counts) (charge : Option Nat) : Session :=
  {s with counts := merge s.counts c, spent := accumulate s.spent charge}

@[coder_level 1] def accept (s : Session) (id : Nat × Nat) (counts : Counts) (cost : Option Nat) : Session :=
  if id = ticket s then
    { request s counts cost with
      summaries := s.summaries + 1,
      summaryCost := accumulate s.summaryCost cost, batch := accumulate s.batch cost }
  else s

theorem duplicate_ignored (s : Session) (c : Counts) (price : Option Nat) :
    let after := accept s (ticket s) c price
    accept after (ticket s) c price = after := by
  simp [accept, ticket]

theorem old_attempt_ignored (s : Session) (c : Counts) (price : Option Nat) :
    accept (beginAttempt s) (ticket s) c price = beginAttempt s := by
  simp [accept, ticket, beginAttempt]

@[coder_level 1] theorem charge_without_reads (s : Session) (c : Counts) (price : Nat) :
    let next := accept s (ticket s) c (some price)
    next.spent = accumulate s.spent (some price) ∧
    next.summaryCost = accumulate s.summaryCost (some price) := by
  simp [accept, request]

@[coder_level 1] theorem unknown_blocks (s : Session) (c : Counts) :
    (accept s (ticket s) c none).summaryCost = none ∧
    (accept s (ticket s) c none).spent = none := by
  simp [accept, request, (unpriced _).2]

@[coder_level 1] def finish (s : Session) (before after : Nat) : Session :=
  {s with completed := s.completed + 1, removed := s.removed + (before - after)}

@[coder_level 1] theorem installation_preserves_billing (s : Session) (before after : Nat) :
    let next := finish s before after
    next.spent = s.spent ∧ next.summaryCost = s.summaryCost ∧ next.counts = s.counts := by
  exact ⟨rfl, rfl, rfl⟩

-- Abstract a checked snapshot seal. The runtime comparison tests the actual
-- encoding and digest, including invalid fields and route changes.
@[coder_level 1] structure Saved where
  version : Nat
  scope : Nat
  payload : Session
  valid : Bool

@[coder_level 1] def save (s : Session) (scope : Nat) : Saved := ⟨2, scope, s, true⟩

-- Model the persistent fields; the per-attempt batch is transient.
@[coder_level 1] def load (v : Saved) (_scope : Nat) : Session :=
  if v.valid && (v.version = 1 || v.version = 2) then {v.payload with batch := none}
  else {}

theorem roundtrip (s : Session) (route : Nat) :
    load (save s route) route = {s with batch := none} := rfl

@[coder_level 1] theorem changed_model (s : Session) (old new : Nat) :
    load (save s old) new = load (save s old) old := rfl

@[coder_level 1] theorem legacy_billing (s : Session) (old new : Nat) :
    load ⟨1, old, s, true⟩ new = load (save s old) new := rfl

@[coder_level 1] theorem corrupt_snapshot (v : Saved) (scope : Nat)
    (bad : v.valid = false ∨ (v.version ≠ 1 ∧ v.version ≠ 2)) :
    (load v scope).summaries = 0 ∧ (load v scope).removed = 0 := by
  rcases bad with h | ⟨h, h'⟩ <;> simp_all [load]

-- The reference scenario converts two microdollar tiers to picodollars, with separate
-- input, cache-read, cache-write and output rates.
@[coder_level 1] def price (input read write output : Nat) :=
  let rates := if input > 100000 then [20,4,24,48,40] else [10,2,12,24,30]
  (ProviderCache.quote input read write 0 output rates).map (· * 1000000)

@[coder_level 1] inductive Event where
  | start
  | summary (id : Nat × Nat) (c : Counts) (charge : Option Nat)
  | install (before after : Nat)
  | ordinary (counts : Counts) (cost : Option Nat)
  | resume (old new : Nat)

@[coder_level 1] def step (s : Session) : Event → Session
  | .start => beginAttempt s
  | .summary id c cost => accept s id c cost
  | .install before after => finish s before after
  | .ordinary c cost => request s c cost
  | .resume old new => load (save s old) new

theorem unknown_persists (s : Session) (events : List Event) (h : s.summaryCost = none) :
    (events.foldl step s).summaryCost = none := by
  induction events generalizing s with
  | nil => exact h
  | cons e es ih =>
    rw [List.foldl_cons]; apply ih
    cases e <;> simp [step, request, accept, finish, beginAttempt, load, save, h, accumulate]
    all_goals split <;> simp [h]

-- A restart discards the live batch, never the durable charges or counts.
@[coder_level 0] def durable (s : Session) := {s with batch := none}

theorem history_resume (s : Session) (xs ys : List Event) (scope : Nat) :
    durable ((xs ++ ys).foldl step s) =
      durable (ys.foldl step (load (save (xs.foldl step s) scope) scope)) := by
  have resume (events : List Event) (a : Session) :
      durable (events.foldl step a) = durable (events.foldl step (durable a)) := by
    induction events generalizing a with
    | nil => rfl
    | cons e es ih =>
      rw [List.foldl_cons, List.foldl_cons, ih (step a e), ih (step (durable a) e)]
      have eq : durable (step a e) = durable (step (durable a) e) := by
        cases e <;> try rfl
        rename_i id c cost
        by_cases h : id = (a.attempts, a.summaries) <;>
          simp [step, accept, durable, request, ticket, h]
      rw [eq]
  rw [List.foldl_append]
  exact resume ys _

-- For a verified v1 ledger, migrating, saving as v2 and reopening on
-- another route cannot change the durable result of any continuation.
theorem upgrade_history (s : Session) (old current next : Nat) (events : List Event) :
    let upgraded := save (load ⟨1, old, s, true⟩ current) current
    durable (events.foldl step (load upgraded next)) = durable (events.foldl step s) := by
  exact (history_resume s [] events current).symm

@[coder_level 1] def call (s : Session) (input read write output : Nat) (summary := false) : Session :=
  let cost := price input read write output
  let c := Counts.mk input read 0
  if summary then step s (.summary (ticket s) c cost) else step s (.ordinary c cost)

@[coder_level 0] def snapshot (s : Session) :=
  [s.counts.input, s.counts.read, s.removed, s.spent.getD 0 / 1000000,
   s.summaryCost.getD 0] ++ (percent s.counts).toList.map Char.toNat

def trace : List (List Nat) :=
  let a := call {} 100000 80000 0 1000
  let b := call (step a .start) 10000 0 0 1000 true
  let c := step b (.install 120000 30000)
  let d := call (step c (.resume 1 1)) 40000 0 0 1000
  let e := call (step d .start) 5000 0 0 0 true
  let f := call (step e .start) 4000 2000 1000 100 true
  let g := step f (.install 60000 20000)
  let h := call g 30000 20000 0 500
  let i := call h 140000 0 0 1
  let j := call i 10000 10000 0 0
  [a,b,c,d,e,f,g,h,i,j].map snapshot

@[coder_level 0] def ratios := ([⟨0,0,0⟩, ⟨20,0,0⟩, ⟨20,20,0⟩, ⟨10000,1,0⟩, ⟨10000,9999,0⟩,
    ⟨2000,1,0⟩, ⟨3,2,1⟩, ⟨10,0,10⟩, ⟨10000,1,9999⟩] : List Counts).map fun c =>
  (percent c).toList.map Char.toNat

-- Compare complete rendered notices and the footer, including spacing.
@[coder_level 0] def notice (s : Session) :=
  let mills := (s.batch.getD 0 + 500000000) / 1000000000
  let digits := toString (1000 + mills % 1000)
  ("Compaction cost $" ++ toString (mills / 1000) ++ "." ++ (digits.drop 1).toString).toList.map Char.toNat

-- One successful summary and two ordinary charges. This fixture has an
-- exact whole-cent cost; no claim about rounding fractional cents.
@[coder_level 2] def footerState : Session :=
  let first := call (beginAttempt (call {} 100000 80000 0 1000)) 10000 0 0 1000 true
  call (finish first 120000 30000) 40000 0 0 1000

@[coder_level 0] def wholeCents (spent : Option Nat) : String :=
  match spent with
  | none => "?"
  | some p =>
    let cents := p / 10000000000
    "$" ++ toString (cents / 100) ++ "." ++ ((toString (100 + cents % 100)).drop 1).toString

@[coder_level 2] theorem footer_amount :
    footerState.spent = some 950000000000 ∧ wholeCents footerState.spent = "$0.95" ∧
    footerState.counts.input = 150000 ∧ footerState.counts.read = 80000 := by decide

def display : List (List Nat) :=
  let first := call (beginAttempt (call {} 100000 80000 0 1000)) 10000 0 0 1000 true
  let s := footerState
  let failed := call (beginAttempt s) 5000 0 0 0 true
  let second := call (beginAttempt failed) 4000 2000 1000 100 true
  let last := call (beginAttempt (call {} 10000 10000 0 0)) 10000 0 0 1 true
  let label := "voice off   bash off   cache: " ++ percent s.counts ++ " · " ++ wholeCents s.spent
  let left := "  fixture   ? for shortcuts"
  let gap := String.ofList (List.replicate (100 - 2 - left.length - label.length) ' ')
  [notice first, notice second, notice last, (left ++ gap ++ label).toList.map Char.toNat]

-- Whole settled rows, not just label presence. Model and effort stay
-- together when there is room, then the ratio appears and the hint returns.
@[coder_level 2] def footerSamples : List (List Nat) :=
  let left := "model · high"
  let hint := left ++ "   ? for shortcuts"
  let ratio := percent footerState.counts
  let cost := wholeCents footerState.spent
  let full := "cache: " ++ ratio ++ " · " ++ cost
  let voice := "voice off   "
  let bash := "bash on   "
  let off := "bash off   "
  let row := fun (width : Nat) (model right : String) =>
    let gap := String.ofList (List.replicate (width - 4 - model.length - right.length) ' ')
    "  " ++ model ++ gap ++ right
  [row 12 "…" cost, row 40 left (off ++ cost), row 60 left (voice ++ off ++ cost),
   row 61 left (voice ++ off ++ full),
   row 100 hint (voice ++ off ++ full), "bash " ++ cost, row 40 left (bash ++ cost),
   row 60 left (voice ++ bash ++ full), row 61 left (voice ++ bash ++ full),
   row 100 hint (voice ++ bash ++ full)].map (·.toList.map Char.toNat)

-- Trade the three-column separator and outer padding for a short label.
@[coder_level 0] def bashWidth (width cost : Nat) : Nat :=
  if cost + 14 ≤ width then 7 else if cost + 5 ≤ width then 4 else 1

@[coder_level 0] theorem price_priority (w cost : Nat) (room : cost + 4 ≤ w) :
    cost + bashWidth w cost + 1 ≤ w := by
  unfold bashWidth; split <;> first | omega | split <;> omega

@[coder_level 0] theorem bash_visible (w cost : Nat) (room : cost + 5 ≤ w) :
    4 ≤ bashWidth w cost := by
  unfold bashWidth; split <;> first | omega | split <;> omega

-- Without permission the word "off" is never shortened: a bare "bash" means on.
@[coder_level 0] def bashOffWidth (width cost : Nat) : Nat := if cost + 15 ≤ width then 8 else 0

@[coder_level 0] theorem bash_state_visible (w cost : Nat) (room : cost + 15 ≤ w) :
    bashWidth w cost = 7 ∧ bashOffWidth w cost = 8 := by
  have : cost + 14 ≤ w := by omega
  simp [bashWidth, bashOffWidth, this, room]

@[coder_level 0] def compactFooter := [12,16,17,19,20,21,28,31,44,92].map fun width =>
  let cost := "≈$0.95".length
  let bash := bashWidth width cost
  [width, max (width - 2) (cost + bash + 1), (decide (4 ≤ bash)).toNat, (bash == 7).toNat,
    (bashOffWidth width cost == 8).toNat]

@[coder_level 0] def evidence (s : Session) :=
  [s.attempts, s.summaries, s.completed, s.removed,
   s.summaryCost.isSome.toNat, s.summaryCost.getD 0, s.estimated.toNat]

-- Old estimates are not part of the new ledger or rendered history.
def legacyLedger :=
  let original := finish (call (beginAttempt (call {} 10000 5000 0 0)) 1000 0 0 0 true) 10000 8000
  let legacy : Saved := ⟨1, 0, original, true⟩
  let upgraded := save (load legacy 0) 0
  let row := fun (v : Saved) (route : Nat) =>
    let s := load v route
    [v.version, s.spent.getD 0 / 1000000, s.counts.input, s.counts.read, s.counts.missing] ++
      evidence s ++ (percent s.counts).toList.map Char.toNat
  let history := "Context compacted: 10,000 → ~8,000 tokens · transcript archived · "
  [row legacy 0, row upgraded 1] ++ List.replicate 3 (history.toList.map Char.toNat ++ notice original)

-- A split summary bills both requests once. Compare PTY labels, then
-- actual metadata on disk before and after a model switch without a call.
def compactionTotals :=
  let initial := call (call {} 20000 10000 0 1000) 30000 0 0 1000
  let part := call (beginAttempt initial) 10000 0 0 1000 true
  let compacted := call part 1000 0 0 1000 true
  let resumed := step compacted (.resume 0 0)
  let continued := call resumed 5000 0 0 1000
  let metrics := fun (s : Session) =>
    let cents := s.spent.getD 0 / 10000000000
    ("cache: " ++ percent s.counts ++ " · $0." ++ toString cents).toList.map Char.toNat
  let billing := fun (s : Session) =>
    [s.counts.input, s.counts.read, s.spent.getD 0 / 1000000, s.summaryCost.getD 0]
  [metrics compacted, metrics resumed, metrics continued, billing continued,
   billing (step continued (.resume 0 1))]

-- This 10k summary is in the lower tier. Missing reads are not measured
-- zero; the metered estimate is exact for any valid split at equal rates.
@[coder_level 1] def summarySample (readRate : Nat) : ProviderCache.Request :=
  ⟨10000,none,0,0,1000,[10,readRate,12,24,30]⟩

@[coder_level 1] theorem equal_summary (hits : Nat) (valid : hits ≤ 10000) :
    let q := summarySample 10
    ProviderCache.charge q = none ∧
    ProviderCache.charge {q with reads := some hits} = ProviderCache.meter q := by
  refine ⟨rfl, ?_⟩
  exact ProviderCache.equal_reads 10000 hits 0 0 1000 10 12 24 30 (by simp [Pricing.Valid,valid])

def estimatedSummary (s : Session) (readRate : Nat) : Session :=
  let a := beginAttempt s
  let cost := (ProviderCache.meter (summarySample readRate)).map (· * 1000000)
  let b := accept a (ticket a) ⟨10000,0,10000⟩ cost
  {b with estimated := b.estimated || readRate != 10}

def recovery :=
  let a := step (call {} 99000 0 0 0) .start
  let quote := fun id => Event.summary id ⟨10000,0,10000⟩ (some 31000000000)
  let retry := step (step a .start) (quote (ticket a))
  let paidOnce := step retry (quote (ticket retry))
  let duplicate := step paidOnce (quote (ticket retry))
  let installed := step duplicate (.install 99000 88000)
  let restored := step installed (.resume 0 0)
  let changed := step installed (.resume 0 1)
  let corrupt := load {save installed 0 with valid := false} 0
  let failed := step (step {} .start) (.summary (1,0) {} none)
  let next := step (step failed (.resume 0 0)) .start
  let c := call {} 100000 0 0 0
  let d := finish (call (beginAttempt c) 1000 0 0 0 true) 100000 50000
  let e := finish (call (beginAttempt d) 1000 0 0 0 true) 90000 80000
  let continued := call (step e (.resume 0 0)) 85000 0 0 0
  let original := call {} 99000 0 0 0
  let estimate := finish (estimatedSummary original 2) 99000 88000
  let equal := finish (estimatedSummary original 10) 99000 86000
  ([retry,paidOnce,duplicate,installed,restored,call restored 98000 0 0 0,
    changed,call changed 98000 0 0 0] ++ List.replicate 7 corrupt ++
    [failed, step next (quote (ticket next)),d,e,continued,estimate,
     step estimate (.resume 0 0),equal]).map evidence

-- Durable state of one unique submission. A committed receipt contains
-- the already debited meter; replay only finishes its journal append.
@[coder_level 1] inductive Durable where
  | submitted (s : Session)
  | committed (s : Session) (journaled : Bool)
  | settled (s : Session) (entries : Nat)

@[coder_level 1] def recover : Durable → Durable
  | .submitted s => .settled (accept s (ticket s) {} none) 1
  | .committed s journaled => .settled s (journaled.toNat + (!journaled).toNat)
  | .settled s n => .settled s n

@[coder_level 1] theorem replay_once (s : Session) (journaled : Bool) :
    recover (.committed s journaled) = .settled s 1 := by
  cases journaled <;> rfl

theorem recovery_idempotent (d : Durable) : recover (recover d) = recover d := by
  cases d <;> rfl

theorem lost_reply (s : Session) :
    let resumed := accept s (ticket s) {} none
    recover (.submitted s) = .settled resumed 1 ∧ resumed.summaryCost = none ∧ resumed.spent = none :=
  ⟨rfl, unknown_blocks s {}⟩

@[coder_level 0] def recoveryRow (stage : Nat) : Durable → List Nat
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
@[coder_level 1] structure Tariff where
  spent : Option Nat
  rate : Option Nat

@[coder_level 1] def move (s : Tariff) (destination : Option Nat) := {s with rate := destination}

@[coder_level 1] def chargeInput (s : Tariff) (tokens hits : Nat) : Tariff :=
  {s with spent := do
    let past ← s.spent
    let price ← s.rate
    return past + (← ProviderCache.flat tokens hits price)}

theorem destination_only (s : Tariff) (rate tokens hits : Nat) (ok : hits ≤ tokens) :
    (move s (some rate)).spent = s.spent ∧
    (chargeInput (move s (some rate)) tokens hits).spent = s.spent.map (· + tokens * rate) ∧
    (chargeInput (move s none) tokens hits).spent = none := by
  cases s with
  | mk past old => cases past <;> simp [move, chargeInput, ProviderCache.flat_agrees _ _ _ ok]

-- Local configured prices, not the legacy synchronized catalog. With
-- only input/output set, reads default to zero price and the two write
-- rates to one and two times input. No cache fields were reported.
@[coder_level 1] def migrationRequest (rate : Nat) : ProviderCache.Request :=
  ⟨1000,none,0,0,1,[rate,0,rate,2*rate,0]⟩

@[coder_level 1] def postMigration (s : Tariff) : Tariff :=
  {s with spent := do
    let past ← s.spent
    let price ← s.rate
    return past + (← ProviderCache.meter (migrationRequest price))}

-- Equal subtotals do not mean that the cache sample was measured.
@[coder_level 2] theorem migration_agrees (s : Tariff) (price : Nat) :
    ProviderCache.charge (migrationRequest price) = none ∧
    postMigration (move s (some price)) = chargeInput (move s (some price)) 1000 0 ∧
    (postMigration (move s (some price))).spent = s.spent.map (· + 1000 * price) ∧
    (postMigration (move s none)).spent = none := by
  have agree : ProviderCache.meter (migrationRequest price) = some (1000 * price) := by
    have ok : Pricing.Valid ⟨1000,0,0,0⟩ := by simp [Pricing.Valid]
    have long : (0:Int) ≤ 2 * price := by omega
    simp [ProviderCache.meter,migrationRequest,ProviderCache.quote,Pricing.estimate,
      Pricing.valid_split _ ok,Pricing.approved,guard,long]
  refine ⟨rfl,?_,?_,?_⟩ <;> cases s with
  | mk past old => cases past <;> simp [move,postMigration,chargeInput,agree,
      ProviderCache.flat_agrees 1000 0 price (by decide)]

@[coder_level 3] def migration :=
  let a := postMigration ⟨some 0, some 1000000⟩
  let b := postMigration (move a (some 1000000000))
  let evidence (rate : Nat) :=
    let q := migrationRequest rate
    [q.input,q.output,q.reads.isSome.toNat,q.reads.getD 0,q.writes]
  [[a.spent.getD 0, b.spent.getD 0, (Spending.policy (some 100000000000) b.spent == .allow).toNat],
    evidence 1000000, evidence 1000000000]

end Coder.SessionEconomics
