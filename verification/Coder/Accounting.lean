import Coder.System.Levels
import Coder.ProviderCache

/- Prices are nonnegative integer nanodollars. A provider can report cost
   separately from token counts. Missing data leaves a useful subtotal. -/
namespace Coder.Accounting

@[coder_level 0] structure Call where
  input : Nat := 0
  cached : Nat := 0
  output : Nat := 0
  counted : Bool := false
  charge : Option Nat := none
  quote : Nat := 0

structure Ledger where
  calls : Nat := 0
  input : Nat := 0
  cached : Nat := 0
  output : Nat := 0
  cost : Nat := 0
  extra : Nat := 0
  complete : Bool := true
  priced : Bool := true

@[coder_level 0] def rounded (n : Nat) :=
  let whole := n / 1000
  let part := n % 1000
  if part > 500 ∨ (part = 500 ∧ whole % 2 = 1) then (whole + 1) * 1000
  else whole * 1000

def record (s : Ledger) (c : Call) : Ledger :=
  let cost := match c.charge with
    | none => s.cost
    | some amount => rounded (s.cost + amount)
  let protectedCost := s.cost + s.extra + max (c.charge.getD 0) c.quote
  { calls := s.calls + 1, input := s.input + c.input, cached := s.cached + c.cached,
    output := s.output + c.output, cost, extra := protectedCost - cost,
    complete := s.complete && c.counted, priced := s.priced && c.charge.isSome }

theorem quote_floor (s : Ledger) (c : Call) :
    let after := record s c
    s.cost + s.extra + max (c.charge.getD 0) c.quote ≤ after.cost + after.extra := by
  simp only [record]
  omega

theorem complete_iff (s : Ledger) (calls : List Call) :
    (calls.foldl record s).complete = true ↔
      s.complete = true ∧ ∀ c ∈ calls, c.counted = true := by
  induction calls generalizing s with
  | nil => simp
  | cons c cs ih => simp [ih, record, and_assoc]

theorem priced_iff (s : Ledger) (calls : List Call) :
    (calls.foldl record s).priced = true ↔
      s.priced = true ∧ ∀ c ∈ calls, c.charge.isSome = true := by
  induction calls generalizing s with
  | nil => simp
  | cons c cs ih => simp [ih, record, and_assoc]

@[coder_level 0] def publish (known : Bool) (subtotal : Nat) : Option Nat :=
  if known then some subtotal else none

@[coder_level 2] theorem unknown_persists (s : Ledger) (calls : List Call) (h : s.priced = false) :
    let final := calls.foldl record s
    publish final.priced final.cost = none := by
  have missing : (calls.foldl record s).priced ≠ true := by
    intro final
    have prior := ((priced_iff s calls).mp final).1
    simp [h] at prior
  simp [publish, missing]

@[coder_level 0] theorem zero_visible (known : Bool) :
    publish known 0 = some 0 ↔ known = true := by cases known <;> decide

-- An unknown cost does not hide known tokens, and a missing token count
-- does not hide a provider quote.
theorem independent (s : Ledger) (c : Call) (prior : s.priced = true)
    (missing : c.counted = false) (quoted : c.charge.isSome = true) :
    let after := record s c
    publish after.complete after.input = none ∧
    publish after.priced after.cost = some after.cost := by
  simp [publish, record, missing, prior, quoted]

theorem unpriced_counts (s : Ledger) (c : Call) (prior : s.complete = true)
    (counts : c.counted = true) (missing : c.charge = none) :
    let after := record s c
    publish after.priced after.cost = none ∧
    publish after.complete after.input = some (s.input + c.input) := by
  simp [publish, record, prior, counts, missing]

@[coder_level 0] def row (s : Ledger) :=
  [s.calls, s.input, s.cached, s.output, s.cost, s.extra, s.complete.toNat, s.priced.toNat]

@[coder_level 0] def encode (value : Option Nat) := (value.map Nat.succ).getD 0

@[coder_level 0] theorem encoding_exact (a b : Option Nat) : encode a = encode b ↔ a = b := by
  cases a <;> cases b <;> simp [encode]

-- After the fixture's first tool result, either a cap prevents a
-- follow-up or a second response completes the task.
@[coder_level 0] inductive Stop | done | turns | cost deriving DecidableEq

def afterTool (s : Ledger) (turns cost : Option Nat) : Stop :=
  if cost.any (fun cap => !s.priced || decide (cap ≤ s.cost + s.extra)) then .cost
  else if turns.any (fun cap => decide (cap ≤ s.calls)) then .turns
  else .done

theorem cost_stop (s : Ledger) (turns : Option Nat) (cap : Nat)
    (limit : cap ≤ s.cost + s.extra) : afterTool s turns (some cap) = .cost := by
  simp [afterTool, limit]

theorem turn_stop (s : Ledger) (cap : Nat) (limit : cap ≤ s.calls) :
    afterTool s (some cap) none = .turns := by
  simp [afterTool, limit]

@[coder_level 0] def harborRow (s : Ledger) (i : Nat) (stop : Stop) :=
  let micros := s.cost / 1000
  [i, stop.ctorIdx, s.calls, s.input, s.cached, s.output, micros, s.complete.toNat, s.priced.toNat] ++
    [s.input, s.cached, s.output].map (fun n => encode (publish s.complete n)) ++
    [encode (publish s.priced micros)]

-- Supplied rates here are nanodollars/token, not Pricing.call's microdollars.
@[coder_level 1] def metered (q : ProviderCache.Request) : Call :=
  let counts : Pricing.Counts := ⟨q.input,q.reads.getD 0,q.writes,q.extended⟩
  let counted := (Pricing.split counts).isSome
  {input := q.input, cached := if counted then counts.cached else 0, output := q.output,
    counted, charge := ProviderCache.meter q}

def pricedCall (input cached output : Nat) : Call :=
  metered ⟨input,some cached,0,0,output,[10000,1000,10000,10000,50000]⟩

@[coder_level 2] def trials : List (List Nat) :=
  let full := pricedCall 100 10 20
  let zero := pricedCall 0 0 0
  let quoted : Call := {charge := some 5000000, quote := 5000000}
  let unpriced := {full with charge := none}
  let cases : List (Call × Call × Option Nat × Option Nat) := [
    (full,full,none,none), (full,{},none,none), (full,quoted,none,none),
    (zero,zero,none,none), (unpriced,unpriced,none,none),
    (full,full,some 1,none), (full,full,none,some 1000000)]
  cases.zipIdx.map fun ((first,second,turns,cost),i) =>
    let initial := record {} first
    let stop := afterTool initial turns cost
    harborRow (if stop = .done then record initial second else initial) i stop

-- Each field is absent, valid, or present but rejected. For a flag,
-- only literal true is valid. A missing flag supports older sessions.
@[coder_level 0] inductive Field | counted | input | output | known | cost | extra
  deriving DecidableEq

@[coder_level 0] def tokenFields : List Field := [.counted, .input, .output]
@[coder_level 0] def priceFields : List Field := [.known, .cost, .extra]

@[coder_level 0] abbrev Evidence := Field → Option Bool

def optional : Field → Bool
  | .input | .output | .cost => false
  | _ => true

def confirmed (fields : List Field) (m : Evidence) (empty : Bool) :=
  fields.all fun f => (m f).getD (optional f || empty)

theorem confirmed_iff (fs : List Field) (m : Evidence) (empty : Bool) :
    confirmed fs m empty = true ↔
      ∀ f ∈ fs, m f = some true ∨ (m f = none ∧ (optional f = true ∨ empty = true)) := by
  rw [confirmed, List.all_eq_true]
  apply forall_congr'
  intro f
  cases h : m f <;> simp

theorem rejected_field (fs : List Field) (m : Evidence) (empty : Bool)
    (f : Field) (mem : f ∈ fs) (bad : m f = some false) :
    confirmed fs m empty = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have := (confirmed_iff fs m empty).mp ok f mem
  simp [bad] at this

theorem required_field (fs : List Field) (m : Evidence) (f : Field)
    (mem : f ∈ fs) (required : optional f = false) (absent : m f = none) :
    confirmed fs m false = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have := (confirmed_iff fs m false).mp ok f mem
  simp [absent, required] at this

@[coder_level 0] def saved (s : Ledger) : Evidence
  | .counted => some s.complete
  | .known => some s.priced
  | _ => some true

theorem roundtrip (s : Ledger) (empty : Bool) :
    confirmed tokenFields (saved s) empty = s.complete ∧
    confirmed priceFields (saved s) empty = s.priced := by
  simp [confirmed, saved, tokenFields, priceFields]

@[coder_level 2] theorem history_counts (s : Ledger) (calls : List Call) :
    let final := calls.foldl record s
    confirmed tokenFields (saved final) (final.calls == 0) = true ↔
      s.complete = true ∧ ∀ c ∈ calls, c.counted = true := by
  dsimp only
  rw [(roundtrip _ _).1, complete_iff]

@[coder_level 2] theorem history_price (s : Ledger) (calls : List Call) :
    let final := calls.foldl record s
    confirmed priceFields (saved final) (final.calls == 0) = true ↔
      s.priced = true ∧ ∀ c ∈ calls, c.charge.isSome = true := by
  dsimp only
  rw [(roundtrip _ _).2, priced_iff]

-- The same field lists and absence defaults determine the Rust predicates.
@[coder_level 0] def Field.key : Field → String
  | .counted => "usage_complete"
  | .input => "input_tokens"
  | .output => "output_tokens"
  | .known => "cost_known"
  | .cost => "cost_usd"
  | .extra => "cost_limit_extra_usd"

@[coder_level 0] def Field.test : Field → String
  | .counted | .known => "|v| v == true"
  | .input | .output => "Value::is_u64"
  | .cost | .extra => "|v| amount(v).is_some()"

@[coder_level 0] def Field.rust (f : Field) : String :=
  let sep := if f = .extra then "\n            ." else "."
  let check := if optional f then "is_none_or(" else "map_or(empty, "
  "meta" ++ sep ++ "get(\"" ++ f.key ++ "\")" ++ sep ++ check ++ f.test ++ ")"

@[coder_level 0] def render (name : String) (fields : List Field) :=
  "pub(crate) fn " ++ name ++ "(meta: &Value, empty: bool) -> bool {\n    " ++
  String.intercalate "\n        && " (fields.map Field.rust) ++ "\n}\n"

@[coder_level 0] def source : String :=
  "//! Saved usage policy checked against Coder.Accounting in Lean.\n\n" ++
  "// Rust guideline compliant 2026-08-12\n\nuse serde_json::Value;\n\n" ++
  "pub(crate) fn amount(value: &Value) -> Option<f64> {\n" ++
  "    value.as_f64().filter(|n| n.is_finite() && *n >= 0.0)\n}\n\n" ++
  render "complete" tokenFields ++ "\n" ++ render "priced" priceFields

-- The same two questions are answered by each of six reporting paths.
def views (m : Evidence) : List Nat :=
  (List.replicate 6 [(confirmed tokenFields m false).toNat,
    (confirmed priceFields m false).toNat]).flatten

@[coder_level 0] def legacy : Evidence
  | .counted | .known | .extra => none
  | _ => some true

@[coder_level 0] def reject (f : Field) (m : Evidence) : Evidence :=
  fun k => if k = f then some false else m k

-- A bad partition cannot contribute phantom reads, whereas a missing
-- tariff does not erase valid measured usage. Neither supplies a charge.
@[coder_level 2] theorem invalid_meter (s : Ledger) (q : ProviderCache.Request)
    (bad : ¬ Pricing.Valid ⟨q.input,q.reads.getD 0,q.writes,q.extended⟩) :
    let t := record s (metered q)
    t.input = s.input + q.input ∧ t.output = s.output + q.output ∧ t.cached = s.cached ∧
    t.complete = false ∧ t.priced = false ∧ t.cost = s.cost := by
  simp [metered,record,ProviderCache.meter,ProviderCache.quote,Pricing.bad_counts _ _ _ bad,
    Pricing.invalid _ bad]

@[coder_level 2] theorem impossible_hit (s : Ledger) (n h out : Nat) (bad : n < h) :
    let t := record s (pricedCall n h out)
    t.input = s.input + n ∧ t.output = s.output + out ∧ t.cached = s.cached ∧
    t.complete = false ∧ t.priced = false ∧ t.cost = s.cost := by
  exact invalid_meter s ⟨n,some h,0,0,out,[10000,1000,10000,10000,50000]⟩
    (by simp [Pricing.Valid, Nat.not_le.mpr bad])

@[coder_level 2] theorem missing_rates (s : Ledger) (q : ProviderCache.Request)
    (valid : Pricing.Valid ⟨q.input,q.reads.getD 0,q.writes,q.extended⟩) (absent : q.rates = []) :
    let t := record s (metered q)
    t.cached = s.cached + q.reads.getD 0 ∧ t.complete = s.complete ∧
    t.priced = false ∧ t.cost = s.cost := by
  simp [metered,record,ProviderCache.meter,ProviderCache.quote,Pricing.estimate,
    Pricing.valid_split _ valid,absent,guard]
  rfl

@[coder_level 2] theorem split_control (s : Ledger) :
    let bad := metered ⟨513,some 384,25,26,2,[20,2,24,40,60]⟩
    let unknown := metered ⟨513,some 384,25,5,2,[]⟩
    (record s bad).cached = s.cached ∧ (record s unknown).cached = s.cached + 384 ∧
    bad.counted = false ∧ unknown.counted = true ∧ bad.charge = none ∧ unknown.charge = none := by
  exact ⟨Nat.add_zero _,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 2] theorem rounded_unmeasured :
    let sample : ProviderCache.Request := ⟨3,none,0,0,0,[100,10,125,250,500]⟩
    let next := record {} (metered sample)
    ProviderCache.charge sample = none ∧ (metered sample).charge = some 300 ∧
    next.cost = 0 ∧ next.extra = 300 ∧ next.priced = true := by decide
end Coder.Accounting
