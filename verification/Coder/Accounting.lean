/- Prices are nonnegative integer nanodollars. A provider can report cost
   separately from token counts. Missing data leaves a useful subtotal. -/
namespace Coder.Accounting

structure Call where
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

def rounded (n : Nat) :=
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

def publish (known : Bool) (subtotal : Nat) : Option Nat :=
  if known then some subtotal else none

theorem unknown_persists (s : Ledger) (calls : List Call) (h : s.priced = false) :
    let final := calls.foldl record s
    publish final.priced final.cost = none := by
  have missing : (calls.foldl record s).priced ≠ true := by
    intro final
    have prior := ((priced_iff s calls).mp final).1
    simp [h] at prior
  simp [publish, missing]

theorem zero_visible (known : Bool) :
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

def row (s : Ledger) :=
  [s.calls, s.input, s.cached, s.output, s.cost, s.extra, s.complete.toNat, s.priced.toNat]

def encode (value : Option Nat) := (value.map Nat.succ).getD 0

theorem encoding_exact (a b : Option Nat) : encode a = encode b ↔ a = b := by
  cases a <;> cases b <;> simp [encode]

def harborRow (s : Ledger) (i : Nat) :=
  let micros := s.cost / 1000
  [i, s.input, s.cached, s.output, micros, s.complete.toNat, s.priced.toNat] ++
    [s.input, s.cached, s.output].map (fun n => encode (publish s.complete n)) ++
    [encode (publish s.priced micros)]

def pricedCall (input cached output : Nat) : Call :=
  {input, cached, output, counted := true,
   charge := some ((input - cached) * 10000 + cached * 1000 + output * 50000)}

def trials : List (List Nat) :=
  let full := pricedCall 100 10 20
  let zero := pricedCall 0 0 0
  let quoted : Call := {charge := some 5000000, quote := 5000000}
  let unpriced := {full with charge := none}
  [[full,full],[full,{}],[full,quoted],[zero,zero],[unpriced,unpriced]].zipIdx.map fun (calls,i) =>
    harborRow (calls.foldl record {}) i

end Coder.Accounting
