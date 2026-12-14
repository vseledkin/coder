import Coder.Accounting
import Coder.Spending

/- Caches partition input. A negative rate cannot offset a different
   category. Rates here are signed integer microdollars per token. -/
namespace Coder.Pricing

structure Counts where
  input : Nat
  cached : Nat
  written : Nat
  extended : Nat

inductive Term
  | input | cached | written | extended
  | sub (a b : Term)

def terms : List Term :=
  [.sub (.sub .input .cached) .written, .cached, .sub .written .extended, .extended]

def Term.eval (c : Counts) : Term → Option Nat
  | .input => some c.input
  | .cached => some c.cached
  | .written => some c.written
  | .extended => some c.extended
  | .sub a b => do
    let x ← a.eval c
    let y ← b.eval c
    if y ≤ x then some (x - y) else none

def split (c : Counts) := terms.mapM (Term.eval c)

def Valid (c : Counts) : Prop :=
  c.cached + c.written ≤ c.input ∧ c.extended ≤ c.written

theorem partition (c : Counts) :
    split c = if c.cached + c.written ≤ c.input ∧ c.extended ≤ c.written then
        some [c.input - c.cached - c.written, c.cached, c.written - c.extended, c.extended]
      else none := by
  by_cases a : c.cached ≤ c.input <;>
    by_cases b : c.written ≤ c.input - c.cached <;>
    by_cases d : c.extended ≤ c.written <;>
    simp [split, terms, Term.eval, List.mapM_cons, a, b, d] <;> omega

theorem invalid (c : Counts) (bad : ¬ Valid c) : split c = none := by
  unfold Valid at bad
  rw [partition, ite_eq_right bad]

theorem valid_split (c : Counts) (ok : Valid c) :
    split c = some [c.input - c.cached - c.written, c.cached,
      c.written - c.extended, c.extended] := by
  unfold Valid at ok
  rw [partition, ite_eq_left ok]

theorem conserves (c : Counts) (xs : List Nat) (ok : split c = some xs) :
    xs.length = 4 ∧ xs.sum = c.input := by
  by_cases h : Valid c
  · rw [valid_split c h] at ok
    cases ok
    unfold Valid at h
    simp
    omega
  · simp [invalid c h] at ok

def approved (rates : List Int) := rates.all (fun n => decide (0 ≤ n))

def estimate (counts : Option Counts) (output : Nat) (rates : List Int) : Option Nat := do
  let parts ← counts.bind split
  guard (rates.length == 5 && approved rates)
  return ((parts ++ [output]).zipWith (fun n r => n * r.toNat) rates).sum

theorem no_discount (counts : Option Counts) (out : Nat) (rates : List Int)
    (bad : ∃ r ∈ rates, r < 0) : estimate counts out rates = none := by
  obtain ⟨r, mem, h⟩ := bad
  have neg : approved rates = false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    have := (List.all_eq_true.mp ok) r mem
    simp [show ¬ 0 ≤ r by omega] at this
  cases hs : counts.bind split <;> simp [estimate, hs, neg, guard]

theorem bad_counts (c : Counts) (out : Nat) (rates : List Int) (bad : ¬ Valid c) :
    estimate (some c) out rates = none := by
  simp [estimate, invalid c bad]

theorem flat_rate (c : Counts) (out rate : Nat) (ok : Valid c) :
    estimate (some c) out (List.replicate 5 (Int.ofNat rate)) =
      some ((c.input + out) * rate) := by
  have sum := (conserves _ _ (valid_split c ok)).2
  simp at sum
  simp [estimate, valid_split c ok, List.replicate_succ, approved, guard]
  simp only [← Nat.add_mul]
  congr 1
  omega

-- No rate or unusable counts leave the provider quote as the only evidence.
def call (counts : Option Counts) (out : Nat) (rates : List Int) (quote : Option Nat) : Accounting.Call :=
  { counted := (counts.bind split).isSome,
    charge := ((estimate counts out rates).or quote).map (· * 1000),
    quote := quote.getD 0 * 1000 }

theorem quote_survives (counts : Option Counts) (out : Nat) (rates : List Int) (q : Nat)
    (h : estimate counts out rates = none) :
    (call counts out rates (some q)).charge = some (q * 1000) := by
  simp [call, h]

theorem capped_stop (counts : Option Counts) (out : Nat) (rates : List Int)
    (s : Accounting.Ledger) (limit : Nat) (h : estimate counts out rates = none) :
    let after := Accounting.record s (call counts out rates none)
    Spending.policy (some limit) (Accounting.publish after.priced (after.cost + after.extra)) =
      .unknown := by
  simp [Accounting.record, Accounting.publish, call, h, Spending.policy,
    Spending.rules, Spending.Pattern.test]

-- The CLI fixture quotes prices per million tokens or per token. Each
-- modeled rate below is already converted to microdollars per token.
def observed (c : Option Counts) (rates : List Int) (quote : Option Nat := none) : List Nat :=
  let after := Accounting.record {} (call c 1 rates quote)
  let amount := Accounting.publish after.priced (after.cost + after.extra)
  let decision := Spending.policy (some 40000000) amount
  let sent := (decision == .allow).toNat
  [after.complete.toNat, after.priced.toNat, after.cost / 1000, after.extra / 1000,
   (decision == .unknown).toNat, sent, sent, sent]

def Term.rust : Term → String
  | .input => "input"
  | .cached => "cached"
  | .written => "written"
  | .extended => "extended"
  | .sub a b => a.rust ++ ".checked_sub(" ++ b.rust ++ ")?"

def source :=
  "//! Partition input tokens and price each category once.\n\n" ++
  "// Rust guideline compliant 2026-08-12\n\n" ++
  "pub(super) fn split(input: u64, cached: u64, written: u64, extended: u64) -> Option<[u64; 4]> {\n" ++
  "    Some([\n" ++ String.join (terms.map fun t => "        " ++ t.rust ++ ",\n") ++
  "    ])\n}\n\n" ++
  "pub(super) fn charge(parts: [u64; 4], output: u64, rates: [f64; 5]) -> Option<f64> {\n" ++
  "    if !rates.iter().all(|rate| rate.is_finite() && *rate >= 0.0) {\n" ++
  "        return None;\n    }\n" ++
  "    let [plain, cached, short, extended] = parts;\n" ++
  "    let total = [plain, cached, short, extended, output]\n" ++
  "        .into_iter()\n        .zip(rates)\n" ++
  "        .map(|(tokens, rate)| tokens as f64 * rate)\n        .sum::<f64>();\n" ++
  "    total.is_finite().then_some(total)\n}\n"

end Coder.Pricing
