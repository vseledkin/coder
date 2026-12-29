import Coder.System.Levels
import Coder.Accounting
import Coder.Spending
import Coder.ProviderCache

namespace Coder.Pricing

-- No rate or unusable counts leave the provider quote as the only evidence.
@[coder_level 1] def call (counts : Option Counts) (out : Nat) (rates : List Int) (quote : Option Nat) : Accounting.Call :=
  { counted := (counts.bind split).isSome,
    charge := ((estimate counts out rates).or quote).map (· * 1000),
    quote := quote.getD 0 * 1000 }

-- Counts carry a measured (or separately normalized) read count. This
-- equality retains rejection, provider fallback and the units conversion.
@[coder_level 1] theorem measured_call (c : Counts) (out : Nat) (rates : List Int) (q : Option Nat) :
    (call (some c) out rates q).charge =
      ((ProviderCache.charge ⟨c.input,some c.cached,c.written,c.extended,out,rates⟩).or q).map
        (· * 1000) := rfl

@[coder_level 1] theorem quote_survives (counts : Option Counts) (out : Nat) (rates : List Int) (q : Nat)
    (h : estimate counts out rates = none) :
    (call counts out rates (some q)).charge = some (q * 1000) := by
  simp [call, h]

@[coder_level 3] theorem capped_stop (counts : Option Counts) (out : Nat) (rates : List Int)
    (s : Accounting.Ledger) (limit : Nat) (h : estimate counts out rates = none) :
    let after := Accounting.record s (call counts out rates none)
    Spending.policy (some limit) (Accounting.publish after.priced (after.cost + after.extra)) =
      .unknown := by
  simp [Accounting.record, Accounting.publish, call, h, Spending.policy,
    Spending.rules, Spending.Pattern.test]

-- The CLI fixture quotes prices per million tokens or per token. Each
-- modeled rate below is already converted to microdollars per token.
@[coder_level 3] def observed (c : Option Counts) (rates : List Int) (quote : Option Nat := none) : List Nat :=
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
