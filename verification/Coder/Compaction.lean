import Coder.System.Levels
import Coder.Spending

namespace Coder.Compaction

-- A price ceiling is present only for a higher input rate inside the
-- active window, when the user has not opted out of early compaction.
@[coder_level 0] def priceLimit (window reserve : Nat) (green explicitLimit : Option Nat) : Nat :=
  let hard := max 1 (window - reserve)
  match explicitLimit with
  | some n => min hard n
  | none => min hard (max 1 (green.getD window - reserve))

@[coder_level 0] theorem before_surcharge (window reserve green : Nat) (h : reserve < green) :
    priceLimit window reserve (some green) none + reserve ≤ green := by
  simp [priceLimit] <;> omega

@[coder_level 0] theorem explicit_priority (window reserve green n : Nat) :
    priceLimit window reserve (some green) (some n) = min (max 1 (window - reserve)) n := rfl

-- The settings have passed the JSON type checks. An absent threshold
-- enables the model's lower price ceiling, unless the user opted out.
@[coder_level 0] structure Budget where
  limit : Nat
  reserve : Nat
  keep : Nat

@[coder_level 1] def resolve (window green : Nat) (threshold reserve keep : Option Nat) : Option Budget :=
  let ceiling := if threshold.isSome then window else min window green
  let headroom := reserve.getD (min 16384 (ceiling / 4))
  let limit := min (ceiling - headroom) (threshold.getD ceiling)
  let recent := keep.getD (min 20000 (limit / 2))
  if 0 < window ∧ window < 2^53 ∧ threshold.getD ceiling ≤ window ∧ recent < limit then
    some ⟨limit, headroom, recent⟩
  else none

@[coder_level 1] theorem feasible_budget (window green : Nat) (t r k : Option Nat) (b : Budget)
    (h : resolve window green t r k = some b) :
    b.keep < b.limit ∧ b.limit + b.reserve ≤ window ∧
    (t = none → b.limit + b.reserve ≤ green) := by
  cases t <;> simp [resolve] at h <;> rw [← h.2] <;> simp <;> omega

@[coder_level 1] theorem default_fits (window green : Nat) (hw : 0 < window) (hs : window < 2^53)
    (hg : 0 < green) : (resolve window green none none none).isSome := by
  simp [resolve, hw, hs] <;> omega

-- Overrides cannot replace the chosen conversation or grant a tool.
@[coder_level 0] def reserved := ["model", "messages", "tools", "tool_choice", "functions", "function_call"]
@[coder_level 0] def summaryOnly := ["parallel_tool_calls", "input", "system", "instructions", "max_tokens",
  "max_completion_tokens", "max_output_tokens", "response_format", "text"]

@[coder_level 1] def allowed (key : String) (summary : Bool) : Bool :=
  !reserved.contains key && (!summary || !summaryOnly.contains key)

@[coder_level 1] theorem protected_fields (key : String) (summary : Bool) (h : key ∈ reserved) :
    allowed key summary = false := by simp [allowed, h]

@[coder_level 1] theorem tools_fixed (summary : Bool) :
    allowed "tools" summary = false ∧ allowed "tool_choice" summary = false ∧
    allowed "functions" summary = false ∧ allowed "function_call" summary = false := by
  cases summary <;> decide

@[coder_level 1] theorem summary_fields (key : String) :
    allowed key true = true ↔ key ∉ reserved ∧ key ∉ summaryOnly := by simp [allowed]

@[coder_level 0] def rustList (name : String) (keys : List String) :=
  "const " ++ name ++ ": &[&str] = &[\n" ++
  String.join (keys.map fun k => "    \"" ++ k ++ "\",\n") ++ "];\n"

@[coder_level 0] def source :=
  "//! Chat request overrides checked against Coder.Compaction in Lean.\n\n" ++
  "// Rust guideline compliant 2026-08-12\n\n" ++
  rustList "RESERVED" reserved ++ rustList "SUMMARY" summaryOnly ++
  "\npub(super) fn allowed(key: &str, summary: bool) -> bool {\n" ++
  "    !RESERVED.contains(&key) && (!summary || !SUMMARY.contains(&key))\n}\n"

-- Amounts use a common unit. The subtotal survives a missing quote.
@[coder_level 1] structure Meter where
  calls : Nat
  turns : Nat
  context : Option Nat
  subtotal : Nat := 0
  known : Bool := true

@[coder_level 0] def Meter.spent (m : Meter) : Option Nat := if m.known then some m.subtotal else none

-- A main call advances the turn even if its input measurement is unavailable.
@[coder_level 0] inductive Purpose
  | summary
  | main (input : Option Nat)

@[coder_level 1] def account (m : Meter) (cost : Option Nat) (purpose : Purpose) : Meter :=
  let billed := { m with
    calls := m.calls + 1
    subtotal := m.subtotal + cost.getD 0
    known := m.known && cost.isSome }
  match purpose with
  | .summary => billed
  | .main input => {billed with turns := m.turns + 1, context := input}

@[coder_level 1] theorem main_turn (m : Meter) (cost input : Option Nat) :
    let next := account m cost (.main input)
    next.calls = m.calls + 1 ∧ next.turns = m.turns + 1 ∧ next.context = input := by
  simp [account]

@[coder_level 1] theorem accumulation (m : Meter) (cost : Option Nat) (ctx : Purpose) :
    (account m cost ctx).spent = (m.spent.bind fun n => cost.map (n + ·)) := by
  cases ctx <;> cases h : m.known <;> cases cost <;> simp [account, Meter.spent, h]

@[coder_level 1] structure Batch where
  meter : Meter
  attempts : Nat := 0
  usable : Bool := true

-- A rejected submission carries no charge. After admission, losing the
-- response leaves an unknown charge and must block another capped call.
@[coder_level 1] inductive Part
  | failed
  | interrupted
  | reply (cost : Option Nat) (usable : Bool) (retries : Nat := 0)

def step (cap : Option Nat) (b : Batch) (p : Part) : Batch :=
  if b.usable = false ∨ Spending.policy cap b.meter.spent ≠ .allow then
    { b with usable := false }
  else match p with
    | .failed => {b with attempts := b.attempts + 1, usable := false}
    | .interrupted => ⟨account b.meter none .summary, b.attempts + 1, false⟩
    | .reply cost ok retries => ⟨account b.meter cost .summary, b.attempts + retries + 1, ok⟩

theorem interrupted_blocks (b : Batch) (cap : Nat) (ready : b.usable = true)
    (ok : Spending.policy (some cap) b.meter.spent = .allow) :
    Spending.policy (some cap) (step (some cap) b .interrupted).meter.spent = .unknown := by
  simp [step, ready, ok]
  simp [account, Meter.spent]
  rfl

@[coder_level 1] theorem counts (cap : Option Nat) (b : Batch) (p : Part) :
    let next := step cap b p
    next.meter.turns = b.meter.turns ∧ next.meter.context = b.meter.context ∧
    next.meter.calls + b.attempts ≤ b.meter.calls + next.attempts := by
  cases p <;> simp [step] <;> split <;> simp [account] <;> omega

theorem batch_counts (cap : Option Nat) (b : Batch) (ps : List Part) :
    let last := ps.foldl (step cap) b
    last.meter.turns = b.meter.turns ∧ last.meter.context = b.meter.context ∧
    last.meter.calls + b.attempts ≤ b.meter.calls + last.attempts := by
  induction ps generalizing b with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons]
    have ⟨ht, hc, ha⟩ := counts cap b p
    have ⟨ht', hc', ha'⟩ := ih (step cap b p)
    exact ⟨ht'.trans ht, hc'.trans hc, by omega⟩

@[coder_level 1] theorem failed_stable (cap : Option Nat) (b : Batch) (ps : List Part) (h : b.usable = false) :
    ps.foldl (step cap) b = b := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have same : step cap b p = b := by cases b <;> simp_all [step]
    rw [List.foldl_cons, same, ih]

theorem blocked_tail (cap : Option Nat) (b : Batch) (p : Part) (ps : List Part)
    (h : Spending.policy cap b.meter.spent ≠ .allow) :
    (p :: ps).foldl (step cap) b = {b with usable := false} := by
  rw [List.foldl_cons]
  have stop : step cap b p = {b with usable := false} := by simp [step, h]
  rw [stop, failed_stable _ _ _ rfl]

@[coder_level 1] def replace (b : Batch) (unchanged smaller : Bool) (old new : List Nat) : List Nat :=
  if b.usable && unchanged && smaller then new else old

@[coder_level 1] theorem preserve (b : Batch) (unchanged smaller : Bool) (old new : List Nat)
    (h : b.usable = false ∨ unchanged = false ∨ smaller = false) :
    replace b unchanged smaller old new = old := by
  rcases h with h | h | h <;> simp [replace, h]

theorem rejected_charge (cap : Option Nat) (b : Batch) (cost : Option Nat)
    (retries : Nat) (ps : List Part) (ready : b.usable = true)
    (ok : Spending.policy cap b.meter.spent = .allow) :
    (Part.reply cost false retries :: ps).foldl (step cap) b =
      ⟨account b.meter cost .summary, b.attempts + retries + 1, false⟩ := by
  have first : step cap b (.reply cost false retries) =
      ⟨account b.meter cost .summary, b.attempts + retries + 1, false⟩ := by simp [step, ready, ok]
  rw [List.foldl_cons, first, failed_stable _ _ _ rfl]

-- A priced last part can finish a summary, but crossing the limit
-- before another part leaves the whole batch uncommitted.
theorem split_crossing (b : Batch) (limit prior cost retries : Nat) (p : Part) (ps : List Part)
    (ready : b.usable = true) (known : b.meter.spent = some prior)
    (below : prior < limit) (cross : limit ≤ prior + cost) :
    let last := (Part.reply (some cost) true retries :: p :: ps).foldl (step (some limit)) b
    last.meter = account b.meter (some cost) .summary ∧ last.usable = false := by
  let next : Batch := ⟨account b.meter (some cost) .summary, b.attempts + retries + 1, true⟩
  have first : step (some limit) b (.reply (some cost) true retries) = next := by
    simp [step, ready, known, Spending.priced, below, next]
  have stop : Spending.policy (some limit) next.meter.spent ≠ .allow := by
    simp [next, accumulation, known, Spending.priced, Nat.not_lt_of_ge cross]
  dsimp only
  rw [List.foldl_cons, first, blocked_tail _ _ _ _ stop]
  exact ⟨rfl, rfl⟩

end Coder.Compaction
