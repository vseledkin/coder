import Coder.System.Levels
import Coder.ProviderCache

/- Optional amounts in one common unit. Absence of a cap and absence
   of a price have different meanings. Rule order is significant. -/
namespace Coder.Spending

@[coder_level 0] inductive Decision | allow | unknown | reached
  deriving DecidableEq, BEq

@[coder_level 0] inductive Pattern | uncapped | unpriced | below | priced

def rules : List (Pattern × Decision) :=
  [(.uncapped, .allow), (.unpriced, .unknown), (.below, .allow), (.priced, .reached)]

def Pattern.test : Pattern → Option Nat → Option Nat → Bool
  | .uncapped, none, _ => true
  | .unpriced, some _, none => true
  | .below, some limit, some total => total < limit
  | .priced, some _, some _ => true
  | _, _, _ => false

def policy (cap spent : Option Nat) : Decision :=
  (rules.find? fun r => r.1.test cap spent).map Prod.snd |>.getD .unknown

@[coder_level 0] def Pattern.rust : Pattern → String
  | .uncapped => "(None, _)"
  | .unpriced => "(Some(_), None)"
  | .below => "(Some(limit), Some(total)) if total < limit"
  | .priced => "(Some(limit), Some(_))"

@[coder_level 0] def Decision.rust : Decision → String
  | .allow => "Allow"
  | .unknown => "Unknown"
  | .reached => "Reached(limit)"

@[coder_level 0] def source : String :=
  "//! Session spending policy checked against Coder.Spending in Lean.\n\n" ++
  "// Rust guideline compliant 2026-08-12\n\n" ++
  "pub(super) enum Decision {\n    Allow,\n    Unknown,\n    Reached(f64),\n}\n\n" ++
  "pub(super) fn decide(cap: Option<f64>, spent: Option<f64>) -> Decision {\n" ++
  "    match (cap, spent) {\n" ++
  String.join (rules.map fun (p, d) => "        " ++ p.rust ++ " => Decision::" ++ d.rust ++ ",\n") ++
  "    }\n}\n"

theorem priced (limit total : Nat) :
    policy (some limit) (some total) = if total < limit then .allow else .reached := by
  by_cases h : total < limit <;> simp [policy, rules, Pattern.test, h]

theorem allowed_iff (cap spent : Option Nat) :
    policy cap spent = .allow ↔
      ∀ limit ∈ cap, ∃ total ∈ spent, total < limit := by
  cases cap <;> cases spent <;> simp [priced, Option.mem_def] <;> simp [policy, rules, Pattern.test]

-- Each successful single-call submission retains its prompt and accounts
-- for its reply. New charges are nonnegative, and a missing price persists.
structure Session where
  spent : Option Nat
  prompts : List Nat

@[coder_level 0] structure Request where
  prompt : Nat
  charge : Option Nat

def submit (cap : Option Nat) (s : Session) (r : Request) : Session :=
  if policy cap s.spent = .allow then
    ⟨s.spent.bind fun n => r.charge.map (n + ·), s.prompts ++ [r.prompt]⟩
  else s

theorem stopped (cap : Option Nat) (s : Session) (rs : List Request)
    (h : policy cap s.spent ≠ .allow) :
    rs.foldl (submit cap) s = s := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [submit, h] at ih ⊢; exact ih

@[coder_level 2] theorem safe_history (limit : Nat) (rs : List Request) (s : Session) :
    (rs.foldl (submit (some limit)) s).prompts ≠ s.prompts →
      ∃ total ∈ s.spent, total < limit := by
  intro changed
  by_cases h : policy (some limit) s.spent = .allow
  · exact (allowed_iff _ _).mp h limit rfl
  · exact False.elim (changed (congrArg Session.prompts (stopped _ _ _ h)))

@[coder_level 2] theorem unpriced_stops (limit : Nat) (s : Session) (id : Nat) (rs : List Request) :
    let next := submit (some limit) s ⟨id, none⟩
    rs.foldl (submit (some limit)) next = next := by
  apply stopped
  unfold submit
  split
  · cases s.spent <;> simp [policy, rules, Pattern.test]
  · assumption

@[coder_level 2] theorem crossing (limit total charge id : Nat) (prior : List Nat) (rs : List Request)
    (below : total < limit) (cross : limit ≤ total + charge) :
    ({ prompt := id, charge := some charge } :: rs).foldl
      (submit (some limit)) ⟨some total, prior⟩ =
      ⟨some (total + charge), prior ++ [id]⟩ := by
  rw [List.foldl_cons]
  have first : submit (some limit) ⟨some total, prior⟩ ⟨id, some charge⟩ =
      ⟨some (total + charge), prior ++ [id]⟩ := by simp [submit, priced, below]
  rw [first]
  apply stopped
  simp [priced, Nat.not_lt_of_ge cross]

end Coder.Spending
