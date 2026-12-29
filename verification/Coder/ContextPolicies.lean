import Coder.System.Levels
/-! Project accepted, closed exchanges only. Sizes exclude pinned user input and
    the generated marker field. Full raw history remains available separately. -/
namespace Coder.ContextPolicies

@[coder_level 0] inductive Policy | full | marked | rolling | hybrid | selective | core
  deriving DecidableEq
open Policy

@[coder_level 1] structure Exchange where
  prompt : Nat
  removable : Nat
  note : Option Nat
  closed : Bool := true

@[coder_level 1] def ask (p : Policy) (e : Exchange) : Bool :=
  e.closed && p != full && p != core && (p != selective || e.prompt >= 256)

@[coder_level 1] def accept (p : Policy) (e : Exchange) : Bool :=
  match e.note with
  | none => false
  | some size => ask p e && size < e.removable && (p != selective || 2 * size < e.removable)

@[coder_level 0] structure Entry where
  user : Bool
  memory : Bool
  deriving DecidableEq

@[coder_level 1] def step (p : Policy) (xs : List Entry) (e : Exchange) :=
  if accept p e then
    let old := if p == rolling || p == hybrid then xs.map fun x => {x with memory := false} else xs
    old ++ [⟨p == hybrid, true⟩]
  else xs ++ [⟨true, false⟩]

@[coder_level 1] theorem fallback (p : Policy) (xs : List Entry) (e : Exchange)
    (h : e.closed = false ∨ e.note = none ∨ p = full ∨ p = core) :
    step p xs e = xs ++ [⟨true, false⟩] := by
  rcases h with h | h | h | h <;> cases n : e.note <;> simp_all [step, accept, ask]

@[coder_level 1] theorem selective_budget (e : Exchange) (h : accept selective e = true) :
    256 ≤ e.prompt ∧ ∃ n, e.note = some n ∧ 2 * n < e.removable := by
  cases n : e.note <;> simp [accept, ask, n] at h ⊢ <;> grind

theorem hybrid_pins (es : List Exchange) (xs : List Entry) :
    (es.foldl (step hybrid) xs).map Entry.user = xs.map Entry.user ++ List.replicate es.length true := by
  induction es generalizing xs with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons, ih, step]
    split <;> simp [List.map_map, Function.comp_def, List.replicate_succ]

@[coder_level 1] theorem replace_once (p : Policy) (xs : List Entry) (e : Exchange)
    (h : p = rolling ∨ p = hybrid) (a : accept p e = true) :
    (step p xs e).filter Entry.memory = [⟨p == hybrid, true⟩] := by
  rcases h with rfl | rfl <;> simp [step, a, List.filter_map, Function.comp_def]

-- The CLI sends a large prompt then a small prompt, each followed by a
-- well-formed short note. Read four presence bits from the third wire request.
def replay := [full, marked, rolling, hybrid, selective].map fun p =>
  let es : List Exchange := [⟨300, 12, some 5, true⟩, ⟨25, 12, some 5, true⟩]
  (es.foldl (step p) []).flatMap fun x => [x.user.toNat, x.memory.toNat]

end Coder.ContextPolicies

def Coder.policyReplay := Coder.ContextPolicies.replay
