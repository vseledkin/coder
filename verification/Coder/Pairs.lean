import Coder.System.Levels
import Coder.Journal

namespace Coder.Pairs
open Journal (Slot)

-- Project the transcript onto one call identifier. Other identifiers can
-- interleave arbitrarily. The right fold sees each later result first.
@[coder_level 0] inductive Event | prompt | call | result
  deriving DecidableEq

structure Scan where
  available : Nat := 0
  slots : List Slot := []
  discarded : Nat := 0

def resume (saved : Bool) : Slot :=
  (Journal.step {slot := if saved then .saved else .launched, permission := false}
    (.resume false)).slot

def step (e : Event) (s : Scan) : Scan :=
  match e with
  | .prompt => {s with available := 0, discarded := s.discarded + s.available}
  | .result => {s with available := s.available + 1}
  | .call => {s with available := s.available - 1, slots := resume (s.available > 0) :: s.slots}

def scan (xs : List Event) : Scan := xs.foldr step {}

theorem slot_count (xs : List Event) : (scan xs).slots.length = xs.count .call := by
  induction xs with
  | nil => rfl
  | cons e xs ih => cases e <;> simp [scan, step] at ih ⊢ <;> exact ih

-- A result is matched once, still available, or discarded at a prompt.
@[coder_level 2] theorem conservation (xs : List Event) :
    (scan xs).slots.count .saved + (scan xs).available + (scan xs).discarded =
      xs.count .result := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    change (step e (scan xs)).slots.count .saved + (step e (scan xs)).available +
      (step e (scan xs)).discarded = _
    cases e <;> cases h : (scan xs).available <;>
      simp [step, h, resume, Journal.step] <;> omega

theorem separated (xs : List Event) :
    (scan (.call :: .prompt :: xs)).slots = .interrupted :: (scan xs).slots := by rfl

theorem matched (xs : List Event) :
    (scan (.call :: .result :: xs)).slots = .saved :: (scan xs).slots := by
  simp [scan, step, resume, Journal.step]

@[coder_level 0] def exchange (saved : Bool) : List Event :=
  [.prompt, .call] ++ if saved then [.result] else []

@[coder_level 2] theorem repeated (flags : List Bool) :
    let s := scan (flags.flatMap exchange)
    s.available = 0 ∧ s.slots = flags.map resume := by
  induction flags with
  | nil => exact ⟨rfl, rfl⟩
  | cons saved flags ih =>
    have ⟨zero, slots⟩ := ih
    cases saved <;> simp [scan, exchange, step] at zero slots ⊢ <;> simp [zero, slots]

def reopen (slot : Slot) : Slot :=
  (Journal.step {slot, permission := false} (.resume true)).slot

@[coder_level 3] theorem idempotent (xs : List Event) :
    (scan xs).slots.map reopen = (scan xs).slots := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    cases e <;> simp [scan, step] at ih ⊢
    all_goals try exact ih
    rw [ih]
    cases decide ((xs.foldr step {}).available > 0) <;> exact ⟨rfl, rfl⟩

@[coder_level 2] theorem no_launch (flag grant : Bool) (n : Nat) (events : List Journal.Event) :
    let s : Journal.State := {slot := resume flag, permission := grant, executions := n}
    (events.foldl Journal.step s).executions = n := by
  induction events generalizing grant with
  | nil => rfl
  | cons e events ih =>
    cases flag <;> cases e <;> exact ih _

-- An ambiguous live reply is rejected as a batch before dispatch.
def dispatch (seen calls : List Nat) : List Nat :=
  if (seen ++ calls).Nodup then calls else []

theorem reject_duplicate (seen calls : List Nat) (id : Nat) (h : id ∈ seen) :
    dispatch seen (id :: calls) = [] := by
  simp [dispatch, List.nodup_append]
  exact fun _ _ _ => ⟨id, h, fun ne => False.elim (ne rfl)⟩

-- Candidate boundaries within the token budget, in chronological order.
@[coder_level 0] inductive Field | pending | result | user | assistant | continuation
@[coder_level 0] def fields : List Field := [.pending, .result, .user, .assistant, .continuation]
@[coder_level 0] def Field.name : Field → String
  | .pending => "pending"
  | .result => "result"
  | .user => "user"
  | .assistant => "assistant"
  | .continuation => "continuation"

@[coder_level 0] inductive Expr
  | pos (field : Field)
  | neg (field : Field)
  | both (a b : Expr)
  | either (a b : Expr)

@[coder_level 0] abbrev Boundary := Field → Bool

@[coder_level 0] def Expr.eval (env : Boundary) : Expr → Bool
  | .pos f => env f
  | .neg f => !env f
  | .both a b => a.eval env && b.eval env
  | .either a b => a.eval env || b.eval env

-- Disjunction is parenthesized because Rust gives && higher precedence.
@[coder_level 0] def Expr.rust : Expr → String
  | .pos f => f.name
  | .neg f => "!" ++ f.name
  | .both a b => a.rust ++ " && " ++ b.rust
  | .either a b => "(" ++ a.rust ++ " || " ++ b.rust ++ ")"

def rule : Expr :=
  .both (.both (.neg .pending) (.neg .result))
    (.either (.pos .user) (.both (.pos .assistant) (.neg .continuation)))

@[coder_level 0] def source : String :=
  "//! Native transcript cut policy checked against Coder.Pairs in Lean.\n\n" ++
  "// Rust guideline compliant 2026-08-12\n\npub(super) fn eligible(\n" ++
  String.join (fields.map fun f => "    " ++ f.name ++ ": bool,\n") ++
  ") -> bool {\n    " ++ rule.rust ++ "\n}\n"

def eligible (b : Boundary) := rule.eval b

theorem eligible_iff (b : Boundary) :
    eligible b = true ↔ b .pending = false ∧ b .result = false ∧
      (b .user = true ∨ b .assistant = true ∧ b .continuation = false) := by
  simp [eligible, rule, Expr.eval, and_assoc]

def choose (xs : List Boundary) :=
  xs.foldl (fun last b => if eligible b then some b else last) none

theorem latest (xs ys : List Boundary) (b : Boundary) (ok : eligible b = true)
    (h : ∀ c ∈ ys, eligible c = false) : choose (xs ++ b :: ys) = some b := by
  simp only [choose, List.foldl_append, List.foldl_cons, ok, ↓reduceIte]
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.foldl_cons, ite_eq_right (by simp [h y (by simp)])]
    exact ih (fun z hz => h z (by simp [hz]))

theorem closed (xs : List Boundary) (b : Boundary) (h : choose xs = some b) :
    b .pending = false ∧ b .result = false := by
  suffices eligible b = true from
    ⟨((eligible_iff b).mp this).1, ((eligible_iff b).mp this).2.1⟩
  unfold choose at h
  generalize prior : (none : Option Boundary) = last at h
  have valid : last = some b → eligible b = true := by simp [← prior]
  clear prior
  induction xs generalizing last with
  | nil => exact valid h
  | cons x xs ih =>
    rw [List.foldl_cons] at h
    apply ih _ h
    split
    · intro eq; cases eq; assumption
    · exact valid

end Coder.Pairs
