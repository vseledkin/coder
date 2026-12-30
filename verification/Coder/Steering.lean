import Coder.System.Levels
/- A send gets its wire position as an identity. Equal strings need not have
   the same fate. Responses acknowledge sends in FIFO order. Accepted sends
   remain recoverable until a continuation starts and the exchange succeeds. -/
namespace Coder.Steering

structure Chain where
  sent : Nat := 0
  acknowledged : Nat := 0
  accepted : List Nat := []
  prior : List (List Nat) := []

@[coder_level 0] inductive Event | send | ack (ok : Bool) | next

def step (s : Chain) : Event → Chain
  | .send => {s with sent := s.sent + 1}
  | .ack ok =>
    if s.acknowledged < s.sent then
      {s with
        acknowledged := s.acknowledged + 1
        accepted := if ok then s.accepted ++ [s.acknowledged] else s.accepted}
    else s
  | .next =>
    if s.accepted.isEmpty then s
    else {s with prior := s.prior ++ [s.accepted], accepted := []}

@[coder_invariant, coder_level 1] def valid (s : Chain) : Prop :=
  s.acknowledged ≤ s.sent ∧
  (s.prior.flatten ++ s.accepted).Pairwise (· < ·) ∧
  ∀ i ∈ s.prior.flatten ++ s.accepted, i < s.acknowledged

theorem preserves (s : Chain) (e : Event) (h : valid s) : valid (step s e) := by
  obtain ⟨bound, ordered, earlier⟩ := h
  cases e with
  | send => exact ⟨by simp [step]; omega, ordered, earlier⟩
  | next =>
    simp only [step]
    split
    · exact ⟨bound, ordered, earlier⟩
    · simpa [valid, List.flatten_append] using (show valid s from ⟨bound, ordered, earlier⟩)
  | ack ok =>
    simp only [step]
    split
    · refine ⟨by simp; omega, ?_, ?_⟩
      · cases ok
        · exact ordered
        · simp only [ite_true, ← List.append_assoc]
          rw [List.pairwise_append]
          simp only [List.pairwise_singleton, List.mem_singleton]
          exact ⟨ordered, trivial, fun i hi j hj => hj ▸ earlier i hi⟩
      · intro i hi
        cases ok
        · exact Nat.lt_succ_of_lt (earlier i hi)
        · simp only [ite_true, ← List.append_assoc, List.mem_append, List.mem_singleton] at hi
          exact Nat.lt_succ_of_le (by
            rcases hi with (h | h) | h
            · exact Nat.le_of_lt (earlier i (List.mem_append_left _ h))
            · exact Nat.le_of_lt (earlier i (List.mem_append_right _ h))
            · exact Nat.le_of_eq h)
    · exact ⟨bound, ordered, earlier⟩

def run (events : List Event) := events.foldl step ({} : Chain)

theorem history_valid (events : List Event) : valid (run events) := by
  suffices ∀ s, valid s → valid (events.foldl step s) from this {} (by simp [valid])
  induction events with
  | nil => exact fun _ h => h
  | cons e es ih => exact fun s h => ih (step s e) (preserves s e h)

def consumed (s : Chain) (success : Bool) := if success then s.prior.flatten else []

def returned (s : Chain) (success : Bool) :=
  (List.range s.sent).filter fun i => !(consumed s success).contains i

@[coder_level 2] theorem once (events : List Event) (success : Bool) :
    (consumed (run events) success).Nodup := by
  have ordered := (List.pairwise_append.mp (history_valid events).2.1).1
  cases success
  · simp [consumed]
  · exact ordered.imp (fun h => Nat.ne_of_lt h)

@[coder_level 0] theorem partition (events : List Event) (success : Bool) (i : Nat) :
    i ∈ returned (run events) success ↔
    i < (run events).sent ∧ i ∉ consumed (run events) success := by
  simp [returned]

@[coder_level 2] theorem no_loss (events : List Event) (success : Bool) (i : Nat) :
    i ∈ consumed (run events) success ∨ i ∈ returned (run events) success ↔
    i < (run events).sent := by
  rw [partition]
  have h := history_valid events
  constructor
  · rintro (hi | ⟨hi, _⟩)
    · cases success
      · simp [consumed] at hi
      · exact Nat.lt_of_lt_of_le (h.2.2 i (List.mem_append_left _ hi)) h.1
    · exact hi
  · intro hi
    by_cases mem : i ∈ consumed (run events) success
    · exact .inl mem
    · exact .inr ⟨hi, mem⟩

theorem rollback (s : Chain) : returned s false = List.range s.sent := by
  simp [returned, consumed]

end Coder.Steering

namespace Coder.Steering

@[coder_level 0] theorem returned_in_order (s : Chain) (success : Bool) :
    (returned s success).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

-- The editor scans newest first. Only a user message can leave the queue
-- through Up. Shell results keep their relative positions, even with the
-- same visible text as a user message.
@[coder_level 0] abbrev Row := Nat × Bool

def pop : List Row → Option Row × List Row
  | [] => (none, [])
  | (id, true) :: xs => (some (id, true), xs)
  | (id, false) :: xs =>
    let (out, rest) := pop xs
    (out, (id, false) :: rest)

theorem latest (xs : List Row) : (pop xs).1 = (xs.filter Prod.snd).head? := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨id, b⟩ := x
    cases b <;> simp [pop, ih]

theorem shell_preserved (xs : List Row) :
    (pop xs).2.filter (fun x => !x.2) = xs.filter (fun x => !x.2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨id, b⟩ := x
    cases b <;> simp [pop, ih]

theorem other_drafts_preserved (xs : List Row) :
    (pop xs).2.filter Prod.snd = (xs.filter Prod.snd).drop 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨id, b⟩ := x
    cases b <;> simp [pop, ih]

end Coder.Steering

namespace Coder.Steering

-- Classify inputs once. No phase of live or deferred delivery may select
-- files after a follow-up has entered the text-only queue.
@[coder_level 0] inductive Origin | draft | queued | shell | context | followup
  deriving DecidableEq

def queueable (o : Origin) := o == .queued || o == .shell
def withdrawable (o : Origin) := o == .queued
def shellOutput (o : Origin) := o == .shell
def files (o : Origin) := o == .draft

theorem frozen (o : Origin) (h : queueable o = true) : files o = false := by
  cases o <;> simp_all [files, queueable]

theorem can_withdraw (o : Origin) : withdrawable o = true ↔ queueable o = true ∧ o ≠ .shell := by
  cases o <;> simp [withdrawable, queueable]

theorem protected_output (o : Origin) :
    shellOutput o = true ↔ queueable o = true ∧ withdrawable o = false ∧ files o = false := by
  cases o <;> decide

@[coder_level 0] def pattern : Origin → String
  | .draft => "Origin::Draft"
  | .queued => "Origin::Queued"
  | .shell => "Origin::Shell"
  | .context => "Origin::Context(_)"
  | .followup => "Origin::Followup(_)"

@[coder_level 0] def predicate (allowed : Origin → Bool) : String :=
  let origins : List Origin := [.draft, .queued, .shell, .context, .followup]
  "matches!(self.origin, " ++ String.intercalate " | " ((origins.filter allowed).map pattern) ++ ")"

-- Keep original command spellings distinct from prompts expanded at Enter.
@[coder_level 0] structure Line where
  text : String
  expanded : Option String

@[coder_level 0] inductive Projection | display | wire

def select : Projection → Line → String
  | .display, line => line.text
  | .wire, line => line.expanded.getD line.text

def join (field : Projection) (xs : List Line) := String.intercalate "\n\n" (xs.map (select field))

@[coder_level 0] structure Batch where
  text : String
  prompt : String
  originals : List Line
  origin : Origin

def batch (xs : List Line) : Option Batch :=
  if xs.isEmpty then none else some ⟨join .display xs, join .wire xs, xs, .followup⟩

theorem batch_intact (xs : List Line) (b : Batch) (h : batch xs = some b) :
    xs ≠ [] ∧ b.originals = xs ∧ files b.origin = false ∧
    b.text = String.intercalate "\n\n" (xs.map Line.text) ∧
    b.prompt = String.intercalate "\n\n" (xs.map fun x => x.expanded.getD x.text) := by
  cases xs with
  | nil => simp [batch] at h
  | cons x xs =>
    simp [batch] at h
    subst b
    exact ⟨List.cons_ne_nil _ _, rfl, rfl, rfl, rfl⟩

@[coder_level 0] def renderJoin (name : String) (field : Projection) : String :=
  let selector := match field with
    | .display => "|i| i.text.as_str()"
    | .wire => "Input::prompt"
  "        let " ++ name ++ " = lines\n            .iter()\n            .map(" ++ selector ++
  ")\n            .collect::<Vec<_>>()\n            .join(\"\\n\\n\");\n"

@[coder_level 0] def renderBatch : String :=
  "    pub(super) fn followup(lines: Vec<Input>) -> Option<Self> {\n" ++
  "        if lines.is_empty() {\n            return None;\n        }\n" ++
  renderJoin "text" .display ++ renderJoin "prompt" .wire ++
  "        Some(Input {\n            text,\n            origin: Origin::Followup(lines),\n" ++
  "            expanded: Some(prompt),\n            ..Default::default()\n        })\n    }\n"

@[coder_level 0] def source : String :=
  "//! Input permissions checked against Coder.Steering in Lean.\n\n" ++
  "// Rust guideline compliant 2026-08-12\n\nuse super::{Input, Origin};\n\nimpl Input {\n" ++
  "    pub(crate) fn queued_text(&self) -> bool {\n        " ++ predicate queueable ++ "\n    }\n\n" ++
  "    pub(super) fn withdrawable(&self) -> bool {\n        " ++ predicate withdrawable ++ "\n    }\n\n" ++
  "    pub(crate) fn shell_output(&self) -> bool {\n        " ++ predicate shellOutput ++ "\n    }\n\n" ++
  "    pub(crate) fn attachments(&self) -> Option<&crate::images::Drops> {\n        " ++
  predicate files ++ ".then_some(&self.drops)\n    }\n\n" ++ renderBatch ++ "}\n"

end Coder.Steering
