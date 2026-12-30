import Coder.System.Levels
import Coder.Sigil.Activation
import Coder.Sigil.Guards
import Coder.SigilCoder

/-! Project the empty-reply branch through BeginTurn onto the next Ask.
The signal is not a model call: the interpreter must still claim a fresh
visit, resolve the new context and obtain the host's permission. -/
namespace Coder.SigilCoder
open Sigil Agent

-- Normalize the graph's < guard to [0, threshold). The coverage test is
-- finite; equivalence to the existing routing model is for every count.
@[coder_level 0] def retryArms : List (Arm Target) := [⟨0, some threshold, .turn⟩]

@[coder_level 1] theorem normalized_retry (n : Nat) :
    route (table retryArms (some .failEmpty)) n = route emptyEdges n := by
  simp [route, Edges.enabled, table, retryArms, Arm.test, emptyEdges, List.filterMap_cons]

@[coder_level 1] theorem coverage_examples :
    covered retryArms (some .failEmpty) = true ∧
    covered ([⟨0, some 3, true⟩, ⟨2, none, false⟩] : List (Arm Bool)) none = false ∧
    covered ([⟨0, some 2, true⟩, ⟨3, none, false⟩] : List (Arm Bool)) none = false := by decide

@[coder_level 1] def retrySignal (limit : Nat) (t : Turn) (visit : Visit) : List Visit :=
  match route emptyEdges (t.blanks + 1) with
  | some .turn => if t.calls + 1 < limit then [visit] else []
  | _ => []

theorem retry_signal_iff (limit : Nat) (allow : Bool) (t : Turn) (v : Visit)
    (active : t.status = .running) (room : t.calls < limit) :
    v ∈ retrySignal limit t v ↔ (Agent.step limit allow t .empty).status = .running := by
  simp [retrySignal, empty_route, Agent.step, active, Nat.not_le_of_lt room, nextStatus]
  grind

theorem retry_claim_iff (limit : Nat) (allow : Bool) (t : Turn) (l next : Ledger)
    (a : Activation) (data : Store) (active : t.status = .running) (room : t.calls < limit) :
    claim l ⟨retrySignal limit t a.visit, data⟩ a = some next ↔
      (Agent.step limit allow t .empty).status = .running ∧
      (∀ b ∈ a.inputs, data b.port = some b.schema) ∧
      a.visit ∉ l.used ∧ next.left + 1 = l.left ∧ next.used = a.visit :: l.used := by
  simp only [claim_iff, Ready, retry_signal_iff limit allow t a.visit active room, and_assoc]

-- An arbitrary suffix, including a later answer, cannot undo the third blank.
@[coder_level 2] theorem third_empty_stops (limit : Nat) (allow : Bool) (rest : List Reply)
    (room : 3 ≤ limit) :
    (Reply.empty :: .empty :: .empty :: rest).foldl (advance limit allow) {} =
      ⟨.error, 3, 0, 0, 3⟩ := by
  rw [history_agrees, Agent.run]
  have h : Agent.step limit allow (Agent.step limit allow (Agent.step limit allow {} .empty)
      .empty) .empty = ⟨.error, 3, 0, 0, 3⟩ := by
    have h0 : ¬ limit ≤ 0 := by omega
    have h1 : ¬ limit ≤ 1 := by omega
    have h2 : ¬ limit ≤ 2 := by omega
    simp [Agent.step, nextStatus, h0, h1, h2]
  simp only [List.foldl_cons, h]
  exact Agent.terminal_stable _ _ _ (by decide) _

-- Non-vacuous witnesses: the second retry can run, or be blocked by stale data.
@[coder_level 0] private def exampleAsk : Activation :=
  ⟨⟨0, 0, 2, 3⟩, [⟨⟨⟨0, 0, 1, 3⟩, 0⟩, 5⟩]⟩

@[coder_level 2] private def attempt (serial : Nat) : Option Ledger :=
  let data : Store := fun port => if port.producer.serial = serial then some 5 else none
  claim ⟨1, []⟩ ⟨retrySignal 3 {calls := 1, blanks := 1} exampleAsk.visit, data⟩ exampleAsk

@[coder_level 2] theorem fresh_context : (attempt 3).isSome = true ∧ (attempt 2).isSome = false := by decide

end Coder.SigilCoder
