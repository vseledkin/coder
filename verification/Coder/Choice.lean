import Coder.System.Levels
/- A Chat Completions packet may contain several alternatives, a single
   implicit choice, or only usage. An invalid packet cannot release tools. -/
namespace Coder.Choice

inductive Index | numbered (id : Nat) | missing | invalid
  deriving DecidableEq

def primary := 0
def implicitWidth := 1

@[coder_level 1] def resolve (width : Nat) : Index → Option Nat
  | .numbered n => some n
  | .missing => if width = implicitWidth then some primary else none
  | .invalid => none

/-- The outer option rejects malformed or ambiguous input. The inner option
    can be empty when there is no choice zero in this packet. -/
@[coder_level 1] def scan (seen : Option Nat) : List (Nat × Nat) → Option (Option Nat)
  | [] => some seen
  | (slot, id) :: xs =>
    if id = primary then
      if seen.isNone then scan (some slot) xs else none
    else scan seen xs

def positions : List (Nat × Nat) → List Nat
  | [] => []
  | (slot, id) :: xs =>
    if id = primary then slot :: positions xs else positions xs

@[coder_level 1] theorem after_one (i : Nat) (xs : List (Nat × Nat)) :
    scan (some i) xs = if positions xs = [] then some (some i) else none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨slot, id⟩ := x
    by_cases h : id = primary <;> simp [scan, h, ih, positions]

@[coder_level 1] theorem unique (i : Nat) (xs : List (Nat × Nat)) :
    scan none xs = some (some i) ↔ positions xs = [i] := by
  induction xs with
  | nil => simp [scan, positions]
  | cons x xs ih =>
    obtain ⟨slot, id⟩ := x
    by_cases h : id = primary
    · by_cases he : positions xs = [] <;> simp [scan, h, after_one, positions, he]
    · simp [scan, h, ih, positions]

@[coder_level 1] theorem no_alternative (xs : List (Nat × Nat)) :
    scan none xs = some none ↔ positions xs = [] := by
  induction xs with
  | nil => simp [scan, positions]
  | cons x xs ih =>
    obtain ⟨slot, id⟩ := x
    by_cases h : id = primary
    · by_cases he : positions xs = [] <;> simp [scan, h, after_one, positions, he]
    · simp [scan, h, ih, positions]

@[coder_level 1] def choose (packet : List Index) : Option (Option Nat) := do
  let ids ← packet.mapM (resolve packet.length)
  scan none (ids.zipIdx.map Prod.swap)

@[coder_level 1] theorem implicit_singleton : choose [.missing] = some (some 0) := by decide

@[coder_level 1] theorem missing_among_others (a b : List Index) (h : a.length + b.length > 0) :
    choose (a ++ .missing :: b) = none := by
  have ne : (a ++ Index.missing :: b).length ≠ implicitWidth := by
    simp [implicitWidth]
    omega
  simp only [List.length_append, List.length_cons] at ne
  simp [choose, List.mapM_append, resolve, ne]

def tag (code : Nat) : Index :=
  match code with
  | 0 => .numbered 0
  | 1 => .numbered 7
  | 2 => .missing
  | _ => .invalid

def encode : Option (Option Nat) → Nat
  | none => 0
  | some none => 1
  | some (some n) => n + 2

@[coder_level 1] def packets : List (List Nat) :=
  (List.range 4).map fun len => (List.range (4^len)).map fun packet =>
    encode (choose ((List.range len).map fun i => tag ((packet / 4^i) % 4)))

@[coder_level 1] def deliver (packet : List (Index × String)) : String :=
  match choose (packet.map Prod.fst) with
  | some (some n) => (packet[n]?.map Prod.snd).getD ""
  | _ => ""

@[coder_level 2] def runs : List (List Nat) :=
  let selected := deliver [(.numbered 1, "alternate"), (.numbered 0, "primary")]
  let json := deliver [(.numbered 1, "alternate"), (.numbered 0, "only")]
  let stream := deliver [(.numbered 1, "alternate")] ++
    deliver [(.numbered 0, "on"), (.numbered 1, "other")] ++
    deliver [(.numbered 1, "ignore"), (.numbered 0, "ly")]
  [json, stream].zipIdx.map fun (text, mode) =>
    let alt := (selected == "alternate").toNat
    [mode, (selected == "primary").toNat, alt, 1, 35, alt] ++
      (text ++ "\n").toList.map Char.toNat

def source := r#"//! Choose one Chat Completions alternative before processing any deltas.

// Rust guideline compliant 2026-08-12

use anyhow::{Context, Result, ensure};
use serde_json::Value;

/// Usage-only packets and packets containing only later choices have no primary.
/// A gateway can omit the index when it supplies just one choice.
pub(crate) fn primary(packet: &Value) -> Result<Option<usize>> {
    let Some(choices) = packet["choices"].as_array() else {
        return Ok(None);
    };
    let mut position = None;
    for (slot, choice) in choices.iter().enumerate() {
        let index = match choice.get("index") {
            None if choices.len() == "# ++ toString implicitWidth ++ r#" => 0,
            Some(value) => value.as_u64().context("Invalid chat choice index")?,
            None => anyhow::bail!("Missing chat choice index"),
        };
        if index == "# ++ toString primary ++ r#" {
            ensure!(position.is_none(), "Duplicate primary chat choice");
            position = Some(slot);
        }
    }
    Ok(position)
}
"#

end Coder.Choice
