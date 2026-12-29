import Coder.System.Levels
import Coder.Discovery

/- A Google login is a destination in the picker, not an HTTP credential.
   The agent owns its own session; the native transcript stays parked. -/
namespace Coder.AgentPicker
open Discovery (Row Listing menu)

@[coder_level 0] inductive Login | apiKey | google | plan | codex | cloud | copilot | anonymous
  deriving DecidableEq

@[coder_level 1] def display (login : Nat → Login) (active : Nat × Nat) (r : Row) :=
  (r.2, login r.1.1, decide (active = (r.1.1, r.2)))

@[coder_level 1] theorem distinct (login : Nat → Login) (active : Nat × Nat) (a b : Discovery.Scope) (id : Nat)
    (h : login a.1 ≠ login b.1) : display login active (a,id) ≠ display login active (b,id) := by
  intro same
  exact h (congrArg (fun v => v.2.1) same)

@[coder_level 1] structure State where
  native : List Nat
  agent : Option Nat := none
  sessions : Nat := 1 -- login probes an empty directory
  prompts : List Nat := []

@[coder_level 1] def start (s : State) (r : Row) (revision : Nat) (offered : List Nat) (consent : Bool) :=
  if r.1.2 = revision ∧ r.2 ∈ offered ∧ (s.agent.isSome ∨ consent) then
    { s with agent := some r.2, sessions := s.sessions + s.agent.isNone.toNat }
  else s

@[coder_level 1] theorem stale (s : State) (r : Row) (rev ids consent) (h : r.1.2 ≠ rev) :
    start s r rev ids consent = s := by simp [start,h]

@[coder_level 1] theorem consent_required (s : State) (r rev ids) (h : s.agent = none) :
    start s r rev ids false = s := by simp [start,h]

@[coder_level 1] theorem reuse (s : State) (r rev ids consent) (h : s.agent.isSome) :
    (start s r rev ids consent).sessions = s.sessions := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp h
  unfold start
  split <;> simp [hm]

@[coder_level 1] def send (s : State) (text : Nat) : State :=
  if s.agent.isSome then {s with prompts := s.prompts ++ [text]}
  else {s with native := s.native ++ [text]}

@[coder_level 1] theorem isolated (s : State) (text : Nat) (live : s.agent.isSome) :
    (send s text).native = s.native ∧ (send s text).prompts = s.prompts ++ [text] := by
  simp [send,live]

@[coder_level 1] def allow (owned active once approved : Bool) := owned && active && once && approved

@[coder_level 1] theorem requires_approval (owned active once approved : Bool) :
    allow owned active once approved = true → approved = true ∧ once = true ∧ owned = true ∧ active = true := by
  simp [allow]; grind

def runs : List (List Nat) :=
  let login (id : Nat) := if id = 0 then Login.apiKey else Login.google
  let sources : List Listing := [⟨(0,1),some [1]⟩,⟨(1,1),some [2,1]⟩]
  let rows := ((menu (fun _ => 1) sources).filter (·.2 == 1)).map (display login (0,1))
  let initial : State := {native := [10,11]}
  let declined := start initial ((1,1),1) 1 [2,1] false
  let first := send (start declined ((1,1),1) 1 [2,1] true) 12
  let second := send (start first ((1,1),2) 1 [2,1] false) 13
  let back := send {second with agent := none} 14
  [[rows.length, (rows.contains (1,.apiKey,true)).toNat, (rows.contains (1,.google,false)).toNat],
   [declined.sessions, second.sessions, second.prompts.length, (!allow true true true false).toNat],
   [(second.prompts.contains 10).toNat, (second.prompts.contains 12).toNat,
    (back.native.contains 11).toNat, (back.native.contains 12).toNat, (login 0 == .apiKey).toNat]]

end Coder.AgentPicker
