import Coder.System.Levels
import Coder.Sigil.StandaloneGuard
import Coder.Steering

/-! A direct-protocol assertion checks the task host's already-resolved route.
It is neither a provider switch nor a new source of execution authority.
The terminal fixture uses a distinct Responses session and supplied quotes. -/
namespace Coder.SigilProtocol

@[coder_level 0] inductive Protocol | responses | chat | anthropic | unsupported deriving DecidableEq

@[coder_level 1] structure Selection where
  graph : Bool := true
  requested : Protocol := .chat
  resolved : Protocol := .chat
  direct : Bool := true
  supportedAuth : Bool := true
  bash : Bool := false
  full : Bool := true

@[coder_level 1] def supported (p : Protocol) := p == .chat || p == .anthropic

@[coder_level 1] def check (s : Selection) : SigilStandaloneGuard.Stage :=
  if !s.graph || !supported s.requested || s.bash then .arguments
  else if s.requested == s.resolved && s.direct && s.supportedAuth && s.full then .run
  else .configuration

@[coder_level 1] theorem exact_route (s : Selection) (h : check s = .run) :
    s.graph ∧ (s.requested = .chat ∨ s.requested = .anthropic) ∧ s.requested = s.resolved ∧
    s.direct ∧ s.supportedAuth ∧ s.full ∧ ¬s.bash := by
  simp [check, supported] at h
  grind

@[coder_level 0] def bad : List Selection := [
  {graph := false}, {requested := .unsupported}, {bash := true},
  {resolved := .responses}, {resolved := .anthropic}, {requested := .anthropic},
  {supportedAuth := false}, {direct := false}, {full := false}]

@[coder_level 1] theorem denied : ∀ s ∈ bad, check s ≠ .run := by decide

@[coder_level 1] def row (s : Selection) (i : Nat) :=
  let stage := check s
  let submit := (stage == .run).toNat
  [i, match stage with | .arguments => 2 | .configuration => 1 | .run => 0,
   (stage == .configuration).toNat, submit, submit]

-- Both terminals start with a permitted tool. With a cap the socket is
-- unavailable, so the sole note is held until the next cost check. Without
-- a cap a continuation consumes one accepted note; the other returns.
def chain (cap : Option Nat) :=
  Steering.run (if cap.isSome then [] else [.send,.send,.ack true,.ack false,.next])

def pending (cap : Option Nat) :=
  if cap.isSome then [0] else Steering.returned (chain cap) true

@[coder_level 3] def prior (graph : Bool) :=
  if graph then SigilCoder.advance 2 true {} .bash else Agent.run 2 true [.bash]

@[coder_level 3] def afterTool (graph : Bool) (cap spent : Option Nat) (notes : List Nat) :=
  Followup.dispatch (Followup.admit (prior graph) cap spent).status notes

@[coder_level 1] theorem no_socket (n : Nat) : chain (some n) = {} := rfl

@[coder_level 3] theorem restore (graph : Bool) (n : Nat) (spent : Option Nat) (notes : List Nat)
    (blocked : ∀ k ∈ spent, n ≤ k) :
    afterTool graph (some n) spent notes = {restored := notes} :=
  Followup.cost_stop _ _ _ _ blocked

@[coder_level 3] theorem no_loss (graph : Bool) (cap spent : Option Nat) (notes : List Nat) :
    let d := afterTool graph cap spent notes
    d.prompts.flatten ++ d.restored = notes := Followup.order _ _

@[coder_level 3] def budget (graph : Bool) (cap : Option Nat) :=
  let live := chain cap
  let d := afterTool graph cap (some 2) (pending cap)
  let sends := 1 + (decide (d.prompts ≠ [])).toNat
  [cap.getD 0, sends, sends + live.prior.length, (Steering.consumed live true).length,
   d.prompts.flatten.length, d.restored.length, (prior graph).runs,
   (Spending.policy cap (some 2) == .reached).toNat]

@[coder_level 3] theorem agreement (cap : Option Nat) : budget true cap = budget false cap := rfl

theorem continued : Steering.consumed (chain none) true = [0] ∧ pending none = [1] := ⟨rfl,rfl⟩

end Coder.SigilProtocol

open Coder.SigilProtocol in
@[coder_level 1] def Coder.sigilProtocol := bad.zipIdx.map fun (s,i) => row s i

@[coder_level 3] def Coder.sigilSteerBudget := [none, some 2, some 3].map (SigilProtocol.budget true)
