import Coder.System.Levels
/-! A successful build alone does not demonstrate local compilation reuse.
The runner supplies fresh targets; MBX supplies counters for each build.
This is not a claim about elapsed time or the provider prompt cache. -/
namespace Coder.BuildReuse

@[coder_level 0] structure Sample where
  succeeded : Bool
  hits : Nat
  transferred : Nat
  divergences : Nat

def demonstrated (s : Sample) : Bool :=
  s.succeeded && s.hits > 0 && s.transferred == 0 && s.divergences == 0

theorem local_hits (s : Sample) (h : demonstrated s) :
    s.succeeded ∧ s.hits > 0 ∧ s.transferred = 0 ∧ s.divergences = 0 := by
  simpa [demonstrated, and_assoc] using h

theorem no_hit (ok : Bool) (bytes errors : Nat) :
    demonstrated ⟨ok, 0, bytes, errors⟩ = false := by simp [demonstrated]

def observations :=
  [false,true].flatMap fun ok => [0,1,350].flatMap fun hits =>
    [0,1].flatMap fun bytes => [0,1].map fun errors =>
      [ok.toNat,hits,bytes,errors,(demonstrated ⟨ok,hits,bytes,errors⟩).toNat]
end Coder.BuildReuse

def Coder.buildReuse := Coder.BuildReuse.observations

namespace Coder.Install

/-- Invocation counts in CLI, voice, Scope order. Make coalesces shared prerequisites. -/
def counts (full voice scope : Bool) : List Nat :=
  [full.toNat, (full || voice).toNat, (full || scope).toNat]

theorem complete (voice scope : Bool) : counts true voice scope = [1,1,1] := rfl

end Coder.Install

open Coder.Install in
def Coder.installPlan := [counts true false false, counts false true false,
  counts false false true, counts true true true]
