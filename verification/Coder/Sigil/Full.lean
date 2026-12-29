import Coder.System.Levels
import Coder.Sigil.Replay

/-! Full is the unprojected legacy control. No explicit program means no
interpreter dispatch. An invalid explicit program must never select Full.
These observations cover the bounded, text-only, below-threshold fixture,
not equality of real wire payloads, spend or arbitrary CLI invocations. -/
namespace Coder.SigilFull
open Agent

@[coder_level 0] inductive Path | legacy | graph | rejected
  deriving DecidableEq

@[coder_level 1] def select (explicit valid : Bool) : Path :=
  if explicit then if valid then .graph else .rejected else .legacy

@[coder_level 1] theorem legacy_iff (explicit valid : Bool) : select explicit valid = .legacy ↔ explicit = false := by
  cases explicit <;> cases valid <;> decide

-- Only one matching FinishView can consume a settled turn's token.
@[coder_level 1] def finishView (pending : Option Nat) (turn view : Nat) : Option (Option Nat) :=
  if pending = some turn ∧ view = turn then some none else none

@[coder_level 1] theorem finalize_once (id next : Nat) :
    finishView (some id) id id = some none ∧ finishView none next next = none := by
  simp [finishView]

-- Independently compare both default and explicit Full to the graph. The
-- two extra counts are the graph's measure.fits and post-probe checks.
@[coder_level 3] def row (limit : Nat) (rs : List Reply) :=
  let old := Agent.run limit false rs
  let graph := rs.foldl (SigilCoder.advance limit false) ({} : Turn)
  [SigilReplay.status old.status, old.calls, SigilReplay.status old.status, old.calls,
    SigilReplay.status graph.status, graph.calls, graph.calls, graph.calls]

@[coder_level 3] theorem text_agrees (limit : Nat) (rs : List Reply) :
    (row limit rs).take 2 = ((row limit rs).drop 4).take 2 := by
  simp [row, SigilCoder.history_agrees]

@[coder_level 0] def scenarios : List (Nat × List Reply) := (1,[.answer]) :: SigilReplay.scripts
end Coder.SigilFull

@[coder_level 3] def Coder.sigilFull := SigilFull.scenarios.map fun (n, rs) => SigilFull.row n rs
