import Coder.System.PrefixReplay
import Coder.System.RetiredGrant

/-! Every early read can independently fail despite later restoration.
A raw ownership bit copied across release is not valid lock evidence. -/
namespace Coder.System.Authority.PrefixReplay
open BoundRequest (observe)
open EnrolledWriter (admitted waiting ctx)

@[coder_level 2] def stale := {point with paths := (cuts true).final}
@[coder_level 3] theorem earlier :
    let p := reads false
    let h := p.host
    let bad := {raw with paths := stale.paths}
    observe job {p with goal := bad} = .beforeSave ∧
    observe job {p with prompt := bad} = .beforePrompt ∧
    observe job {p with host := {h with raw := bad}} = .host .raw ∧
    observe job {p with host := {h with bind := stale}} = .host .bind ∧
    observe job {p with host := {h with opening := stale}} = .host .opening ∧
    observe job {p with host := {h with send := stale}} = .host .send ∧
    observe job p = .response .spawnGate := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 3] theorem copied :
    let c := ctx profile
    let s := admitted profile
    let w := waiting profile
    let old := EnrolledWriter.pre profile
    let g := (BoundRequest.right job)
    let first := {g with binding := old.owner,epoch := s.writer.selection.epoch}
    Ownership.authority s.writer.selection = some first ∧ first.tools = g.tools ∧
    first.route = g.route ∧ first.binding.descriptor = g.binding.descriptor ∧
    ¬Valid old {w with writer := s.writer} ∧
    ¬Valid c {BoundRequest.start job with writer := s.writer} ∧
    ¬Current c (BoundRequest.start job) first ∧
    ¬Current c {BoundRequest.start job with env := w.env} g ∧
    Current c (BoundRequest.start job) g := by
  intro c s w old g first
  exact ⟨rfl,rfl,rfl,rfl,(fun h => by cases h.2.2.2),
    fun h => EnrolledWriter.different profile (congrArg Ownership.Binding.lease h.2.2.1),
    (EnrolledWriter.retired profile [] first rfl).2.2,(fun h => by cases h.2.2.1),
    (EnrolledWriter.authorized profile [] [true]).1⟩

end Coder.System.Authority.PrefixReplay
