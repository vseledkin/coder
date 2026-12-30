import Coder.System.HandoffOptions
import Coder.System.HandoffReplay

/-! Discharge the stable-offer rely for every published opening schedule.
The operational split between session/new and setting must predict the
same prompt, not just an identical final picker. -/
namespace Coder.System.OfferReplay
open HandoffReplay HandoffOptions

@[coder_level 2] def sample (k : Cut) : Case :=
  let a := attempt k
  let p := initial k
  ⟨a.row,a.project,a.eligible,a.selection,a.yes,a.dialog,p.session,
    ⟨p.offered,p.current.getD 0⟩,⟨p.offered,if k == .refused then 5 else 3⟩,a.after⟩

@[coder_level 2] theorem stable (k : Cut) :
    Stable (sample k) ∧ evidence (sample k) = attempt k := by
  cases k <;> exact ⟨fun _ => Iff.rfl,rfl⟩

@[coder_level 3] theorem agreement (k : Cut) (n : List Nat) (input : HandoffPrompt.Input)
    (d : HandoffPrompt.Draft) (es : List PermissionLoop.Event) :
    report (sample k) = HandoffOpen.run (attempt k) ∧
    request (sample k) = (if (HandoffOpen.run (attempt k)).effects.contains
      (.sessionNew (attempt k).project) && setting (initial k) 3 then some (17,3) else none) ∧
    run (sample k) n input d es = HandoffPrompt.run (attempt k) n input d es := by
  obtain ⟨fixed,same⟩ := stable k
  refine ⟨by rw [opening,same],?_,?_⟩
  · cases k <;> rfl
  · rw [(correspondence (sample k) n input d es fixed).2.2,same]

end Coder.System.OfferReplay
