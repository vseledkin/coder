import Coder.System.Levels

/-! Structural guide coverage is separate from proof of the documented
behavior. An image can be waived for a text-only, sensitive or variable
surface, never by silently dropping the visual decision. -/
namespace Coder.System.Documentation

@[coder_level 0] inductive Visual | image | cli | privateData | variableOutput
  deriving DecidableEq

@[coder_level 0] structure Entry where
  hasSection : Bool
  mentions : Bool
  image : Bool

def accepted (v : Visual) (e : Entry) :=
  e.hasSection && e.mentions && (v != .image || e.image)

theorem human_required (v : Visual) (e : Entry) (h : accepted v e = true) :
    e.hasSection = true ∧ e.mentions = true := by
  simp [accepted] at h
  exact h.1

theorem screen_required (e : Entry) (h : accepted .image e = true) : e.image = true := by
  simp [accepted] at h
  exact h.2

def covered (surface : List String) (guides : String → Option (Visual × Entry)) :=
  surface.all fun name => (guides name).any fun (v,e) => accepted v e

theorem every_feature (surface : List String) (guides : String → Option (Visual × Entry))
    (pass : covered surface guides = true) (key : String) (advertised : key ∈ surface) :
    ∃ v e, guides key = some (v,e) ∧ e.hasSection ∧ e.mentions ∧ (v = .image → e.image) := by
  have hit := (List.all_eq_true.mp pass) key advertised
  cases h : guides key with
  | none => simp [h] at hit
  | some pair =>
    obtain ⟨v,e⟩ := pair
    have ok : accepted v e = true := by simpa [h] using hit
    obtain ⟨hasSectionOk,mentions⟩ := human_required _ _ ok
    exact ⟨v,e,rfl,hasSectionOk,mentions,by rintro rfl; exact screen_required _ ok⟩

-- Real section, wrong heading, prefix collision, empty alt, absent image.
@[coder_level 0] def examples : List Entry := [⟨true,true,true⟩,⟨false,false,false⟩,⟨true,false,false⟩,
  ⟨true,true,false⟩,⟨true,true,false⟩]

end Coder.System.Documentation

open Coder.System.Documentation in
def Coder.documentationChecks := examples.map fun e =>
  [e.hasSection.toNat,e.mentions.toNat,e.image.toNat,(accepted .image e).toNat]
