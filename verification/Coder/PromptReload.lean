import Coder.System.Levels
/- Idle edits in a Responses agent session. Model parsed placeholders and
   count generated progress sections, not their explanatory prose. -/
namespace Coder.PromptReload

@[coder_level 0] inductive Part where
  | text (s : String)
  | transcript
  | image
  deriving DecidableEq

@[coder_level 0] structure Edit where
  template : List Part
  progress : Bool
  deriving DecidableEq

structure Result where
  body : String
  sections : List Unit
  saved : String

@[coder_level 0] def render (path image : String) (parts : List Part) : String :=
  parts.foldl (fun s part => s ++ match part with
    | .text t => t
    | .transcript => path
    | .image => image) ""

@[coder_level 0] def source := render "{transcript_path}" "{image_part}"
@[coder_level 0] def expand (path : String) := render path "an input_image part"

def reload (path : String) (edit : Edit) : Result :=
  ⟨expand path edit.template, if edit.progress then [()] else [], source edit.template⟩

-- Treat equal content fingerprints as equal parsed input. A stat match
-- alone cannot justify reuse, even when the progress setting is unchanged.
def refresh (path : String) (cached disk : Edit) (sameStamp : Bool) : Result :=
  if sameStamp = true ∧ cached = disk then reload path cached else reload path disk

theorem fresh (path : String) (cached disk : Edit) (sameStamp : Bool) :
    refresh path cached disk sameStamp = reload path disk := by
  unfold refresh
  split
  · rename_i h
    rw [h.2]
  · rfl

/-- Each edit supplies the next request and survives on disk, in order. -/
theorem history (path : String) (edits : List Edit) :
    (edits.map (reload path)).map (fun r => (r.body, r.saved)) =
      edits.map (fun e => (expand path e.template, source e.template)) := by
  simp [List.map_map, Function.comp_def, reload]

/-- Repeated enablement never stacks generated sections; disabling removes them. -/
theorem no_stack (path : String) (edits : List Edit) :
    (edits.map (reload path)).map (fun r => r.sections.length) =
      edits.map (fun e => e.progress.toNat) := by
  induction edits with
  | nil => rfl
  | cons e es ih => cases h : e.progress <;> simp [reload, h, ih]

@[coder_level 0] def template (a b c : String) : List Part :=
  [.text a, .transcript, .text b, .image, .text c]

@[coder_level 0] theorem substitutions (path a b c : String) :
    expand path (template a b c) = a ++ path ++ b ++ "an input_image part" ++ c ∧
    source (template a b c) = a ++ "{transcript_path}" ++ b ++ "{image_part}" ++ c := by
  simp [expand, source, render, template]

@[coder_level 0] private def codes (s : String) := s.toList.map Char.toNat

def runs : List (List Nat) :=
  [true, true, false].zipIdx.flatMap fun (enabled, i) =>
    let edit := fun (n : Nat) (on : Bool) =>
      Edit.mk (template ("Template " ++ toString n ++ " ") " · " "  ") on
    let sameStamp := i == 1
    let result := refresh "<session>/transcript.json" (edit (i - 1) true) (edit i enabled) sameStamp
    [[i, enabled.toNat, result.sections.length, sameStamp.toNat], codes result.body, codes result.saved]

end Coder.PromptReload
