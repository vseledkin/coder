/- Idle edits in a Responses agent session. Model parsed placeholders and
   count generated progress sections, not their explanatory prose. -/
namespace Coder.PromptReload

inductive Part where
  | text (s : String)
  | transcript
  | image

structure Edit where
  template : List Part
  progress : Bool

structure Result where
  body : String
  sections : List Unit
  saved : String

def render (path image : String) (parts : List Part) : String :=
  parts.foldl (fun s part => s ++ match part with
    | .text t => t
    | .transcript => path
    | .image => image) ""

def source := render "{transcript_path}" "{image_part}"
def expand (path : String) := render path "an input_image part"

def reload (path : String) (edit : Edit) : Result :=
  ⟨expand path edit.template, if edit.progress then [()] else [], source edit.template⟩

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

def template (a b c : String) : List Part :=
  [.text a, .transcript, .text b, .image, .text c]

theorem substitutions (path a b c : String) :
    expand path (template a b c) = a ++ path ++ b ++ "an input_image part" ++ c ∧
    source (template a b c) = a ++ "{transcript_path}" ++ b ++ "{image_part}" ++ c := by
  simp [expand, source, render, template]

private def codes (s : String) := s.toList.map Char.toNat

def runs : List (List Nat) :=
  [true, true, false].zipIdx.flatMap fun (enabled, i) =>
    let parts := template ("Template " ++ toString i ++ " ") " · " "  "
    let result := reload "<session>/transcript.json" ⟨parts, enabled⟩
    [[i, enabled.toNat, result.sections.length], codes result.body, codes result.saved]

end Coder.PromptReload
