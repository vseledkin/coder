import Lean.Attributes

/-! Scope of a statement, not strength of evidence or trust in a proof.
Use the smallest boundary needed to state the claim. L5 is reserved for
an explicit whole-system result; no module inherits it. -/
namespace Coder.System.Levels

inductive Level | primitive | component | subsystem | interaction | profile | system
  deriving BEq, DecidableEq, Inhabited, Repr

def scale : List Level := [.primitive,.component,.subsystem,.interaction,.profile,.system]

def label : Level → String
  | .primitive => "L0 primitive"
  | .component => "L1 component"
  | .subsystem => "L2 subsystem"
  | .interaction => "L3 interaction"
  | .profile => "L4 product-profile"
  | .system => "L5 whole-system"

def resolve (base : Level) (attr : Option Level) := attr.getD base

theorem whole_requires_explicit (base : Level) (attr : Option Level) (localOnly : base ≠ .system) :
    resolve base attr = .system ↔ attr = some .system := by
  cases attr <;> simp [resolve, localOnly]

open Lean
syntax (name := coder_level) "coder_level " num : attr

initialize levelAttr : ParametricAttribute Level ← registerParametricAttribute {
  name := `coder_level
  descr := "Abstraction boundary: 0 primitive through 5 whole system"
  getParam := fun name stx => do
    let some n := stx[1].isNatLit? | throwError "{name}: expected a numeric Coder level"
    let some level := scale[n]? | throwError "{name}: Coder level must be 0 through 5"
    return level
}

initialize invariantAttr : TagAttribute ←
  registerTagAttribute `coder_invariant "A state or history invariant, rather than its preservation theorem"

end Coder.System.Levels
