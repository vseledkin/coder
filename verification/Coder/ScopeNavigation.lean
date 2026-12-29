import Coder.System.Levels
/-! Expanded chart controls. Model scale in basis points and displacement
of the viewport origin in screen points. This is a rounded observation of
an 800×400 viewport covering a 400×400 graph, not a floating-point proof. -/
namespace Coder.ScopeNavigation

@[coder_level 0] structure View where
  scale : Nat := 10000
  x : Int := 0
  y : Int := 0

@[coder_level 0] def clamp (scale : Nat) := min 100000 (max 1000 scale)

@[coder_level 0] theorem limits (n : Nat) : 1000 ≤ clamp n ∧ clamp n ≤ 100000 := by
  unfold clamp
  omega

def home (v : View) : View := { v with x := 0, y := 0 }

theorem position_only (v : View) : (home v).scale = v.scale := rfl

-- Preserve the world coordinate at the viewport center, rounding only the
-- resulting origin. In these probes the initial scale is exactly 2.
def zoom (v : View) (next : Nat) : View :=
  let scale := clamp next
  let offset (old center : Int) :=
    ((old + center) * scale + (v.scale : Int) / 2) / v.scale - center
  ⟨scale, offset v.x 400, offset v.y 200⟩

theorem reset (v : View) : home (zoom v 10000) = ({} : View) := rfl

def step (v : View) := zoom v (v.scale * 115 / 100)

@[coder_level 0] def signed (n : Int) := if n < 0 then 2 * n.natAbs - 1 else 2 * n.natAbs

@[coder_level 0] def row (v : View) : List Nat :=
  [((v.scale + 50) / 100 : Nat), ((2 * v.scale + 50) / 100 : Nat), signed v.x, signed v.y]

end Coder.ScopeNavigation

open Coder.ScopeNavigation in
def Coder.scopeNavigation : List (List Nat) :=
  let initial : View := {}
  let first := step initial
  let second := step (home first)
  let normal := zoom second 10000
  let shrink := (List.range 48).foldl (fun n _ => clamp (n * 100 / 115)) normal.scale
  let grow := (List.range 48).foldl (fun n _ => clamp (n * 115 / 100)) shrink
  [initial, first, home first, second, normal, home normal,
    home (zoom normal shrink), home (zoom normal grow)].map row
