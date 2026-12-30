import Coder.System.Levels
/-! Sigil's sequential control edges for one node outcome. A fallback is
optional and unique by construction. Guards can inspect a snapshot, not
perform an effect. A conflict is not permission to take the first edge. -/
namespace Coder.Sigil

structure Edges (Snapshot Target : Type) where
  guards : List (Snapshot → Option Target)
  otherwise : Option Target := none

@[coder_level 0] def Edges.enabled (edges : Edges S T) (s : S) : List T :=
  edges.guards.filterMap (fun guard => guard s)

def route (edges : Edges S T) (s : S) : Option T :=
  match edges.enabled s with
  | [] => edges.otherwise
  | [target] => some target
  | _ => none

-- Independent declarative rule for a permitted transition.
def Permits (edges : Edges S T) (s : S) (target : T) : Prop :=
  edges.enabled s = [target] ∨ (edges.enabled s = [] ∧ edges.otherwise = some target)

theorem route_iff (edges : Edges S T) (s : S) (t : T) :
    route edges s = some t ↔ Permits edges s t := by
  unfold route Permits
  cases edges.enabled s with
  | nil => simp
  | cons a rest => cases rest <;> simp

theorem deterministic (edges : Edges S T) (s : S) (a b : T)
    (ha : Permits edges s a) (hb : Permits edges s b) : a = b := by
  rw [← route_iff] at ha hb
  exact Option.some.inj (ha.symm.trans hb)

theorem conflict (edges : Edges S T) (s : S) (a b : T) (rest : List T)
    (h : edges.enabled s = a :: b :: rest) : route edges s = none := by
  simp [route, h]

theorem missing (edges : Edges S T) (s : S) (h : edges.enabled s = [])
    (absent : edges.otherwise = none) : route edges s = none := by
  simp [route, h, absent]

end Coder.Sigil
