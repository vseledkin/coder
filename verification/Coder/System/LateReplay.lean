import Coder.System.SplitLogin

/-! Synthetic direct CLI: a held re-login crossing a second browser and
possibly discovery, revocation and a third browser. The fixed issuer supplies
valid claims. Labels denote distinct *pairs*, not displayed token values. -/
namespace Coder.System.LateReplay
open KeyHistory SplitLogin

@[coder_level 1] structure Case where
  scenario : Nat
  replace : Bool
  scope : Bool
  delayed : Nat
  plan : Bool

@[coder_level 1] def cases : List Case :=
  [⟨0,true,true,1,true⟩,⟨1,true,true,2,true⟩,⟨2,true,true,1,false⟩,
    ⟨3,true,false,1,true⟩,⟨4,false,false,1,true⟩]

@[coder_level 1] inductive Event where
  | hold | challenge | rotate | logout | intervene | release
  deriving DecidableEq

@[coder_level 1] def order (c : Case) : List Event :=
  [.hold,.challenge] ++ (if c.scope then [.rotate,.logout,.intervene] else []) ++ [.release]

@[coder_level 1] def answer (i id : Nat) (scope : Bool) : Answer :=
  ⟨i,id,[.wrongState,.code true true],⟨20,21,3600⟩,scope⟩

@[coder_level 1] def rotated : Pair := ⟨31,32,3600⟩

-- Retain scope, registration and address flags separately from token material.
-- A's original registration has no email, B's dormant record no registration.
@[coder_level 1] structure Metadata where
  registered : Bool
  email : Bool
  scope : Bool
  deriving DecidableEq

@[coder_level 2] structure Image where
  world : World
  profile : Nat → Metadata

@[coder_level 2] def seed : Image :=
  ⟨init ⟨some 1,fun j => if j = 1 then some (⟨10,21,4102444800⟩,true) else none⟩,
    fun j => ⟨j == 1,false,j == 1⟩⟩

@[coder_level 2] def event (c : Case) (s : World) : Event → Outcome × World
  | .hold => step s (.begin 0 false)
  | .challenge => step (step s (.begin 1 c.replace)).2 (.finish 1 (answer 1 2 c.scope))
  | .rotate => step s (.renew 2 ⟨0,some 20,.rotated rotated none⟩)
  | .logout => step s .logout
  | .intervene => step (step s (.begin 2 false)).2 (.finish 2 (answer 2 1 true))
  | .release => step s (.finish 0 (answer 0 c.delayed c.plan))

@[coder_level 2] def next (c : Case) (s : Image) (e : Event) : Image :=
  let r := event c s.world e
  ⟨r.2, fun j => match r.1 with
    | .published p => if r.2.store.active = some j then ⟨true,true,p⟩ else s.profile j
    | _ => s.profile j⟩

@[coder_level 1] def code : Outcome → Nat
  | .published true | .edited => 1
  | .published false => 2
  | .rejected => 3
  | _ => 0

@[coder_level 1] def start (c : Case) (s : Image) (e : Event) : Nat × Nat × Nat :=
  if e = .hold ∨ e = .challenge ∨ e = .intervene then
    let m := s.profile (s.world.store.active.getD 0)
    if (e = .challenge ∧ c.replace) ∨ !m.registered then (2,1,1)
    else (1,if m.email then 2 else 0,1)
  else (0,0,0)

@[coder_level 1] def calls : Event → Nat
  | .release => 0
  | .rotate => 3
  | .logout => 2
  | _ => 1

@[coder_level 2] def same (s t : Image) (j : Nat) : Bool :=
  s.world.store.saved j == t.world.store.saved j && s.profile j == t.profile j

@[coder_level 2] def account (s t : Image) (j : Nat) : List Nat :=
  let m := t.profile j
  let present := (t.world.store.saved j).isSome
  [m.registered.toNat,present.toNat,m.scope.toNat,(present && m.scope).toNat,(same s t j).toNat]

@[coder_level 3] def row (c : Case) (s : Image) (e : Event) : List Nat :=
  let t := next c s e
  let h := start c s e
  let a := t.world.store
  let j := a.active.getD 0
  let waiting := match t.world.slot 0 with | .pending _ => true | _ => false
  let unchanged := same s t 1 && same s t 2 && s.world.store.active == a.active
  let revoke := e == .logout && s.world.store.saved 2 == some (rotated,true)
  [c.scenario,e.ctorIdx,waiting.toNat,h.1,h.2.1,h.2.2,code (event c s.world e).1,calls e,
   (j == 1).toNat,(j == 2).toNat,(select a).isSome.toNat,(a.saved j).isSome.toNat] ++
   account s t 1 ++ account s t 2 ++
   [1,1,1,(a.saved 2 == some (rotated,true)).toNat,revoke.toNat,unchanged.toNat]

@[coder_level 3] def rows (c : Case) (s : Image) : List Event → List (List Nat)
  | [] => []
  | e :: es => row c s e :: rows c (next c s e) es

end Coder.System.LateReplay
namespace Coder
open System.LateReplay
@[coder_level 3] def lateLogin := cases.flatMap fun c => rows c seed (order c)
end Coder
