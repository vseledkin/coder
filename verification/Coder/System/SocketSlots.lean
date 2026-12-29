import Coder.Steering
import Coder.System.Session

/-! A single Responses socket. Only a terminal for the active response may
supply usage. A successor consumes a nonempty accepted batch but does not
commit it yet. Distinguish a missing report from a reported zero. Explicit
identities are checked here; anonymous frames rely on ordered dispatch. -/
namespace Coder.System.SocketSlots
open Session (Receipt)

@[coder_level 1] structure Row where
  id : Option String
  report : Option Receipt

@[coder_level 1] structure State where
  notes : List Steering.Event := []
  rows : List Row := []
  active : Option String := none
  created : Bool := false
  held : Bool := false

@[coder_level 1] def names (rs : List Row) := rs.filterMap Row.id
@[coder_level 1] def bills (rs : List Row) := rs.filterMap Row.report

@[coder_level 1] inductive Frame where
  | create (id : Option String)
  | send | ack (ok : Bool)
  | terminal (id : Option String) (report : Option Receipt)

@[coder_level 1] def fresh (s : State) (id : Option String) :=
  id.all fun key => !(names s.rows).contains key

@[coder_level 1] def same (a b : Option String) : Bool :=
  a.all fun x => b.all fun y => x == y

-- None is a protocol stop; settle the previous prefix, not a fabricated
-- successor. Sending a note is not a physical model launch.
@[coder_level 3] def step (s : State) : Frame → Option State
  | .send => if !s.held && s.active.isSome then
       some {s with notes := s.notes ++ [.send]} else none
  | .ack ok => some {s with notes := s.notes ++ [.ack ok]}
  | .create id =>
    if !fresh s id then none
    else if s.held then
      if (Steering.run s.notes).accepted.isEmpty then none else
        some {s with active := id, created := true, held := false, notes := s.notes ++ [.next]}
    else if s.created then none else some {s with active := id, created := true}
  | .terminal id report =>
    let key := id.or s.active
    if !s.held && same s.active id && fresh s key then
      some {s with held := true, rows := s.rows ++ [⟨key,report⟩]} else none

@[coder_level 1] def received (s : State) : Frame → List Row
  | .terminal id r => [⟨id.or s.active,r⟩]
  | _ => []

@[coder_invariant, coder_level 3] def Valid (s : State) : Prop :=
  (names s.rows).Nodup ∧
  s.rows.length = (Steering.run s.notes).prior.length + s.held.toNat

@[coder_level 3] theorem initial : Valid {} := ⟨List.nodup_nil,rfl⟩

@[coder_level 1] theorem extend (s : State) (r : Row) (ok : (names s.rows).Nodup)
    (new : fresh s r.id = true) : (names (s.rows ++ [r])).Nodup := by
  obtain ⟨id,b⟩ := r
  cases id with
  | none => simpa [names] using ok
  | some key =>
    have notin : key ∉ names s.rows := by simpa [fresh] using new
    simpa [names,List.nodup_append] using
      (show (names s.rows).Nodup ∧ ∀ a ∈ names s.rows, a ≠ key from
        ⟨ok,fun a ha e => notin (e ▸ ha)⟩)

variable {s t : State} {x : Frame}

@[coder_level 3] theorem preserves (v : Valid s) (move : step s x = some t) :
    Valid t ∧ t.rows = s.rows ++ received s x := by
  obtain ⟨nd,len⟩ := v
  cases x with
  | create id =>
    simp only [step] at move
    split at move
    · contradiction
    split at move
    · rename_i held
      split at move
      · contradiction
      · rename_i accepted
        cases move
        have change : (Steering.run (s.notes ++ [.next])).prior =
            (Steering.run s.notes).prior ++ [(Steering.run s.notes).accepted] := by
          simp only [Steering.run,List.foldl_append,List.foldl_cons,List.foldl_nil,Steering.step]
          simp only [Steering.run] at accepted
          rw [ite_eq_right accepted]
        exact ⟨⟨nd,by simpa [change,held] using len⟩,by simp [received]⟩
    · split at move
      · contradiction
      · cases move; exact ⟨⟨nd,len⟩,by simp [received]⟩
  | send =>
    simp only [step] at move
    split at move
    · cases move
      exact ⟨⟨nd,by simpa [Steering.run,Steering.step] using len⟩,by simp [received]⟩
    · contradiction
  | ack ok =>
    simp only [step,Option.some.injEq] at move; subst t
    have eq : (Steering.run (s.notes ++ [.ack ok])).prior = (Steering.run s.notes).prior := by
      simp only [Steering.run,List.foldl_append,List.foldl_cons,List.foldl_nil,Steering.step]
      split <;> rfl
    exact ⟨⟨nd,by simpa [eq] using len⟩,by simp [received]⟩
  | terminal id report =>
    simp only [step] at move
    split at move
    · rename_i ok; cases move
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at ok
      exact ⟨⟨extend s ⟨id.or s.active,report⟩ nd ok.2,by simp [len,ok.1.1]⟩,rfl⟩
    · contradiction

@[coder_level 2] def run (s : State) : List Frame → State × List Row
  | [] => (s,[])
  | x :: xs => match step s x with
    | none => (s,[])
    | some t => let tail := run t xs; (tail.1, received s x ++ tail.2)

@[coder_level 3] theorem history (v : Valid s) (xs : List Frame) :
    let out := run s xs
    Valid out.1 ∧ out.1.rows = s.rows ++ out.2 ∧
    bills out.1.rows = bills s.rows ++ bills out.2 := by
  induction xs generalizing s with
  | nil => simp [run,v,bills]
  | cons x xs ih =>
    cases eq : step s x with
    | none => simp [run,eq,v,bills]
    | some t =>
      obtain ⟨next,rows⟩ := preserves v eq
      obtain ⟨last,word,_⟩ := ih next
      simp [run,eq,last,word,rows,bills]

@[coder_level 3] theorem bound {id : String} {other : Option String} {r : Option Receipt}
    (atId : s.active = some id) (move : step s (.terminal other r) = some t) :
    (other = none ∨ other = some id) ∧ id ∉ names s.rows ∧
    t.rows = s.rows ++ [⟨some id,r⟩] := by
  cases other <;> simp [step,atId,same,fresh] at move ⊢ <;> grind

@[coder_level 3] theorem locked (active : s.created = true) (openSlot : s.held = false)
    (id : Option String) : step s (.create id) = none := by simp [step,active,openSlot]

@[coder_level 3] theorem guarded (ready : s.held = true) (id : Option String)
    (move : step s (.create id) = some t) :
    (Steering.run s.notes).accepted ≠ [] ∧ t.rows = s.rows ∧ t.held = false ∧
    (Steering.run t.notes).prior = (Steering.run s.notes).prior ++ [(Steering.run s.notes).accepted] := by
  simp [step,ready] at move
  obtain ⟨_,h,rfl⟩ := move
  simp [Steering.run] at h
  simp [Steering.run,Steering.step,h]

end Coder.System.SocketSlots
