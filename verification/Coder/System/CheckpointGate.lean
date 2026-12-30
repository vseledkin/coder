import Coder.System.DirtyRefresh

/-! One ordinary user save, after transcript replacement. The prior turn is
fully settled, with no pending tool or migration. A well-formed external
edit is distinct from BOTH checkpoint hashes. Images stand for exact bytes,
not collision resistance. A successful load includes all repair writes. -/
namespace Coder.System.CheckpointGate

@[coder_level 1] structure Image where
  items : List Nat
  generation : Nat
  edits : Nat := 0
  rollback : Bool := false
  deriving DecidableEq

@[coder_level 1] structure State where
  raw : List Nat
  good : List Nat
  disk : Image
  live : Image
  staged : Option Image := none
  notices : Nat := 0
  deriving DecidableEq

@[coder_level 1] def clean (x : Image) : State := ⟨x.items,x.items,x,x,none,0⟩

@[coder_level 2] def save (x : Image) (item : Nat) (fault : Bool) : State :=
  let y := {x with items := x.items ++ [item],generation := x.generation + 1}
  if fault then {clean x with raw := y.items,live := y,staged := some y}
  else clean y

@[coder_level 2] def load (s : State) : State :=
  match s.staged with
  | some y => if s.raw = y.items ∨ s.raw = s.disk.items then clean y else edited
  | none => if s.raw = s.disk.items then {s with live := s.disk} else edited
where
  edited :=
    let y := {s.disk with items := s.raw,edits := s.disk.edits + 1,rollback := true}
    {s with disk := y,live := y,staged := none,notices := s.notices + 1}

-- The fast path intentionally defers a transcript-only edit to prepare.
@[coder_level 2] def prepare (s : State) : State :=
  if s.raw = s.live.items then s else
    let y := {s.live with items := s.raw ++ [5],generation := s.live.generation + 1,
                          edits := s.live.edits + 1,rollback := true}
    {s with raw := y.items,disk := y,live := y,staged := none,notices := s.notices + 1}

@[coder_level 3] theorem stable (s : State) :
    let t := load s
    t.staged = none ∧ t.live = t.disk ∧ t.raw = t.disk.items ∧
    prepare t = t ∧ load t = t := by
  cases h : s.staged <;> simp [load,h] <;> split <;>
    simp_all [prepare,load.edited,clean]

@[coder_level 3] theorem finish (x : Image) (item : Nat) :
    load (save x item true) = save x item false := by simp [load,save,clean]

@[coder_level 3] theorem external_edit (x : Image) (item : Nat) (raw : List Nat)
    (old : raw ≠ x.items) (new : raw ≠ x.items ++ [item]) :
    let t := load {save x item true with raw}
    t.staged = none ∧ t.live.items = raw ∧ t.live.generation = x.generation ∧
    t.live.rollback ∧ t.good = x.items ∧ t.notices = 1 ∧ t.live.edits = x.edits + 1 := by
  simp [save,load,load.edited,old,new,clean]

@[coder_level 3] theorem guarded (d : Recovery.Disk) (s : State) (x : Refresh.Checks)
    (force : Bool) (staged : s.staged.isSome)
    (pass : DirtyRefresh.check d s.staged.isSome force x = .current ∨
      DirtyRefresh.check d s.staged.isSome force x = .reloaded) :
    DirtyRefresh.check d s.staged.isSome force x = .reloaded ∧
    x.sameId ∧ x.sameCwd ∧ x.routePermits ∧ x.options ∧
    (load s).staged = none ∧ prepare (load s) = load s ∧ load (load s) = load s := by
  have ok := pass.resolve_left (by simp [DirtyRefresh.current,staged])
  have full : Refresh.reload x = .reloaded := by
    cases hr : x.revision <;> simp [DirtyRefresh.check,Refresh.check,Refresh.reload,staged,hr] at ok ⊢ <;> grind
  obtain ⟨_,id,cwd,route,_,_,_,opts⟩ := (Refresh.compatible x).mp full
  obtain ⟨a,_,_,b,c⟩ := stable s
  exact ⟨ok,id,cwd,route,opts,a,b,c⟩

end Coder.System.CheckpointGate
