import Coder.System.CheckpointGate

/-! Compare a clean cache hit, a forced repair and an independent Resume.
IDs denote U, A, V, W and the Responses developer note. The prior paid
turn is fixed; neither another model call nor a pending file is supplied. -/
namespace Coder.System.CheckpointGate

@[coder_level 0] def digits (xs : List Nat) := xs.foldl (fun acc i => 10*acc+i) 0

@[coder_level 3] def row (i phase gate result sessions : Nat) (s : State) : List Nat :=
  let d := s.disk
  let l := s.live
  let k := digits s.good
  let cp := match s.staged with
    | none => [0,0,0,0]
    | some y => [digits y.items,y.generation,(d.items == [1,2]).toNat,(y.items == s.raw).toNat]
  [i,phase,gate,result,0] ++ cp ++ [k,0,if k == 12 then 1 else if k == 123 then 2 else 3,
    digits s.raw,digits l.items,d.generation,l.generation,(d.items == s.raw).toNat,
    (l.items == s.raw).toNat,d.edits,l.edits,d.rollback.toNat,l.rollback.toNat,1,1,1,1,
    sessions,1 + (phase != 0).toNat,1,s.notices,0,19 + 32*s.staged.isSome.toNat]

@[coder_level 3] def rows (i : Nat) : List (List Nat) :=
  let x : Image := {items := [1,2],generation := 0}
  let passive := i % 2 == 1
  let fault := i / 2 % 2 == 1
  let result := 1 + fault.toNat
  let sessions := 1 + passive.toNat
  let ret := save x 3 fault
  let wait := if i >= 4 then {ret with raw := [1,2,4]} else ret
  let d : Recovery.Disk := {session := Session.initial (Session.fixture 27),
                            transcript := ⟨0,{},0⟩,pending := false}
  let out := DirtyRefresh.check d wait.staged.isSome false {}
  let gate := if passive then 3 else if out == .current then 1 else 2
  let next := if gate == 1 then wait else load wait
  let done := prepare next
  let first := load done
  [row i 0 0 0 1 (clean x),row i 1 0 result 1 ret,row i 2 gate result sessions next,
   row i 3 gate result sessions done,row i 4 gate result (sessions+1) first,
   row i 5 gate result (sessions+2) (load first)]

end Coder.System.CheckpointGate

@[coder_level 3] def Coder.checkpointRefresh := (List.range 8).flatMap System.CheckpointGate.rows
