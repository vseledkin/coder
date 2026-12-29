import Coder.System.SocketJoin

/-! Normalize a late report before presenting a held terminal to the
response-slot machine. `shape` is the whole envelope with usage removed,
including both ID spellings. This normalization always ends in abort;
it cannot offer another continuation or another provisional response. -/
namespace Coder.System.SocketFill
open SocketSlots
open Session (Receipt)

@[coder_level 1] structure Terminal where
  id : Option String
  shape : String
  report : Option Receipt

@[coder_level 2] def merge (old late : Terminal) : Terminal :=
  if old.id.isSome && old.id == late.id && old.shape == late.shape && old.report.isNone then
    {old with report := late.report}
  else old

@[coder_level 2] theorem wrong (old late : Terminal)
    (bad : old.id = none ∨ old.id ≠ late.id ∨ old.shape ≠ late.shape) : merge old late = old := by
  rcases bad with h|h|h <;> simp [merge,h]

@[coder_level 2] theorem immutable (old late : Terminal) (r : Receipt)
    (has : old.report = some r) : merge old late = old := by simp [merge,has]

@[coder_level 2] theorem idempotent (old reply late : Terminal) (r : Receipt)
    (filled : (merge old reply).report = some r) :
    merge (merge old reply) late = merge old reply := immutable _ _ r filled

@[coder_level 3] theorem normalize (id shape : String) (r : Receipt) (s t : State)
    (accepted : step s (.terminal (some id) none) = some t) :
    let out := merge ⟨some id,shape,none⟩ ⟨some id,shape,some r⟩
    ∃ u, step s (.terminal out.id out.report) = some u ∧ u.notes = t.notes ∧
         u.held = true ∧ u.active = t.active ∧ names u.rows = names t.rows ∧
         bills u.rows = bills t.rows ++ [r] := by
  simp only [step] at accepted
  split at accepted
  · rename_i allowed
    cases accepted
    simp at allowed
    simp [merge,step,allowed.1.1,allowed.1.2,allowed.2,names,bills]
  · contradiction

@[coder_level 3] theorem once (a : SocketBatch.Frame) (id shape : String) (r : Receipt)
    (s t : State) (v : Valid s) (later : List SocketBatch.Input)
    (accepted : step s (.terminal (some id) none) = some t) :
    let out := merge ⟨some id,shape,none⟩ ⟨some id,shape,some r⟩
    ∃ u, step s (.terminal out.id out.report) = some u ∧ (names u.rows).Nodup ∧
      u.notes = t.notes ∧
      let inputs := SocketBatch.stream (bills u.rows) ++ .abort :: later
      let after := SocketBatch.settle a SocketBatch.start inputs
      SocketBatch.Posted a after (bills t.rows ++ [r]) ∧
      after.bill.calls = a.bill.calls + ((bills t.rows).length + 1) ∧
      SocketBatch.settle a SocketBatch.start (inputs ++ [.abort]) = after := by
  obtain ⟨u,ok,notes,_,_,_,word⟩ := normalize id shape r s t accepted
  intro out
  refine ⟨u,ok,(preserves v ok).1.1,notes,?_⟩
  dsimp only; rw [word]
  obtain ⟨_,_,_,_,post,_,final⟩ := SocketBatch.abort a (bills t.rows ++ [r]) later
  exact ⟨post,by simpa using post.counts.1,final⟩
end Coder.System.SocketFill
