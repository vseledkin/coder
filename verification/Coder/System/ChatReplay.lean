import Coder.System.ChatPosting

namespace Coder.System.ChatReplay
open ChatAttempts

@[coder_level 1] structure Scenario where
  key : Nat
  limit : Nat
  script : List Barrier

-- Error barriers only. A final success is available under the last
-- saved key, but can be reached only if the guard actually admits it.
@[coder_level 4] def cases : List Scenario :=
  let busy := fun k => Barrier.mk .server k
  let strip := fun k => Barrier.mk .unsupported k
  [⟨1,1,[busy 1]⟩,⟨1,1,[busy 2]⟩,⟨1,1,[strip 1]⟩,⟨1,1,[strip 2]⟩,
   ⟨1,1,[busy 1,strip 1,busy 1]⟩,⟨1,1,[busy 1,strip 1,busy 2]⟩,
   ⟨1,1,[busy 1,strip 2]⟩,⟨2,2,[busy 2,busy 2,strip 2,busy 2,busy 2]⟩,
   ⟨2,2,[busy 2,busy 2,strip 1]⟩,⟨2,2,[busy 2,busy 2,strip 2,busy 2,busy 1]⟩,
   ⟨2,2,[busy 2,busy 1]⟩,⟨2,0,[strip 2]⟩,⟨2,0,[strip 1]⟩]

@[coder_level 4] def trial (c : Scenario) :=
  let last := (c.script.getLast?.map Barrier.after).getD c.key
  run c.limit (start c.limit c.key) (c.script ++ [⟨.success,last⟩])

@[coder_level 4] theorem witnesses :
    cases.map (fun c => keys (trial c).1) =
      [[1,1],[1],[1,1],[1],[1,1,1,1],[1,1,1],[1,1],
       [2,2,2,2,2,2],[2,2,2],[2,2,2,2,2],[2,2],[2,2],[2]] ∧
    cases.map (fun c => usage (trial c).1) = [2,0,2,0,4,0,0,6,0,0,0,2,0] ∧
    cases.map (fun c => retries (trial c).1) = [1,1,0,0,2,2,1,4,2,4,2,0,0] ∧
    ∀ c ∈ cases, Trace c.limit c.key (start c.limit c.key) (trial c).1 (trial c).2 ∧
      (trial c).2.stopped = true := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro c mem
  refine ⟨path ..,?_⟩
  simp only [cases,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

@[coder_level 4] def outcome : Option Post → List Nat
  | none => [0,3,0]
  | some p => match p.barrier.reply with
    | .server => [503,1,503]
    | .unsupported => [400,2,0]
    | .success => [200,4,0]

-- Project the retry status separately from the peer status. A local
-- refusal and a typed options error are both non-retry outcomes here.
@[coder_level 4] theorem status (p : Option Post) :
    (outcome p)[2]? = some (if p.any (fun q => decide (q.barrier.reply = .server)) then 503 else 0) := by
  cases p with
  | none => rfl
  | some q => cases h : q.barrier.reply <;> simp [outcome,h]

@[coder_level 4] def row (caseId : Nat) (xs : List Line) (l : Line) (i : Nat) : List Nat :=
  let seen := (xs.take (i+1)).filterMap Line.peer
  let packet := match l.peer with
    | none => [0,0,0]
    | some p => [seen.length,p.key,p.barrier.after]
  let reply := outcome l.peer
  [caseId,i+1,1] ++ packet ++ reply.take 1 ++ [l.options.toNat] ++ reply.drop 1 ++
    [(keys xs).count 1,(keys xs).count 2,retries xs,1,usage xs,(xs.getLast?.any accepted).toNat]

end Coder.System.ChatReplay

namespace Coder
open System.ChatReplay
@[coder_level 4] def retryIdentity : List (List Nat) :=
  cases.zipIdx.flatMap fun (bs,i) =>
    let xs := (trial bs).1
    xs.zipIdx.map fun (l,j) => row (i+1) xs l j
end Coder
