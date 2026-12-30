import Coder.System.PartReplay

/-! Three available turns, with a single multipart compaction before the
first request. Two ordinary replies each save a reminder. All admitted
requests succeed and post, and no new input, usage or authority veto
intervenes. The third Begin is still subject to independent visit fuel. -/
namespace Coder.System.LastSlot
open Session VisitBridge Activation PartFuel

@[coder_level 1] def paid (p : Nat) :=
  let q := queue p
  pre p ++ leaves (root (q-7) "ask" "returned" :: after (q-6) false ++ closeView (q-1) true) ++
    prepare (q+1) false ++ leaves (root (q+12) "ask" "returned" :: after (q+13) false ++ closeView (q+18) true)

@[coder_level 1] def third (p : Nat) :=
  let n := queue p + 20
  prepare n false ++ leaves (root (n+11) "ask" "returned" :: after (n+12) false ++ closeView (n+17) false)

@[coder_level 1] def saved (p : Nat) := (paid p).flatMap Block.items
@[coder_level 1] def run (p n : Nat) := admit (paid p ++ third p) n

@[coder_level 2] theorem layout (p : Nat) :
    (saved p).length = queue p + 19 ∧
    (saved p).getLast? = some (root (queue p+19) "queue" "delivered") ∧
    asks (saved p) = [queue p-7,queue p+12] ∧
    settled (saved p) = (List.range p).map (fun j => 14+5*j) := by
  have eq : saved p = (pre p).flatMap Block.items ++
      root (queue p-7) "ask" "returned" :: (gap p ++
      root (queue p+12) "ask" "returned" :: (after (queue p+13) false ++ closeView (queue p+18) true)) := by
    simp only [saved,paid,List.flatMap_append,List.append_assoc]; rfl
  rw [eq]
  refine ⟨?_,?_,?_,?_⟩
  · rw [List.length_append,pre_size]
    change 17 + 5*p + 27 = _; unfold queue; omega
  · rw [List.getLast?_append]; rfl
  · rw [VisitBridge.append,pre_quiet]; rfl
  · unfold settled
    rw [List.filter_append,List.map_append]
    have h := pre_stamps p
    unfold settled at h
    simp [h,gap,after,closeView,prepare,before,leaves,Block.items,child,root]

-- The next control site has an address in the prospective plan, not in
-- the admitted trace. One extra visit permits Begin but not a third ask.
@[coder_level 2] theorem cut (p : Nat) :
    let n := queue p + 19
    let turn := root (n+1) "turn" "ready"
    run p n = saved p ∧ VisitFuel.denied n 0 ((paid p ++ third p).flatMap Block.items) = some turn ∧
    run p (n+1) = saved p ++ [turn] ∧ asks (run p (n+1)) = asks (run p n) := by
  intro n turn
  have len : ((paid p).flatMap Block.items).length = n := (layout p).1
  have shape : ∃ rest, third p = (⟨turn,[]⟩ : Block) :: rest := ⟨_,rfl⟩
  obtain ⟨rest,eq⟩ := shape
  have now : run p n = saved p := by
    rw [run,eq,← len,← Nat.add_zero ((paid p).flatMap Block.items).length,boundary,zero,List.append_nil]; rfl
  have more : run p (n+1) = saved p ++ [turn] := by
    rw [run,eq,← len,boundary,admit]
    change saved p ++ ([turn] ++ admit rest 0) = _
    rw [zero,List.append_nil]
  refine ⟨now,?_,more,?_⟩
  · rw [eq,List.flatMap_append,List.flatMap_cons]
    exact VisitFuel.first_denied (xs := (paid p).flatMap Block.items) (by omega) _
  · rw [now,more,VisitBridge.append]; exact List.append_nil _

@[coder_level 3] theorem preserved (p : Nat) (seed : Accounting.Ledger) (reply : Nat → Receipt) :
    let n := queue p + 19
    let posts := fun xs => (settled xs ++ asks xs).map reply
    let rs := posts (run p n)
    let b := ledger seed rs
    rs = posts (run p (n+1)) ∧ b.calls = seed.calls + p + 2 ∧
    (b.complete → units rs + b.cached + seed.input + seed.output = b.input + b.output + seed.cached) := by
  intro n posts rs b
  obtain ⟨now,_,more,same⟩ := cut p
  refine ⟨?_,(offset seed rs).1.trans ?_,(offset seed rs).2⟩
  · unfold rs posts n
    rw [same,more,now]
    unfold settled
    rw [List.filter_append,List.map_append]; simp [child,root]
  · obtain ⟨_,_,main,summary⟩ := layout p
    simp only [rs,posts,n,now,main,summary,List.length_map,List.length_append,List.length_range,
      List.length_cons,List.length_nil]; omega

end Coder.System.LastSlot
