import Coder.System.PeerPrefix

/-! A pool stores the last local choice per alias, not process liveness.
Only the terminal driver knows when a process exits. Forgetting that input
would permit refreshing the already closed seed with its initial grant. -/
namespace Coder.System.Authority.PeerReplay.Lifetime
open PeerSessions

@[coder_level 1] structure Input where
  request : Request
  exitAfter : Bool

@[coder_level 1] abbrev Live := Nat → Bool

@[coder_level 2] def after (live : Live) (e : Input) : Live :=
  fun p => if p = e.request.alias then !e.exitAfter else live p

@[coder_level 3] def take (s : Book) (live : Live) : List Input → List Input
  | [] => []
  | e :: es =>
    if live e.request.alias == e.request.opening.isNone && admissible s e.request then
      e :: take (record s e.request) (after live e) es
    else []

@[coder_level 3] theorem agrees (s : Book) (live : Live) (es : List Input) :
    let xs := (take s live es).map Input.request
    accepted s xs = xs ∧ (rows s xs).length = xs.length := by
  suffices h : accepted s ((take s live es).map Input.request) = (take s live es).map Input.request from
    ⟨h,(accepted_rows s _).2.1.trans (congrArg List.length h)⟩
  induction es generalizing s live with
  | nil => rfl
  | cons e es ih =>
    simp only [take]
    split
    · rename_i gate
      simp only [List.map_cons,accepted,(Bool.and_eq_true_iff.mp gate).2,ite_true,ih]
    · rfl

@[coder_level 2] theorem closed (live : Live) (e : Input) (p : Nat)
    (gone : live p = false) (other : e.request.alias ≠ p) : after live e p = false := by
  simp [after,Ne.symm other,gone]

-- Locate a genuine opening, not simply some saved or cached shell bit.
@[coder_level 3] theorem earlier (s : Book) (live : Live) (es : List Input) (p : Nat)
    (yes : ((take s live es).foldl after live) p = true) :
    live p = true ∨ ∃ e ∈ take s live es, e.request.alias = p ∧
      e.request.opening.isSome = true ∧ e.exitAfter = false := by
  induction es generalizing s live with
  | nil => exact .inl yes
  | cons e es ih =>
    simp only [take] at yes ⊢
    split at yes
    · rename_i gate
      simp only [gate,ite_true]
      rcases ih (record s e.request) (after live e) yes with h | ⟨k,mem,ok⟩
      · by_cases was : live p = true
        · exact .inl was
        have eq : e.request.alias = p := by
          apply Classical.byContradiction; intro other
          rw [closed live e p (Bool.eq_false_iff.mpr was) other] at h; contradiction
        have check := beq_iff_eq.mp (Bool.and_eq_true_iff.mp gate).1
        rw [eq,Bool.eq_false_iff.mpr was] at check
        exact .inr ⟨e,List.mem_cons_self,eq,by cases x : e.request.opening <;> simp [x] at check ⊢,
          by simpa [after,eq] using h⟩
      · exact .inr ⟨k,List.mem_cons_of_mem _ mem,ok⟩
    · rename_i no; simp only [no]; exact .inl yes

@[coder_level 1] def schedule : List Input :=
  [⟨⟨1,some .allow⟩,true⟩,⟨⟨2,some .inheritGrant⟩,false⟩,⟨⟨3,some .revoke⟩,true⟩,
   ⟨⟨2,none⟩,true⟩,⟨⟨4,some .inheritGrant⟩,true⟩]

@[coder_level 4] theorem witness :
    let reuse : Input := ⟨⟨1,none⟩,false⟩
    let extra := script ++ [reuse.request]
    accepted start extra = extra ∧ ((rows start extra)[5]?.bind (fun r => r[3]?)) = some 1 ∧
    take start (fun _ => false) (schedule ++ [reuse]) = schedule ∧
    (take start (fun _ => false) schedule).map Input.request = script := ⟨rfl,rfl,rfl,rfl⟩

end Coder.System.Authority.PeerReplay.Lifetime
