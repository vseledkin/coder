import Coder.System.EditorCycle

/-! The list ends at the first denied replacement. Success is measured at
reaped cuts only. Reusing a released RPC id is not reusing a broker pin. -/
namespace Coder.System.EditorCycle
open EditorSlot SigilEditorRenewal

@[coder_level 1] structure Attempt where
  rpc : Nat
  cap : Option Nat
  samples : Samples

@[coder_level 3] def run (l : Lease) (rs : List Attempt) : Option Cut :=
  rs.foldl (fun prev r => prev.bind fun s => advance l s r.cap r.rpc r.samples) (initialCut l)

@[coder_level 3] theorem append (l : Lease) (rs : List Attempt) (r : Attempt) :
    run l (rs ++ [r]) = (run l rs).bind fun s => advance l s r.cap r.rpc r.samples := by
  simp [run,List.foldl_append]

variable {l : Lease} {rs : List Attempt} {s : Cut}

@[coder_level 3] theorem acceptedRounds (hit : run l rs = some s) :
    Related l (rs.map Attempt.samples) s ∧ rs.map Attempt.samples = honest l rs.length ∧
    (∀ r ∈ rs, r.cap = none) ∧ s.slot.completed = rs.map (fun r => ⟨r.rpc,30⟩) ∧
    s.slot.calls = (List.range rs.length).map (fun n => SigilProvider.usage (3 + n)) := by
  rw [← List.reverse_reverse rs] at hit ⊢
  generalize rs.reverse = ys at hit ⊢
  induction ys generalizing s with
  | nil =>
    have h : initialCut l = some s := hit
    refine ⟨openedCut h,rfl,by simp,?_⟩
    cases e : start l (some l.original) <;> simp [initialCut,e] at h
    subst s; exact ⟨rfl,rfl⟩
  | cons r ys ih =>
    rw [List.reverse_cons] at hit ⊢
    rw [append] at hit
    cases e : run l ys.reverse with
    | none => simp [e] at hit
    | some prior =>
      simp only [e,Option.bind] at hit
      obtain ⟨rel,pins,caps,ids,calls⟩ := ih e
      obtain ⟨keep,more,paid,_⟩ := joint rel hit
      obtain ⟨cap,pin⟩ := (cycle rel _ _ _).mp (Option.isSome_iff_exists.mpr ⟨s,hit⟩)
      simp only [List.map_append,List.map_singleton,List.length_append,List.length_singleton]
      refine ⟨keep,?_,?_,by rw [more,ids],?_⟩
      · rw [honest,pins,pin,List.length_map]
      · intro a mem
        rcases List.mem_append.mp mem with old | last
        · exact caps a old
        · rw [List.mem_singleton.mp last]; exact cap
      · rw [paid,calls,List.length_map,List.range_succ,List.map_append,List.map_singleton]

@[coder_level 3] theorem permission (hit : run l rs = some s) (r : Attempt) :
    (run l (rs ++ [r])).isSome ↔ r.cap = none ∧ r.samples = sampleAt l rs.length := by
  simp only [append,hit,Option.bind]; simpa only [List.length_map] using
    cycle (acceptedRounds hit).1 r.cap r.rpc r.samples

@[coder_level 3] theorem costFirst (hit : run l rs = some s) (rpc limit : Nat) :
    let a := sampleAt l rs.length
    authority l s.editor a = .workspace ∧ ¬mayRotate l s (some limit) rpc a ∧
    run l (rs ++ [⟨rpc,some limit,a⟩]) = none ∧ broker l s.editor = none ∧
    spent s.slot = none ∧ s.slot.bill.calls = 3 + rs.length := by
  obtain ⟨rel,_⟩ := acceptedRounds hit
  obtain ⟨t,ok,cut⟩ := rel.1
  obtain ⟨missing,num,out⟩ := unpriced rel
  rw [List.length_map] at num
  refine ⟨?_,?_,?_,out,missing,num⟩
  · rw [cut,(extend ok _).2.2.1,List.length_map]
  · simp [gate rel]
  · apply Classical.byContradiction; intro h
    have := (permission hit ⟨rpc,some limit,sampleAt l rs.length⟩).mp (Option.isSome_iff_ne_none.mpr h)
    cases this.1

@[coder_level 2] def repeatId (l : Lease) (rpc n : Nat) :=
  (List.range n).map fun k => Attempt.mk rpc none (sampleAt l k)

@[coder_level 4] theorem positive (rpc n : Nat) :
    ∃ s, run Controls.lease (repeatId Controls.lease rpc n) = some s := by
  induction n with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    obtain ⟨s,h⟩ := ih
    apply Option.isSome_iff_exists.mp
    rw [repeatId,List.range_succ,List.map_append,List.map_singleton]
    apply (permission h ⟨rpc,none,sampleAt Controls.lease n⟩).mpr
    exact ⟨rfl,by simp [repeatId]⟩

end Coder.System.EditorCycle
