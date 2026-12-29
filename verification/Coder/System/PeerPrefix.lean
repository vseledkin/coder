import Coder.System.PeerTrace

/-! A raw accounting fold is not evidence that an input was admitted. Stop
at the first missing alias or failed policy sample, retaining prior rows. -/
namespace Coder.System.Authority.PeerReplay
open PeerSessions

@[coder_level 3] def accepted (s : Book) : List Request → List Request
  | [] => []
  | r :: rs => if admissible s r then r :: accepted (record s r) rs else []

@[coder_level 3] def Legal (s : Book) : List Request → Prop
  | [] => True
  | r :: rs => admissible s r = true ∧ Legal (record s r) rs

@[coder_level 3] theorem accepted_rows (s : Book) (rs : List Request) :
    let done := accepted s rs
    Legal s done ∧ (rows s rs).length = done.length ∧ rows s rs = rows s done ∧
      ∃ rest, rs = done ++ rest ∧
        ∀ r tail, rest = r :: tail → admissible (done.foldl record s) r = false := by
  induction rs generalizing s with
  | nil => exact ⟨trivial,rfl,rfl,[],rfl,by simp⟩
  | cons r rs ih =>
    cases h : admissible s r with
    | false =>
      simp only [accepted,h,Bool.false_eq_true,ite_false,rows,Legal]
      exact ⟨trivial,rfl,trivial,r :: rs,rfl,by simp [h]⟩
    | true =>
      obtain ⟨ok,count,eq,rest,split,blocked⟩ := ih (record s r)
      simp only [accepted,h,ite_true,rows,Legal]
      exact ⟨⟨trivial,ok⟩,by simp [count],by rw [eq],rest,congrArg (List.cons r) split,blocked⟩

@[coder_level 3] theorem reconciled (rs : List Request) :
    let done := accepted start rs
    let t := done.foldl record start
    Consistent t done ∧ t.bill.calls = (rows start rs).length ∧
    ∀ pre r tail, done = pre ++ r :: tail →
      let before := pre.foldl record start
      admissible before r = true ∧
      (r.opening = none → (before.chats.live r.alias).isSome = true) ∧
      ((policy (context before r) (view before r)).any Prod.snd = true →
        ∃ e ∈ pre ++ [r], Allowed e) := by
  intro done t
  have ok := history done
  refine ⟨ok,ok.2.2.2.2.2.2.2.2.trans (accepted_rows start rs).2.1.symm,?_⟩
  intro pre r tail eq before
  have legal := (accepted_rows start rs).1
  change Legal start done at legal
  rw [eq] at legal
  have hit : admissible before r = true := by
    suffices aux : ∀ s, Legal s (pre ++ r :: tail) → admissible (pre.foldl record s) r = true from
      aux start legal
    clear eq legal
    induction pre with
    | nil => exact fun _ h => h.1
    | cons x xs ih => exact fun s h => ih (record s x) h.2
  exact ⟨hit,fun h => by simp [admissible,h] at hit; exact hit.1,
    fun tools => (offer (history pre) r tools).1⟩

@[coder_level 4] theorem orphan :
    let missing : Request := ⟨7,none⟩
    let rest := missing :: script
    (record start missing).bill.calls = 1 ∧ accepted start rest = [] ∧ rows start rest = [] ∧
    accepted start script = script := ⟨rfl,rfl,rfl,rfl⟩

end Coder.System.Authority.PeerReplay
