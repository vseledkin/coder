import Coder.System.OwnerMachine

/-! Accepted answers and local postings are distinct observations. The
trace reads each action at its own pre-state. Invalid proposals remain in
the trace; a successful branch inherits the prefix without replaying it. -/
namespace Coder.System.OwnerTrail
open Ownership

@[coder_level 1] def debt (s : State) : List Answer :=
  match s.outstanding.map Open.channel with
  | some (.due r) => [r]
  | _ => []

@[coder_level 2] def paid : Action → List Answer
  | .response _ (.paid r) => [r]
  | _ => []

@[coder_level 2] def booked (s : State) : Action → List Answer
  | .settle => debt s
  | _ => []

@[coder_level 3] theorem step {s t : State} (ok : Coherent s) {a : Action}
    (h : attempt s a = some t) :
    t.journal = s.journal ++ booked s a ∧ debt s ++ paid a = booked s a ++ debt t := by
  cases a with
  | edit i =>
    simp only [attempt,Option.some.injEq] at h; subst t
    simp [booked,paid,command,debt]
  | rotate policy =>
    simp only [attempt,Option.some.injEq] at h; subst t
    simp [booked,paid,change,debt]
  | reserve cap q =>
    obtain ⟨_,idle,_,_,out,j,_⟩ := issued ok h
    simp [booked,paid,debt,idle,out,j]
  | send x =>
    obtain ⟨p,e,c,_,_,rfl⟩ := launched h
    simp [booked,paid,debt,e,c]
  | response x outcome =>
    obtain ⟨p,q,e,c,u,rfl⟩ := observed h
    cases outcome <;> simp [update] at u
    · subst q; simp [booked,paid,debt,e,c]
    · subst q; simp [booked,paid,debt,e,c]
    · obtain ⟨_,rfl⟩ := u; simp [booked,paid,debt,e,c]
  | settle =>
    obtain ⟨_,idle,_,p,r,e,c,_,_,j,_⟩ := posted ok h
    simp [booked,paid,debt,idle,e,c,j]
  | branch b g =>
    obtain ⟨_,_,idle,none,_,_,j,_⟩ := child ok h
    simp [booked,paid,debt,idle,none,j]

@[coder_level 3] def collect {α : Type} (f : State → Action → List α) (s : State) : List Action → List α
  | [] => []
  | a :: rest => (if (attempt s a).isSome then f s a else []) ++ collect f (Ownership.next s a) rest

@[coder_level 3] theorem history {s : State} (ok : Coherent s) (xs : List Action) :
    let t := xs.foldl Ownership.next s
    Coherent t ∧ t.journal = s.journal ++ collect booked s xs ∧
      debt s ++ collect (fun _ => paid) s xs = collect booked s xs ++ debt t := by
  induction xs generalizing s with
  | nil => simp [collect,ok]
  | cons a xs ih =>
    cases h : attempt s a with
    | none => simpa [collect,Ownership.next,h] using ih ok
    | some u =>
      obtain ⟨co,book,balance⟩ := ih (accepted ok h).2
      obtain ⟨j,d⟩ := step ok h
      simp only [List.foldl_cons,collect,Ownership.next,h,Option.isSome_some,ite_true,Option.getD_some]
      refine ⟨co,by rw [book,j,List.append_assoc],?_⟩
      rw [← List.append_assoc,d,List.append_assoc,balance,List.append_assoc]

@[coder_level 3] theorem unique {s : State} (ok : Coherent s) :
    ((s.journal ++ debt s).map Answer.stamp).Nodup := by
  cases e : s.outstanding with
  | none => simpa [debt,e] using ok.2.2.1
  | some p =>
    have cur := (linked ok e).2.2.2.2.2
    cases c : p.channel <;> rw [c] at cur
    all_goals first | simpa [debt,e,c] using ok.2.2.1 | simpa [debt,e,c,List.nodup_append,ok.2.2.1] using cur.2

@[coder_level 3] theorem ordered (sel : Selection) (xs : List Action) :
    let s := initial sel
    let t := xs.foldl Ownership.next s
    let receipts := collect (fun _ => paid) s xs
    receipts = t.journal ++ debt t ∧ (receipts.map Answer.stamp).Nodup ∧
    t.journal = collect booked s xs ∧ t.goal.meter.bill = bills (collect booked s xs) := by
  intro s t receipts
  obtain ⟨co,j,d⟩ := history (start sel) xs
  have eq : t.journal = collect booked s xs := j
  have split : receipts = t.journal ++ debt t := by rw [eq]; exact d
  exact ⟨split,split.symm ▸ unique co,eq,co.2.1.trans (congrArg bills eq)⟩

end Coder.System.OwnerTrail
