import Coder.System.SplitLogin

/-! Trace a selectable account to its last publication, even if the subject
stayed the same across it. This does not establish continuity of token values.
The issuer and registration assumptions are those of SplitLogin. -/
namespace Coder.System.SubjectTrail
open KeyHistory SplitLogin

@[coder_level 2] def writes (s : World) (e : Action) : Bool :=
  match (step s e).1 with
  | .published _ => true
  | _ => false

@[coder_level 2, coder_invariant] def Live (s : World) (id : Nat) : List Action → Prop
  | [] => select s.store = some id
  | e :: xs => select s.store = some id ∧ writes s e = false ∧ Live (step s e).2 id xs

@[coder_level 2] theorem first {s id xs} (h : Live s id xs) : select s.store = some id := by
  cases xs with
  | nil => exact h
  | cons => exact h.1

@[coder_level 2] theorem last {s id xs} (h : Live s id xs) : select (run s xs).store = some id := by
  induction xs generalizing s with
  | nil => exact h
  | cons _ _ ih => exact ih h.2.2

@[coder_level 2] theorem boundary (s : World) (e : Action) (id : Nat)
    (hit : select (step s e).2.store = some id) :
    (select s.store = some id ∧ writes s e = false) ∨
    ∃ i a, e = .finish i a ∧ (step s e).1 = .published true ∧ a.subject = id := by
  cases w : writes s e with
  | false =>
    refine .inl ⟨?_,rfl⟩
    apply Classical.byContradiction; intro off
    obtain ⟨_,_,_,yes,_⟩ := gain e id off hit
    simp [writes,yes] at w
  | true =>
    right
    obtain ⟨p,eq⟩ : ∃ p, (step s e).1 = .published p := by
      cases h : (step s e).1 <;> simp_all [writes]
    cases e with
    | logout | renew => contradiction
    | begin => simp only [step] at eq; split at eq <;> contradiction
    | finish i a =>
      have h := (frame eq).2.2.2.2.1.symm.trans hit
      cases p with
      | false => contradiction
      | true => exact ⟨i,a,rfl,eq,Option.some.inj h⟩

@[coder_level 2] theorem suffix (s : World) (xs : List Action) (id : Nat)
    (hit : select (run s xs).store = some id) :
    Live s id xs ∨ ∃ pre i a post, xs = pre ++ .finish i a :: post ∧
      (step (run s pre) (.finish i a)).1 = .published true ∧ a.subject = id ∧
      Live (step (run s pre) (.finish i a)).2 id post := by
  induction xs generalizing s with
  | nil => exact .inl hit
  | cons e xs ih =>
    rcases ih (step s e).2 hit with old | ⟨pre,i,a,post,cut,yes,subj,live⟩
    · rcases boundary s e id (first old) with ⟨prior,no⟩ | ⟨i,a,rfl,yes,subj⟩
      · exact .inl ⟨prior,no,old⟩
      · exact .inr ⟨[],i,a,xs,rfl,yes,subj,old⟩
    · exact .inr ⟨e::pre,i,a,post,by rw [cut]; rfl,yes,subj,live⟩

@[coder_level 2] def Authorized (initial : Store) (xs : List Action) (id : Nat) : Prop :=
  ∃ pre mid post i, ∃ b : Snapshot, ∃ a,
    xs = pre ++ .begin i b.replace :: (mid ++ .finish i a :: post) ∧
    let start := run (init initial) pre
    let before := run (init initial) (pre ++ .begin i b.replace :: mid)
    let finish := step before (.finish i a)
    start.slot i = .fresh ∧ b.active = start.store.active ∧
    a.attempt = i ∧ a.subject = id ∧ a.plan = true ∧ accepted start.store (sign b a) = true ∧
    Waiting (step start (.begin i b.replace)).2 i b mid ∧
    finish.1 = .published true ∧ Live finish.2 id post

@[coder_level 3] theorem lineage (initial : Store) (xs : List Action) (id : Nat)
    (hit : select (run (init initial) xs).store = some id) :
    Live (init initial) id xs ∨ Authorized initial xs id := by
  rcases suffix (init initial) xs id hit with live | ⟨past,i,a,post,cut,yes,subj,live⟩
  · exact .inl live
  obtain ⟨right,on,pre,mid,b,rfl,fresh,active,ok,waiting⟩ := provenance initial past yes
  exact .inr ⟨pre,mid,post,i,b,a,by simpa using cut,fresh,active,right,subj,on,ok,waiting,yes,live⟩

end Coder.System.SubjectTrail
