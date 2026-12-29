import Coder.System.EditorBarrier

/-! Worker reports are attributed to the job's chat and serial. The channel
supplying this attribution is trusted, not inferred from token counts. -/
namespace Coder.System.EditorConnection
open EditorSlot
variable {n : Nat} {s : Pool n} {cap : Option Nat}

@[coder_level 3] theorem uniqueVerdict (ok : Joined s) (e : Input n) (v : Verdict) :
    permits cap s e v ↔ v = (process cap s e).1 := by
  refine ⟨?_,fun h => h.symm ▸ (step ok e cap).1⟩
  rcases e with ⟨i,op⟩
  cases op with
  | prompt r =>
    cases v with
    | prompt result =>
      cases result with
      | start => intro h; exact congrArg Verdict.prompt (start_iff.mpr h).symm
      | _ => intro h; exact congrArg Verdict.prompt h.1.symm
    | _ => simp [permits]
  | debit owner seq c =>
    cases v with
    | posted =>
      rintro ⟨eq,j,atJob,serial,unpaid⟩
      simp [process,post,eq,atJob,serial,unpaid]
    | refused =>
      rintro ⟨bad|bad,_⟩ <;> simp [process,bad]
    | _ => simp [permits]
  | release owner seq =>
    cases v with
    | released =>
      rintro ⟨eq,j,atJob,serial,paid⟩
      simp [process,done,eq,atJob,serial,paid]
    | refused =>
      rintro ⟨bad|bad,_⟩ <;> simp [process,bad]
    | _ => simp [permits]

@[coder_level 3] theorem foreign (cap : Option Nat) (s : Pool n) (i j : Fin n) (diff : i ≠ j)
    (serial : Nat) (receipt : Session.Receipt) :
    process cap s ⟨i,.debit j.val serial receipt⟩ = (.refused,s) ∧
    process cap s ⟨i,.release j.val serial⟩ = (.refused,s) := by
  have h : j.val ≠ i.val := fun eq => diff (Fin.ext eq.symm)
  simp [process,h]

-- Other workers do not inspect the global ID table. A prompt does; this
-- lemma intentionally excludes it, even when the target chats differ.
@[coder_level 1] def worker : Operation → Prop
  | .prompt _ => False
  | _ => True

@[coder_level 3] theorem localStep (cap : Option Nat) (s t : Pool n) (e : Input n)
    (w : worker e.op) (agree : s e.target = t e.target) :
    (process cap s e).1 = (process cap t e).1 ∧ next cap s e e.target = next cap t e e.target := by
  rcases e with ⟨i,op⟩
  change s i = t i at agree
  cases op <;> simp only [worker] at w
  all_goals simp only [next,process,agree] <;> (repeat' first | split) <;> simp [agree,replace]

@[coder_level 3] theorem commute (cap : Option Nat) (s : Pool n) (a b : Input n)
    (wa : worker a.op) (wb : worker b.op) (diff : a.target ≠ b.target) :
    (process cap (next cap s a) b).1 = (process cap s b).1 ∧
    (process cap (next cap s b) a).1 = (process cap s a).1 ∧
    next cap (next cap s a) b = next cap (next cap s b) a := by
  obtain ⟨vb,bb⟩ := localStep cap _ s b wb (frame cap s a diff.symm)
  obtain ⟨va,aa⟩ := localStep cap _ s a wa (frame cap s b diff)
  refine ⟨vb,va,?_⟩
  funext j
  by_cases x : j = a.target
  · subst j; rw [frame _ _ b diff,aa]
  by_cases y : j = b.target
  · subst j; rw [frame _ _ a diff.symm,bb]
  rw [frame _ _ b y,frame _ _ a x,frame _ _ a x,frame _ _ b y]

@[coder_level 3] theorem below {n : Nat} {s : Pool n} {limit : Option Nat} (h : Reachable (machine n limit) s)
    (i : Fin n) {j : Job} (active : (s i).job = some j) (unpaid : j.posted = false) :
    Spending.policy limit (spent (s i)) = .allow := by
  induction h with
  | @start root init =>
    change root = (fun _ => {}) at init
    rw [init] at active
    contradiction
  | @next a ev b _ edge ih =>
    rcases ev with ⟨⟨k,op⟩,v⟩
    change v = _ ∧ b = next limit a ⟨k,op⟩ at edge
    rw [edge.2] at active ⊢
    by_cases eq : i = k
    · subst k
      cases op with
      | prompt r =>
        by_cases go : guard limit a i r = .start
        · have allowed := (Spending.allowed_iff _ _).mpr (start_iff.mp go).2.2
          simpa [next,process,offer,go,replace,beginJob,spent] using allowed
        · have stay : next limit a ⟨i,.prompt r⟩ = a := denied go
          rw [stay] at active ⊢
          exact ih active
      | debit owner seq c =>
        by_cases matchOwner : owner = i.val
        case neg => simp [next,process,matchOwner] at active ⊢; exact ih active
        subst owner
        cases hit : post (a i) seq c with
        | none => simp [next,process,hit] at active ⊢; exact ih active
        | some t =>
          simp [next,process,hit,replace] at active
          cases live : (a i).job with
          | none => simp [post,live] at hit
          | some p =>
            simp [post,live] at hit
            obtain ⟨_,rfl⟩ := hit
            cases active; contradiction
      | release owner seq =>
        by_cases matchOwner : owner = i.val
        case neg => simp [next,process,matchOwner] at active ⊢; exact ih active
        subst owner
        cases hit : done (a i) seq with
        | none => simp [next,process,hit] at active ⊢; exact ih active
        | some t =>
          have ok : Joined a := (safe n limit).reachable (by assumption)
          have idle := (finished (ok.1 i) hit).2.1
          simp [next,process,hit,replace,idle] at active
    · have stay := frame limit a ⟨k,op⟩ (j := i) eq
      rw [stay] at active ⊢
      exact ih active

end Coder.System.EditorConnection
