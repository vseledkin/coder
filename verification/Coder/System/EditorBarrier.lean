import Coder.System.EditorJobs

/-! With a fixed set of healthy sessions and successful preflight, spending
is checked after opening, not at the RPC parser. The job projection omits
that local journal write. Keep it visible separately, including on denial. -/
namespace Coder.System.EditorConnection
open EditorSlot
variable {n : Nat} {s : Pool n} {cap : Option Nat} {i : Fin n}

@[coder_level 2] def reopened (s : Pool n) (e : Input n) : List (Fin n) :=
  match e.op with
  | .prompt r => if (∃ j, occupied (s j) = some r.rpc) ∨ (s e.target).job.isSome then [] else [e.target]
  | _ => []

@[coder_level 3] def opens (cap : Option Nat) (s : Pool n) : List (Input n) → List (Fin n)
  | [] => []
  | e :: xs => reopened s e ++ opens cap (next cap s e) xs

@[coder_level 3] theorem before_cost (cap : Option Nat) (s : Pool n) (i : Fin n) (r : Request) :
    reopened s ⟨i,.prompt r⟩ = match guard cap s i r with
      | .duplicate | .busy => []
      | _ => [i] := by
  by_cases h : ∃ j, occupied (s j) = some r.rpc
  · simp [reopened,guard,h]
  · cases idle : (s i).job <;> cases pay : Spending.policy cap (spent (s i)) <;>
      simp [reopened,guard,h,idle,pay]

@[coder_level 3] theorem stopped_step (idle : (s i).job = none)
    (blocked : Spending.policy cap (spent (s i)) ≠ .allow) (e : Input n) :
    next cap s e i = s i := by
  by_cases h : i = e.target
  · rcases e with ⟨j,op⟩
    change i = j at h; subst j
    cases op with
    | prompt r =>
      have no : guard cap s i r ≠ .start := fun hit =>
        blocked ((Spending.allowed_iff _ _).mpr (start_iff.mp hit).2.2)
      exact congrFun (denied no) i
    | debit owner _ _ => by_cases h : owner = i.val <;> simp [next,process,post,idle,h]
    | release owner _ => by_cases h : owner = i.val <;> simp [next,process,done,idle,h]
  · exact frame cap s e h

@[coder_level 3] theorem stopped (idle : (s i).job = none)
    (blocked : Spending.policy cap (spent (s i)) ≠ .allow) (xs : List (Input n)) :
    xs.foldl (next cap) s i = s i := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    have eq := stopped_step idle blocked e
    exact (ih (s := next cap s e) (by rw [eq,idle]) (by rwa [eq])).trans eq

@[coder_level 3] theorem after_charge (ok : Joined s) {seq : Nat} {c : Session.Receipt}
    {t : Chat} (hit : post (s i) seq c = some t) (limit : Nat)
    (cross : limit ≤ (s i).bill.cost + (s i).bill.extra + max (c.call.charge.getD 0) c.call.quote) :
    Spending.policy (some limit) (spent t) ≠ .allow ∧
    ∀ r, (∀ j, occupied (replace s i t j) ≠ some r.rpc) →
      guard (some limit) (replace s i t) i r = .busy := by
  obtain ⟨_,_,busy,bill,_⟩ := posted (ok.1 _) hit
  constructor
  · intro allow
    obtain ⟨amt,priced,below⟩ := (Spending.allowed_iff _ _).mp allow limit rfl
    have bound := Accounting.quote_floor (s i).bill c.call
    simp only [spent,Accounting.publish,bill,Option.mem_def] at priced
    split at priced <;> cases priced
    exact Nat.not_lt_of_ge (Nat.le_trans cross bound) below
  · intro r free
    have no : ¬ ∃ j, occupied (replace s i t j) = some r.rpc := by
      rintro ⟨j,h⟩; exact free j h
    rw [guard,ite_eq_right no,ite_eq_left (by simpa [replace] using busy)]

end Coder.System.EditorConnection
