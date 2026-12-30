import Coder.System.EditorConnection

/-! Connection-wide ID ownership and per-chat paid jobs. RPC IDs may be
reused after release; the serial indexes the worker generation, not the ID. -/
namespace Coder.System.EditorConnection
open EditorSlot

@[coder_level 1] inductive Operation where
  | prompt (r : Request)
  | debit (owner seq : Nat) (receipt : Session.Receipt)
  | release (owner seq : Nat)

@[coder_level 1] inductive Verdict where
  | prompt (result : Result)
  | posted | released | refused
  deriving DecidableEq

variable {n : Nat}

@[coder_level 2] structure Input (n : Nat) where
  target : Fin n
  op : Operation

@[coder_level 3] def process (cap : Option Nat) (s : Pool n) (e : Input n) : Verdict × Pool n :=
  let i := e.target
  match e.op with
  | .prompt r => (.prompt (guard cap s i r),offer cap s i r)
  | .debit owner seq c => if owner ≠ i.val then (.refused,s) else match post (s i) seq c with
    | none => (.refused,s)
    | some t => (.posted,replace s i t)
  | .release owner seq => if owner ≠ i.val then (.refused,s) else match done (s i) seq with
    | none => (.refused,s)
    | some t => (.released,replace s i t)

@[coder_level 3] def next (cap : Option Nat) (s : Pool n) (e : Input n) := (process cap s e).2

@[coder_level 3] def permits (cap : Option Nat) (s : Pool n) (e : Input n) (v : Verdict) : Prop :=
  let i := e.target
  match e.op,v with
  | .prompt r,.prompt .start =>
    (∀ j, occupied (s j) ≠ some r.rpc) ∧ (s i).job = none ∧
      ∀ limit ∈ cap, ∃ amount ∈ spent (s i), amount < limit
  | .prompt r,.prompt reason => guard cap s i r = reason ∧ next cap s e = s
  | .debit owner seq _,.posted => owner = i.val ∧ ∃ j, (s i).job = some j ∧ j.serial = seq ∧ j.posted = false
  | .release owner seq,.released => owner = i.val ∧ ∃ j, (s i).job = some j ∧ j.serial = seq ∧ j.posted = true
  | .debit owner seq c,.refused => (owner ≠ i.val ∨ post (s i) seq c = none) ∧ next cap s e = s
  | .release owner seq,.refused => (owner ≠ i.val ∨ done (s i) seq = none) ∧ next cap s e = s
  | _,_ => False

variable {s : Pool n} {cap : Option Nat}

@[coder_level 3] theorem frame (cap : Option Nat) (s : Pool n) (e : Input n) {j : Fin n}
    (other : j ≠ e.target) : next cap s e j = s j := by
  rcases e with ⟨i,op⟩
  change j ≠ i at other
  cases op <;> simp only [next,process,offer] <;> (repeat' first | split) <;> simp [replace,other]

@[coder_level 3] theorem step (ok : Joined s) (e : Input n) (cap : Option Nat) :
    permits cap s e (process cap s e).1 ∧ Joined (next cap s e) := by
  rcases e with ⟨i,op⟩
  cases op with
  | prompt r =>
    refine ⟨?_,(preserve ok i cap r).1⟩
    cases h : guard cap s i r with
    | start => simpa [permits,process,h] using (start_iff.mp h)
    | _ => simp [permits,next,process,offer,h]
  | debit owner seq c =>
    by_cases sameOwner : owner = i.val
    case neg => simp [permits,next,process,sameOwner,ok]
    subst owner
    cases h : post (s i) seq c with
    | none => simp [permits,next,process,h,ok]
    | some t =>
      obtain ⟨valid,same,_⟩ := EditorSlot.posted (ok.1 i) h
      simp only [next,process,ne_eq,not_true_eq_false,ite_false,h,permits,true_and]
      constructor
      · cases a : (s i).job with
        | none => simp [post,a] at h
        | some j => simp [post,a] at h; exact ⟨j,rfl,h.1⟩
      · refine install ok valid ?_
        intro j id ne x y; rw [same] at x; exact ne (ok.2 _ _ _ y x)
  | release owner seq =>
    by_cases sameOwner : owner = i.val
    case neg => simp [permits,next,process,sameOwner,ok]
    subst owner
    cases h : done (s i) seq with
    | none => simp [permits,next,process,h,ok]
    | some t =>
      obtain ⟨valid,idle,_⟩ := finished (ok.1 i) h
      simp only [next,process,ne_eq,not_true_eq_false,ite_false,h,permits,true_and]
      constructor
      · cases a : (s i).job with
        | none => simp [done,a] at h
        | some j => simp [done,a] at h; exact ⟨j,rfl,h.1⟩
      · exact install ok valid (by simp [occupied,idle])

@[coder_level 3] def machine (n : Nat) (cap : Option Nat) : Machine (Pool n) (Input n × Verdict) where
  init s := s = fun _ => {}
  valid := Joined
  permitted s e := permits cap s e.1 e.2
  step s e t := e.2 = (process cap s e.1).1 ∧ t = next cap s e.1

@[coder_level 3] theorem safe (n : Nat) (cap : Option Nat) : Safe (machine n cap) := by
  constructor
  · intro s h; change s = fun _ => {} at h; subst s; exact initial n
  · rintro s ⟨e,v⟩ t ok hit
    change v = (process cap s e).1 ∧ t = next cap s e at hit
    obtain ⟨rfl,rfl⟩ := hit
    exact step ok e cap

@[coder_level 3] theorem history (cap : Option Nat) (xs : List (Input n)) :
    Reachable (machine n cap) (xs.foldl (next cap) (fun _ => {})) := by
  suffices ∀ s, Reachable (machine n cap) s → Reachable (machine n cap) (xs.foldl (next cap) s) from
    this _ (.start rfl)
  induction xs with
  | nil => exact fun _ h => h
  | cons e es ih =>
    intro s h
    exact ih _ (.next (e := (e,(process cap s e).1)) h ⟨rfl,rfl⟩)

end Coder.System.EditorConnection
