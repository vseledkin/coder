import Coder.System.EditorSlot

/-! One fixed set of open ACP chats. A request ID is checked connection-wide;
ledger protection and job ownership are checked on the target alone. -/
namespace Coder.System.EditorConnection
open EditorSlot

@[coder_level 1] abbrev Pool (n : Nat) := Fin n → Chat

@[coder_level 1] inductive Result where
  | duplicate | busy | unknown | reached | start
  deriving DecidableEq

variable {n : Nat}

@[coder_level 2] def guard (cap : Option Nat) (s : Pool n) (i : Fin n) (r : Request) : Result :=
  if ∃ j, occupied (s j) = some r.rpc then .duplicate
  else if (s i).job.isSome then .busy
  else match Spending.policy cap (spent (s i)) with
    | .unknown => .unknown
    | .reached => .reached
    | .allow => .start

@[coder_level 2] def replace (s : Pool n) (i : Fin n) (t : Chat) : Pool n :=
  fun j => if j = i then t else s j

@[coder_level 3] def offer (cap : Option Nat) (s : Pool n) (i : Fin n) (r : Request) : Pool n :=
  if guard cap s i r = .start then replace s i (beginJob (s i) r) else s

@[coder_invariant, coder_level 3] def Joined (s : Pool n) : Prop :=
  (∀ i, Valid (s i)) ∧ ∀ i j id, occupied (s i) = some id → occupied (s j) = some id → i = j

variable {s : Pool n} {i : Fin n} {r : Request} {cap : Option Nat}

@[coder_level 3] theorem initial (n : Nat) : Joined (n := n) (fun _ => {}) :=
  ⟨fun _ => empty, by simp [occupied]⟩

@[coder_level 3] theorem install (ok : Joined s) {t : Chat} (valid : Valid t)
    (fresh : ∀ j id, j ≠ i → occupied t = some id → occupied (s j) ≠ some id) :
    Joined (replace s i t) := by
  constructor
  · intro j; unfold replace; split; exact valid; exact ok.1 _
  · intro j k id a b
    by_cases x : j = i <;> by_cases y : k = i <;> simp [replace,x,y] at a b
    · exact x.trans y.symm
    · exact False.elim (fresh k id y a b)
    · exact False.elim (fresh j id x b a)
    · exact ok.2 j k id a b

@[coder_level 3] theorem start_iff : guard cap s i r = .start ↔
    (∀ j, occupied (s j) ≠ some r.rpc) ∧ (s i).job = none ∧
    ∀ limit ∈ cap, ∃ amount ∈ spent (s i), amount < limit := by
  rw [← Spending.allowed_iff]
  unfold guard
  split
  · rename_i h; obtain ⟨j,h⟩ := h; simp [show ¬ (∀ j, occupied (s j) ≠ some r.rpc) from fun a => a j h]
  · rename_i h
    simp only [not_exists] at h
    cases (s i).job <;> cases Spending.policy cap (spent (s i)) <;> simp [h]

@[coder_level 3] theorem denied (h : guard cap s i r ≠ .start) : offer cap s i r = s := by
  simp [offer,h]

@[coder_level 3] theorem preserve (ok : Joined s) (i : Fin n) (cap : Option Nat) (r : Request) :
    Joined (offer cap s i r) ∧ ∀ j, j ≠ i → offer cap s i r j = s j := by
  unfold offer
  split
  · rename_i h
    obtain ⟨free,idle,_⟩ := start_iff.mp h
    obtain ⟨valid,own,_⟩ := started (ok.1 _) idle r
    refine ⟨install ok valid ?_,fun j ne => by simp [replace,ne]⟩
    intro j id _ eq; rw [own] at eq; cases eq; exact free j
  · exact ⟨ok,fun _ _ => rfl⟩

end Coder.System.EditorConnection
