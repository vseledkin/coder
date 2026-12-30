import Coder.System.Levels
/-! Desktop admission over one-based slots. Authentication is a prerequisite,
not a consequence of matching an alias. Zero is never a live session. -/
namespace Coder.ScopeHub
@[coder_level 0] inductive Match where
  | other
  | occupied
  | interrupted (slot : Nat)

@[coder_level 1] def admit (m : Match) (count : Nat) (closed : Option Nat) : Option Nat :=
  match m with
  | .occupied => none
  | .interrupted i => some i
  | .other => if count < 16 then some (count + 1) else closed

@[coder_level 1] theorem active_reserved (n : Nat) (c : Option Nat) : admit .occupied n c = none := rfl
@[coder_level 1] theorem recover (i n : Nat) (c : Option Nat) : admit (.interrupted i) n c = some i := rfl
@[coder_level 1] theorem full (n : Nat) (h : 16 ≤ n) : admit .other n none = none := by
  simp [admit, Nat.not_lt.mpr h]
@[coder_level 1] theorem fresh (n : Nat) (h : n < 16) (c : Option Nat) :
    admit .other n c = some (n + 1) ∧ 0 < n + 1 ∧ n + 1 ≤ 16 := by
  simp [admit, h, Nat.succ_le_of_lt h]

@[coder_level 1] def results := [admit .other 0 none, admit .occupied 1 none, admit .other 1 none,
   admit (.interrupted 1) 2 (some 1), admit .other 16 none, admit .other 16 (some 5),
   admit .occupied 16 (some 5)]
end Coder.ScopeHub

@[coder_level 1] def Coder.scopeHub : List (List Nat) :=
  ScopeHub.results.zipIdx.map fun (slot,index) => [index+1,slot.getD 0]
