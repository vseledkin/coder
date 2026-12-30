import Coder.System.OfferReturn

/-! Separate the refreshed inference items from the journal-based display.
Only text rows on an enabled terminal, normalized timeline, full thinking off.
A timeline read error does not turn the editable transcript into a log. -/
namespace Coder.System.ReturnDisplay
open HandoffReturn

@[coder_level 0] inductive Entry where
  | user (text : Nat) (contextOnly : Bool)
  | assistant (text : Nat)
  | privateNote (text : Nat)
  deriving DecidableEq

@[coder_level 1] def text : Entry → Option Nat
  | .user t false | .assistant t => some t
  | _ => none

@[coder_level 1] def timeline (log : Option (List Entry)) : List Nat :=
  (log.getD []).filterMap text

@[coder_level 1] structure Native where
  items : List Nat
  rows : List Nat
  target : Option Discovery.Row
  deriving DecidableEq

-- A model command may fail even after the terminal replaced the peer log.
@[coder_level 2] def restore (log : Option (List Entry)) (r : Replay) : Native :=
  ⟨r.items,timeline log,r.command⟩

@[coder_level 3] def visible (z : HandoffPrompt.Result) (i : LeaveGuard.Idle)
    (req : LeaveGuard.Request) (log : Option (List Entry)) : Option Native :=
  (replay z i req).map (restore log)

@[coder_level 4] theorem isolated {a b : HandoffOptions.Case} {n : List Nat}
    {i j : HandoffPrompt.Input} {d e : HandoffPrompt.Draft} {es fs : List PermissionLoop.Event}
    {z w : HandoffPrompt.Result} (one : HandoffOptions.run a n i d es = some z)
    (two : HandoffOptions.run b n j e fs = some w) (cut : idle z.state = idle w.state)
    (check : LeaveGuard.Idle) (req : LeaveGuard.Request) (log : Option (List Entry)) :
    visible z check req log = visible w check req log := by
  unfold visible; rw [OfferReturn.inward one two cut]

-- Each cache projection and the independent journal read must match its own
-- source. Successful lock recovery by itself is not a successful log read.
@[coder_level 3] theorem sources {a : HandoffOpen.Attempt} {n : List Nat}
    {z : HandoffPrompt.Result} {s : Refresh.State} {k : Lease.Key} {x : Refresh.Checks}
    {disk : List Nat} {req : LeaveGuard.Request} {r : Replay}
    (path : HandoffPrompt.Framed a n z)
    (coherent : LeaveGuard.Coherent (LeaveLease.idleInput s k x disk) n)
    (hit : LeaveLease.exitAt s k x disk req z = some r) (log : Option (List Entry)) :
    visible z (LeaveLease.idleInput s k x disk) req log =
      some ⟨disk,timeline log,LeaveGuard.command req⟩ := by
  obtain ⟨wait,_,_,read⟩ := LeaveLease.guard path hit
  have content : r.items = disk := (LeaveGuard.latest coherent read).1
  simp only [LeaveLease.exitAt,wait,↓reduceIte] at hit
  have choice := (exact_replay path _ _ _).mp hit
  simp [visible,hit,restore,content,choice.2.2.2]

@[coder_level 2] theorem different :
    let r : Replay := ⟨[20,21,22],none⟩
    let a := restore (some [.user 20 false,.privateNote 21,.assistant 23]) r
    let b := restore (some [.user 20 true,.assistant 22]) r
    let c := restore none r
    a.items = b.items ∧ b.items = c.items ∧ a.rows = [20,23] ∧ b.rows = [22] ∧
    c.rows = [] ∧ a.rows ≠ a.items := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩

end Coder.System.ReturnDisplay
