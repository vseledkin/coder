import Coder.System.Levels
import Coder.Steering

/-! A successful socket exchange can still end in a refused model turn.
Only accepted positions in completed continuations enter the journal. Text
need not identify a position: the first and last fixture notes are equal. -/
namespace Coder.SigilSteered
open Steering

@[coder_level 0] def events (split : Bool) : List Event :=
  [.send,.send,.send,.ack true,.ack true] ++ (if split then [.next] else []) ++ [.ack true,.next]

@[coder_level 2] theorem all_once (split : Bool) : consumed (run (events split)) true = [0,1,2] ∧
    returned (run (events split)) true = [] := by cases split <;> decide

@[coder_level 2] theorem no_rollback_on_refusal (split : Bool) (i : Nat) :
    i ∈ consumed (run (events split)) true → i ∉ returned (run (events split)) true := by
  simp [(all_once split).2]

-- Number of durable receipts before and after a new process, refusal count,
-- and the message sequence visible on the new connection (1 = initial user,
-- 2 = prior assistant, 3/4 = A/B, 5 = second assistant, 6 = follow-up).
@[coder_level 2] def row (split : Bool) :=
  let chain := run (events split)
  let prior := chain.prior.zipIdx.flatMap fun (ids,i) =>
    (if i == 0 then 2 else 5) :: ids.map (fun id => if id == 1 then 4 else 3)
  [chain.prior.length + 1, chain.prior.length + 2, 1, 1] ++ prior ++ [6]
end Coder.SigilSteered

@[coder_level 2] def Coder.sigilSteered := [SigilSteered.row false, SigilSteered.row true]
