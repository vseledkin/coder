import Coder.System.Levels
import Coder.Sigil.Queue

/-! A dropped socket does not release an acknowledged continuation. HTTP
fallback resends the original view in the same outer turn. Only a later
ordinary delivery may add the recovered inputs. Receipts below are observed
usage events, not a claim that an interrupted exchange was free. -/
namespace Coder.SigilDisconnect
open Steering

def chain := run SigilQueue.events

theorem provisional : chain.prior = [[0,2]] ∧ consumed chain false = [] ∧
    returned chain false = [0,1,2] := by decide

theorem ordered_once (events : List Event) :
    (returned (run events) false).Nodup ∧
    (returned (run events) false).length = (run events).sent := by
  rw [rollback]
  exact ⟨List.pairwise_lt_range.imp Nat.ne_of_lt, List.length_range⟩

-- The socket produced no settled reply. HTTP starts with the original
-- request; only the next turn can see recovered positions. Reuse the same
-- delivery model for the fallback answer and the fallback cutoff.
@[coder_level 3] def row (reply : SigilQueue.Reply) :=
  let t := SigilQueue.finish 2 reply (returned chain false)
  let visits : List SigilQueue.Visit := [.drainReady [], .request,
    .settled reply (consumed chain false)] ++ t.visits
  let sent := visits.flatMap fun
    | .queueDelivered ids | .drainReady ids => ids
    | _ => []
  1 :: (SigilQueue.counts visits ++ sent.map SigilQueue.noteCode)
end Coder.SigilDisconnect

open Coder.SigilDisconnect in
@[coder_level 3] def Coder.SigilDisconnect.unreported := [row (.completed "middle reply"), row .cutoff]
