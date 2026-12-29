import Coder.System.PendingRekey
import Coder.System.ForkReplay

/-! A single priced goal update and no other provider traffic. Session,
directory and provider comparisons are relational; the Rust fixture checks
concrete identities, payloads, journal order and exact transcript bytes.
A copied charge is not a fresh physical exchange. -/
namespace Coder.System.PendingRekey.Replay
open Recovery (Job Cut Disk interrupt)

@[coder_level 0] def job : Job :=
  {Recovery.fixture with receipt := GoalResume.billed .pause 1}

@[coder_level 0] def status : Option Goal.State → Nat
  | none => 0
  | some g => match g.status with
    | .active => 1 | .paused => 2 | .complete => 3 | _ => 4

-- No new session event at fork: the copy inherits the original session
-- event, adds a fork marker and subsequently records each local reopen.
@[coder_level 3] def sample (graph : Bool) (code : Nat) (k : Cut) (phase opens : Nat)
    (side : Fork.Side) (h : History) (goal : Option Goal.State) : List Nat :=
  let pair := Fork.Custody.pair
  let branch := side == .child
  let provider := if branch then pair.newProvider else pair.oldProvider
  let b := h.bill
  let seen := h.billing.last == some job.stamp
  let results := h.transcript.replies - job.base.replies
  let written := (job.receipt.counts.map (·.written)).getD 0
  [graph.toNat,code,phase,branch.toNat,(Fork.owner pair side != pair.parent.id).toNat,
   (provider != pair.oldProvider).toNat,(phase != 0).toNat,h.pending.toNat,
   h.billing.receipt.toNat,seen.toNat,b.calls,b.input,b.cached,b.calls * written,b.output,
   b.priced.toNat,b.cost / 1000,(seen && h.saved).toNat,0,status goal,
   (goal.map (·.used)).getD 0,1 + opens,branch.toNat,1,h.saved.toNat,
   (Recovery.committed k).toNat,h.billing.entries,if seen then h.billing.entries else 0,
   h.repairs,1 + 2 * results,results,if h.saved then 0 else results,(results == 1).toNat,1]

@[coder_level 3] def rows (graph : Bool) (code : Nat) (k : Cut) :=
  let d := interrupt job k
  let p := Image.capture job
  let pair := fork d p 1
  let first := finish (repair pair.2) none
  let again := finish (repair first) none
  let src := Image.load job.config pair.1.1 pair.1.2
  let last := Image.load job.config src p
  let row := sample graph code k
  [row 0 0 .parent (project d) (some d.session.goal),
   row 1 0 .child pair.2 none, row 2 1 .child first none, row 3 2 .child again none,
   row 4 1 .parent (project src) (some src.session.goal),
   row 5 2 .parent (project last) (some last.session.goal)]

end Coder.System.PendingRekey.Replay

open Coder.System.PendingRekey.Replay in
@[coder_level 3] def Coder.pendingFork := [false,true].flatMap fun graph =>
  rows graph 1 .reserved ++ rows graph 4 .recorded ++ rows graph 8 .debited ++ rows graph 7 .merged
