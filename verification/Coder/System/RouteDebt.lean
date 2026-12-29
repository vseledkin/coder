import Coder.System.FineSettlement
import Coder.System.PrefixReplay

/-! A changed saved route is invisible to an identity containing only
session, two inodes and connection ID. The coarse image is not an
executable instruction. Matching billing is not sufficient refinement. -/
namespace Coder.System.Authority.RouteDebt
open PrefixReplay (job reads)
open BoundRequest

@[coder_level 2] def changed : Probe :=
  let p := reads false
  let x := p.reply.perform
  {p with reply := {p.reply with perform := {x with paths :=
    {x.paths with savedRoute := x.paths.savedRoute + 1}}}}

@[coder_level 3] def coarseImage (p : Probe) :=
  LaunchBridge.disk (BoundRequest.origin job) (turn job) p.reply (paid job).stamp

@[coder_level 4] theorem indistinguishable :
    observe job (reads false) = .response .spawnGate ∧
    observe job changed = .response .performRejected ∧
    cleanup job (reads false) = none ∧ cleanup job changed = some (atRefusal job changed) ∧
    coarseImage (reads false) = coarseImage changed ∧
    (coarseImage changed).tail = [⟨job.id,.ran⟩] ∧ (atRefusal job changed).tail = [] ∧
    (coarseImage changed).bill.entries = 1 ∧ (atRefusal job changed).bill.entries = 0 ∧
    (coarseImage changed).bill = (LaunchWindow.reopen (atRefusal job changed)).bill ∧
    (coarseImage changed).ledger = (LaunchWindow.reopen (atRefusal job changed)).ledger ∧
    ¬ LaunchBridge.Stable (BoundRequest.origin job) changed.reply := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro fixed
  have eq := coarse job changed (by rfl) fixed
  have count : (1 : Nat) = 0 := congrArg (fun d => d.bill.entries) eq
  contradiction

-- Recovery sees the retained reply, not the phantom command. Quantify
-- over the preexisting transcript and the durable error-cleanup cuts.
@[coder_level 4] theorem corrected (base : Journal.Ledger) (k : RefusedPost.Cut) :
    let j := recovery job base
    let d := Recovery.reopen j (RefusedPost.image j k)
    (cleanup job changed).bind (DeferredGoal.restore j) = some j ∧
    d.session.goal.used = 34 ∧ d.session.goal.status = .paused ∧
    d.billing = (coarseImage changed).bill ∧ d.session.bill = (coarseImage changed).ledger ∧
    d.transcript.totals.bash = base.totals.bash ∧ d.transcript.totals.tools = base.totals.tools ∧
    d.transcript.generation = base.generation + 1 ∧ Recovery.reopen j d = d := by
  intro j d
  obtain ⟨a,_,_,_,_,_,_,_,_,_,_,_,same⟩ := recovered job changed base (by rfl) k
  have eq : d = {Recovery.settled j .reserved with repairs := RefusedPost.repairs k} := by
    unfold d; rw [RefusedPost.eq,(DeferredGoal.normal j).1]
  refine ⟨a,?_,?_,?_,?_,?_,?_,?_,same⟩
  all_goals rw [eq] <;> first | rfl | simp [Recovery.settled, Recovery.tail, Journal.recovered_prefix, j, recovery]

end Coder.System.Authority.RouteDebt
