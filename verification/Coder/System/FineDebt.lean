import Coder.System.DeferredBridge
import Coder.System.RefusedPost

/-! Unconsumed reservation at the entry to error cleanup. The actual
Perform guard is finer than the labels retained in LaunchWindow.Disk.
Read the debt only after the Reserve guard and before any dispatcher
has taken the token. Absence here is *not* proof of zero liability. -/
namespace Coder.System.Authority.BoundRequest
open TerminalRecheck (validate effects)
variable (j : Job) (p : Probe)

@[coder_level 3] def heldReply : LaunchWindow.Reservation :=
  ⟨(paid j).stamp, (paid j).payload, [LaunchBridge.observed (turn j) p.reply]⟩

@[coder_level 3] def atRefusal : LaunchWindow.Disk :=
  {LaunchWindow.hold (heldReply j p) (turn j).state.bill with audit := [.turn]}

-- Partial projection, defined on prefixes reaching a decoded Bash reply.
@[coder_level 3] def cleanup : Option LaunchWindow.Disk :=
  if !validate (origin j) p.reply.reserve then none
  else if validate (origin j) p.reply.perform then none
  else some (atRefusal j p)

@[coder_level 3] theorem cleanup_iff {r : TerminalRecheck.Result}
    (seen : observe j p = .response r) :
    cleanup j p = some (atRefusal j p) ↔ r = .performRejected := by
  have a := (through j seen).2.2.2.2
  have outcome := (response j p r).mp seen |>.2.2.2
  have eq := (TerminalRecheck.rejected (x := p.reply) a).2.1
  rw [outcome] at eq
  have target : (effects r).tail = .retained ↔ r = .performRejected := by
    cases r <;> simp [effects]
  rw [← target, eq]
  cases h : validate (origin j) p.reply.reserve <;>
    cases k : validate (origin j) p.reply.perform <;> simp [cleanup,h,k]

@[coder_level 3] theorem rejected_debt (seen : observe j p = .response .performRejected) :
    let d := atRefusal j p
    let a := paid j
    Aligned j p.reply.reserve ∧ validate (origin j) p.reply.perform = false ∧
    (debt j).writer.outstanding = some {question := request j,channel := .due a} ∧
    (debt j).writer.journal = [] ∧ d.pending = some (heldReply j p) ∧
    d.tail = [] ∧ d.audit = [.turn] ∧ d.bill.entries = 0 ∧
    LaunchWindow.Balanced (turn j).state.bill (heldReply j p) d := by
  have op := (source j seen).2.1
  have found := (cleanup_iff j p seen).mpr rfl
  have both : validate (origin j) p.reply.reserve ∧ validate (origin j) p.reply.perform = false := by
    cases h : validate (origin j) p.reply.reserve <;>
      cases k : validate (origin j) p.reply.perform <;> simp [cleanup,h,k] at found ⊢
  refine ⟨aligned j _ both.1,both.2,op.due,op.before,rfl,rfl,rfl,rfl,?_⟩
  simp [LaunchWindow.Balanced,atRefusal,LaunchWindow.hold]

-- On the older restricted domain there is no change to the reservation.
@[coder_level 3] theorem coarse (seen : observe j p = .response .performRejected)
    (fixed : LaunchBridge.Stable (origin j) p.reply) :
    LaunchBridge.disk (origin j) (turn j) p.reply (paid j).stamp = atRefusal j p := by
  have no := (rejected_debt j p seen).2.1
  simp [LaunchBridge.disk,LaunchWindow.finish,LaunchWindow.run,LaunchBridge.perform fixed,no]
  <;> rfl

end Coder.System.Authority.BoundRequest
