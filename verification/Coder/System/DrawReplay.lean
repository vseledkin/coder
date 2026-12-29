import Coder.System.DrawFresh

/-! Four draw cuts. Authenticated aliases 41 and 52, idle feeds at base
zero, one complete 64-byte End, no remaining writers or partial reads.
The duplicate receiver used for observation is not polled until exit. -/
namespace Coder.System.DrawOrder.Replay
open Fresh

@[coder_level 1] def slot (r : Registry) (lost : Bool) :=
  let i := r.names.idxOf 41 + 1
  let m := if 41 ∈ r.names then (if lost then .interrupted i else .occupied) else ScopeHub.Match.other
  (ScopeHub.admit m r.ui.count none).getD 0

@[coder_level 2] def footer (r : Registry) (s : Cut) :=
  let name := (current r).getD 0
  let link := if name ≠ 41 then ScopeWorkspace.Link.connected
    else if s.disconnected then .lost else if s.stage = .ended then .closed else .connected
  let code := (ScopeWorkspace.report ⟨r.ui.sidebar,r.ui.saved.isSome,link⟩).1
  [name,match code with | 1 => 1 | 4 | 5 => 2 | 7 => 3 | _ => 0,decide (s.stage = .ended) |>.toNat]

@[coder_level 3] def rows (caseNo : Nat) (ids : List Nat) (early : Bool) : Option (List (List Nat)) := do
  let before ← ids.foldlM (connect pair) {}
  let old := ids.contains 41
  let atTake ← run 1 before.ui.count (if early then [.poll,.ready,.writeEnd] else [.ready,.writeEnd])
  let after ← if old then some before else connect pair before 41
  let finish ← if old then run 1 before.ui.count (Demo.script early)
    else [.receiveEnd,.poll].foldlM (step (after.names.idxOf 41 + 1) after.ui.count) ⟨.listening,false⟩
  let final ← if after.names.contains 52 then some after else connect pair after 52
  let a := final.names.idxOf 41 + 1
  let b := final.names.idxOf 52 + 1
  let picked := {final with ui := Selection.edit pair final.ui (.select a)}
  let unread := if finish.stage = .refused then 64 else 0
  return [[caseNo,(current before).getD 0,slot before atTake.disconnected],
    [(current after).getD 0,slot after finish.disconnected,unread],
    final.names ++ [final.ui.window.graph],
    [(pair a).feed.log.length,(pair a).feed.reader.shown.cursor,(pair b).feed.reader.shown.cursor],
    footer final finish,footer picked finish]

@[coder_level 4] def scenarios := [rows 1 [41,52] false,rows 2 [41,52] true,
  rows 3 [] false,rows 4 [52] false]

@[coder_level 4] theorem complete : ∀ x ∈ scenarios, ∃ xs, x = some xs ∧ xs.length = 6 := by
  simp only [scenarios,List.mem_cons,List.not_mem_nil,or_false]
  intro x h
  rcases h with rfl | rfl | rfl | rfl <;> exact ⟨_,rfl,rfl⟩

end Coder.System.DrawOrder.Replay

@[coder_level 4] def Coder.scopeAttachOrder :=
  System.DrawOrder.Replay.scenarios.flatMap fun rows => rows.getD []
