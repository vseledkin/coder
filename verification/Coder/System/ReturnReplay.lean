import Coder.System.ReturnJournal
import Coder.System.OfferReplay

/-! Successful local reads and saves, matching home and nested profile,
common active connection, same provider, one model command. The pending
edit and journal entries are distinct fixture inputs. Text labels denote
search probes on current log rows, not scrollback or raw terminal bytes. -/
namespace Coder.System.ReturnReplay
open ReturnDisplay

@[coder_level 0] inductive Cut where
  | keep | same | switch | staleLeave | staleKeep
  deriving DecidableEq

@[coder_level 1] def changed (k : Cut) := k == .staleLeave || k == .staleKeep
@[coder_level 1] def target (k : Cut) := if k == .same then 1 else 2
@[coder_level 1] def leave (k : Cut) := k != .keep && k != .staleKeep
@[coder_level 1] def challenge (k : Cut) := k == .keep || changed k

@[coder_level 2] def request (k : Cut) : LeaveGuard.Request :=
  let sample : LeaveGuard.Sample := ⟨(1,8),true,true⟩
  let after := if changed k then {sample with observed := (1,9)} else sample
  ⟨⟨((1,8),target k),true⟩,sample,leave k,after,true,true,true,target k,after⟩

@[coder_level 1] def log : Option (List Entry) := some [.user 20 false,.assistant 23]
@[coder_level 1] def items := [20,21,22]
@[coder_level 2] def opening := HandoffReplay.attempt .submit

@[coder_level 3] def initial := HandoffPrompt.run opening items HandoffPrompt.Controls.edit
  (.typed 30) [.report false,.finish]

@[coder_level 3] def back (k : Cut) := initial.bind fun z =>
  visible z ⟨false,{},items⟩ (request k) log

-- A rejected exit leaves the external controller in place. A new
-- voluntary submission goes through that controller's revision check.
@[coder_level 3] def again (k : Cut) := initial.bind fun z =>
  if !challenge k || (back k).isSome then none else
  let route := HandoffOpen.route opening items 17
  let editor := {HandoffPrompt.Controls.edit with revision := if changed k then 9 else 8}
  let v := HandoffPrompt.judge opening route editor (some 31)
  let suffix := if v == .stale then [] else [PermissionLoop.Event.report false,.finish]
  HandoffPrompt.finish route z.state v suffix

@[coder_level 3] theorem distinct :
    back .keep = none ∧ back .staleLeave = none ∧ back .staleKeep = none ∧
    (again .keep).map (fun z => z.state.picker.prompts) = some [30,31] ∧
    (again .staleKeep).map (fun z => z.state.picker.prompts) = some [30] ∧
    (again .staleLeave).map HandoffPrompt.Result.verdict = some .stale ∧
    back .switch = some ⟨[20,21,22],[20,23],some ((1,8),2)⟩ := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 3] def row (k : Cut) : List Nat :=
  let r := back k
  let out := r.isSome
  let model := (r.bind fun v => v.target.map Prod.snd).getD 1
  let base := timeline log
  let first := (initial.map fun z => z.state.picker.prompts).getD []
  let live := if first == [30] then [30,40] else []
  let shown := (r.map Native.rows).getD live
  let ps := ((again k).map fun z => z.state.picker.prompts).getD first
  let againSeen := ps.contains 31
  let count := ps.length
  let saved := (r.map Native.items).getD items
  let outcome := if out then 2 else if (LeaveGuard.stop (request k)) == some .keep then 1 else 3
  let follow := if !challenge k then 0 else if againSeen then 1 else 2
  let journal := (log.getD []).map ReturnJournal.Record.line
  let before : ReturnJournal.Saved := ⟨6,saved,journal⟩
  let once := ReturnJournal.reopen before
  let twice := ReturnJournal.reopen once
  let marker := ReturnJournal.Record.resumed before.chat
  let rows := timeline (some (ReturnJournal.lines twice))
  [k.ctorIdx,target k,(leave k).toNat,(challenge k).toNat,1,base.count 23,base.count 22,
    1,(first == [30]).toNat,live.count 23,live.count 40,target k,1,(changed k).toNat,1,1,
    outcome,out.toNat,if out then model else 3,shown.count 23,shown.count 22,shown.count 40,
    shown.count 21,model,model,model,follow,againSeen.toNat,out.toNat,1,1,1,count,2*count,
    count,6+4*count,1,1,(ps.any (items.contains ·)).toNat,0,0,saved.length,
    saved.count 20 + saved.count 22,saved.count 21,(saved.any ([30,31,40,41].contains ·)).toNat,
    (saved == items).toNat,1,1,model,base.count 23,base.count 22,base.count 40,base.count 41,
    -- The original strict equality probe must be false: each explicit
    -- reopen adds one owner-bound marker, unlike an idle refresh.
    (once == before).toNat,1,out.toNat,out.toNat,(once.items == saved).toNat,
    (once.journal.length - journal.length),(once.journal == journal ++ [marker]).toNat,
    model,rows.count 23,rows.count 22,rows.count 40,rows.count 41,
    twice.journal.length - journal.length,(twice.journal == journal ++ [marker,marker]).toNat,
    (twice.items == saved).toNat,1]

end Coder.System.ReturnReplay
namespace Coder
open System.ReturnReplay
@[coder_level 3] def returnCut := [Cut.keep,.same,.switch,.staleLeave,.staleKeep].map row
end Coder
