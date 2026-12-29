import Coder.System.LastStamp

/-! Compare immediate Resume with an unchanged idle revision, both after a
failed output-path probe and after a failed usage append. These samples
stop before any other I/O failure. Here the live and persisted projections
agree at the observation cuts; compare them independently in the fixture. -/
namespace Coder.System.DirtyRefresh.Replay
open Recovery

open Session in
@[coder_level 1] def job : Job :=
  let c := Session.fixture 27
  let s := initial c
  ⟨c,dispatched s ⟨63,[fresh c s]⟩,measured .progress,1,⟨9,{},0⟩⟩

@[coder_level 0] def status : Goal.Status → Nat
  | .active => 1 | .paused => 2 | .budgetLimited => 3 | .usageLimited => 4
  | .complete => 5 | .blocked => 6

@[coder_level 3] def sample (i phase gate : Nat) (c : Combined) (input : Bool := false) : List Nat :=
  let d := c.disk
  let b := d.billing
  let g := d.session.goal
  let n := b.meter.turns
  let m := b.meter.calls - n
  let x := job.receipt.call
  let last := b.last.getD 0
  let kind := if d.pending then 1 + d.saved.toNat else 0
  let digits := if b.merged == 0 then 1 else if d.saved then 124 else 123
  let items := if input then 10*digits + 5 else digits
  let common := [d.transcript.generation - job.base.generation,n,b.meter.calls,status g.status,
    g.used,last,if b.receipt then last else 0]
  [i,phase,gate] ++ common ++ [kind,if d.pending then job.stamp else 0,d.pending.toNat,items,
    c.ids.foldl (fun k digit => k*10+digit) 0,c.ids.count job.stamp,c.ids.count 2,
    (phase != 0).toNat,d.saved.toNat,d.repairs,(d.saved && n > 0).toNat,
    n*x.input + m*12,n*x.cached + m*2,n*x.output + m*3] ++ common ++ [items]

@[coder_level 3] def rows (guarded : Bool) (i : Nat) : List (List Nat) :=
  let start := interrupt job .reserved
  let summary := i >= 3
  let immediate := i == 1 || i == 3
  let ret := if i == 0 then {interrupt job .merged with pending := false}
             else if summary then failed job else start
  let out := if guarded then check ret false false {} else Refresh.check false {}
  let gate := if immediate then 3 else if out == .current then 1 else 2
  let next := if gate == 1 then ret else reopen job ret
  let ids := List.replicate next.billing.entries job.stamp
  let after := if summary then summarize ⟨2,33,44⟩ (.reported 0 2) next else
    Combined.mk (advance next) ids
  let first := restore job after
  let second := restore job first
  [sample i 0 0 ⟨start,[]⟩,sample i 1 0 ⟨ret,List.replicate ret.billing.entries job.stamp⟩,
   sample i 2 gate ⟨next,ids⟩,sample i 3 gate after (!summary),sample i 4 gate first (!summary),
   sample i 5 gate second (!summary)]

end Coder.System.DirtyRefresh.Replay

@[coder_level 3] def Coder.dirtyRefresh := (List.range 5).flatMap (System.DirtyRefresh.Replay.rows true)
