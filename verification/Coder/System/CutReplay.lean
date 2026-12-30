import Coder.System.AfterCut

/-! First explicit resume after mixed recovery and a second attempt after
completion. The charged suffix can lack a request association even though
we saw its original wire request. Never reconstruct a missing field. -/
namespace Coder.System.CutReplay
open Session GoalResume SecondWriter
open Recovery (Cut)

@[coder_level 0] def ledger : Sigil.Ledger := ⟨1,[Mixed.second,Mixed.first]⟩
@[coder_level 1] def again (graph : Bool) : Restart :=
  ⟨graph,5,44,none,{measured .complete with output := some 9}⟩
@[coder_level 1] def desk (graph : Bool) (k : Cut) : Lease.State :=
  let p := Example.profile graph
  let s := PairRecovery.saved p (PairRecovery.loaded p Example.plan ledger k)
  (Reconcile.reloaded p.fd s 9).lock.core

@[coder_level 4] theorem history (graph : Bool) (k : Cut) :
    let p := Example.profile graph
    let w := desk graph k
    let e := again graph
    let t := (Lease.apply p.cfg w (.commit ⟨9,1⟩ e)).2
    Lease.Valid p.cfg w ∧ Lease.Valid p.cfg t ∧
    calls w.disk = 2 ∧ w.disk.state.goal.used = 55 ∧
    (t.disk ≠ w.disk ↔ Recovery.committed k = false) ∧
    (Recovery.committed k = false → calls t.disk = 3 ∧ t.disk.state.goal.used = 84) ∧
    t.disk.state.goal.status = .complete ∧
    (∀ c graph model r, submit c graph t.disk model r = t.disk) ∧
    (∀ cap, restart p.cfg w.disk {e with cap := some cap} = w.disk) := by
  intro p w e t
  obtain ⟨d,_,_,held,_⟩ := Example.witness graph
  have valid : Lease.Valid p.cfg w :=
    ((Refresh.safe p.fd p.cfg _).reachable
      (Reconcile.acquire p (PairRecovery.restore p Example.plan held k).2.2.1 p.fd 9 (by decide : Lease.Key.mk 9 1 ≠ Example.plan.key)).ready).1.1
  obtain ⟨_,ok,_,change,post⟩ := AfterCut.commit p Example.plan held rfl k e w ⟨9,1⟩ valid rfl rfl
  have diff : t.disk ≠ w.disk ↔ Recovery.committed k = false := change.trans (and_iff_left rfl)
  have before : w.disk = PairRecovery.adjust (Recovery.committed k) (snapshot p Example.plan ledger) :=
    PairRecovery.exact_saved p Example.plan held k
  have done : t.disk.state.goal.status = .complete := by
    change (restart p.cfg w.disk e).state.goal.status = .complete
    rw [before,restart,submit_eq]
    cases Recovery.committed k <;> rfl
  refine ⟨valid,ok,by rw [before]; rfl,?_,diff,?_,done,?_,?_⟩
  · rw [before]; cases Recovery.committed k <;> rfl
  · intro early
    obtain ⟨_,path,_,usage,_⟩ := post.resolve_left (diff.mpr early)
    exact ⟨path,usage.trans rfl⟩
  · intro c graph model r
    exact (RetryPair.no_send _ (.inl done) c graph model r).2.2
  · intro cap
    have test := (AfterCut.gate_after p Example.plan held rfl k {e with cap := some cap}).2
    have no : ticket {p.cfg with run := e.run,cap := some cap}
        (reset {p.cfg with run := e.run,cap := some cap} w.disk) = none := by
      apply Option.eq_none_iff_forall_not_mem.mpr
      intro l hit
      have impossible := (test.mp (Option.isSome_iff_exists.mpr ⟨l,hit⟩)).2
      exact nomatch impossible
    rw [restart,submit_eq,no]

@[coder_level 4] def rows (graph : Bool) (code : Nat) (cut : Cut) : List (List Nat) :=
  let k := if cut == .debited then Cut.cleared else cut
  let disk := PairRecovery.loaded (Example.profile graph) Example.plan ledger k
  let w := desk graph k
  let e := again graph
  let cfg := {(Example.profile graph).cfg with run := e.run,cap := e.cap}
  let ticket1 := ticket cfg (reset cfg w.disk)
  let t := (Lease.apply cfg w (.commit ⟨9,1⟩ e)).2.disk
  let e' := {e with run := e.run+1}
  let u := restart cfg t e'
  let row := fun stage (s : Saved) opens (hold denied : Bool) =>
    let n := calls s
    let paid := n - calls w.disk
    let user := paid + hold.toNat
    let status := if hold then (reset cfg s).goal.status else s.state.goal.status
    let count := match status with | .active => 0 | .paused => 1 | .complete => 2 | _ => 3
    let previous := Mixed.source.tickets.used.length
    let live := Recovery.committed k
    let ordinal := (List.range' 1 s.models.length).foldl (fun a b => a * 10 + b) 0
    [graph.toNat,code,stage,previous + user,previous + paid,user,
      2 + (cut == .debited).toNat + opens,1 + disk.transcript.replies * 2 + user + 2*paid,
      user + paid,1 + disk.saved.toNat,n,s.state.goal.used,count,disk.saved.toNat + paid,
      s.models.length,1,if live then previous else 0,if paid > 0 then n else 0,ordinal,
      Mixed.reserved.base.replies,disk.saved.toNat + paid,live.toNat + paid,disk.repairs,
      graph.toNat * paid,paid,denied.toNat,(live || hold).toNat,n + hold.toNat]
  [row 4 w.disk 0 false false,row 5 w.disk 1 false false] ++ (if ticket1.isSome then [row 6 w.disk 2 true false] else []) ++
    [row 7 t 2 false ticket1.isNone,row 8 u 3 false (ticket cfg (reset cfg t)).isNone]

end Coder.System.CutReplay

open Coder.System.CutReplay in
@[coder_level 4] def Coder.mixedRestart := [false,true].flatMap fun graph =>
  rows graph 1 .reserved ++ rows graph 4 .recorded ++ rows graph 8 .debited
